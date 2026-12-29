import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Splitting a cyclic quotient

An additive section is determined by a lift of one killed by the group order.
For the quotient by `z * R`, cancellation of `z` detects the obstruction.
-/

namespace Circulant

variable {A : Type*} [CommRing A] {n : ℕ}

/-- An additive section of a cyclic quotient is equivalent to one torsion lift. -/
theorem section_iff_lift (π : A →+* ZMod n) :
    (∃ s : ZMod n →+ A, Function.RightInverse s π) ↔
    ∃ b : A, π b = 1 ∧ (n : A) * b = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s 1, hs 1, ?_⟩
    rw [← nsmul_eq_mul, ← map_nsmul]
    simp [nsmul_eq_mul]
  · rintro ⟨b, hb, hn⟩
    let f : {f : ℤ →+ A // f n = 0} :=
      ⟨zmultiplesHom A b, by simp [zsmul_eq_mul, hn]⟩
    refine ⟨ZMod.lift n f, ?_⟩
    intro a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [ZMod.lift_coe]
    simp [f, zsmul_eq_mul, hb]

/-- Cancellation in the intermediate ring. -/
theorem obstruction (z D R : A) (m : A)
    (hz : Function.Injective fun a : A => z * a) (ht : m + z * D = 0) :
    (∃ h : A, z * R ∣ m * (1 + z * h)) ↔ D ∈ Ideal.span {m, R} := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨h, k, hk⟩
    refine ⟨h, -k, hz ?_⟩
    linear_combination hk - ht
  · rintro ⟨h, k, hk⟩
    refine ⟨h, -k, ?_⟩
    linear_combination ht + z * hk

/-- The cyclic projection after imposing the relation `z * R = 0`. -/
def projection (f : A →+* ZMod n) (z R : A) (hf : f z = 0) :
    A ⧸ Ideal.span {z * R} →+* ZMod n :=
  Ideal.Quotient.lift _ f fun a ha => by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [hf]

/-- The cyclic projection splits exactly when the obstruction belongs to (n,R). -/
theorem section_iff (f : A →+* ZMod n) (z D R : A)
    (hf : ∀ a, f a = 0 ↔ z ∣ a) (hz : Function.Injective fun a : A => z * a)
    (ht : (n : A) + z * D = 0) :
    (∃ s : ZMod n →+ A ⧸ Ideal.span {z * R},
      Function.RightInverse s (projection f z R ((hf z).mpr dvd_rfl))) ↔
    D ∈ Ideal.span {(n : A), R} := by
  rw [section_iff_lift, ← obstruction z D R n hz ht]
  have liftOne (a : A) : f a = 1 ↔ ∃ h, a = 1 + z * h := by
    rw [← sub_eq_zero, ← map_one f, ← map_sub, hf]
    exact exists_congr fun h => sub_eq_iff_eq_add'
  have killed (a : A) :
      (n : A ⧸ Ideal.span {z * R}) * Ideal.Quotient.mk _ a = 0 ↔ z * R ∣ (n : A) * a := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {z * R})), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb, hn⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨h, rfl⟩ := (liftOne a).mp hb
    exact ⟨h, (killed _).mp hn⟩
  · rintro ⟨h, hh⟩
    exact ⟨Ideal.Quotient.mk _ (1 + z * h), (liftOne _).mpr ⟨h, rfl⟩, (killed _).mpr hh⟩

noncomputable section

open Polynomial

/-- The coordinate `z = X - 2` in the integral polynomial ring. -/
def shift : ℤ[X] := X - C 2

def relation (n : ℕ) (D : ℤ[X]) : ℤ[X] := n + shift * D

abbrev Coord (n : ℕ) (D : ℤ[X]) := ℤ[X] ⧸ Ideal.span {relation n D}

abbrev q (n : ℕ) (D : ℤ[X]) : ℤ[X] →+* Coord n D :=
  Ideal.Quotient.mk _

/-- No monicity or irreducibility hypothesis is needed. -/
theorem shift_regular (hn : n ≠ 0) (D : ℤ[X]) :
    Function.Injective fun a : Coord n D => q n D shift * a := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  change q n D shift * q n D a = q n D shift * q n D b at hab
  rw [← map_mul, ← map_mul, q, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    ← mul_sub] at hab
  obtain ⟨k, hk⟩ := hab
  have hk0 := congrArg (eval 2) hk
  simp [shift, relation, hn] at hk0
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot k 2 from hk0)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨h, mul_left_cancel₀ (show shift ≠ 0 from X_sub_C_ne_zero _) ?_⟩
  rw [hk, shift]
  ring

/-- Evaluation at two followed by reduction modulo n. -/
def atTwo (n : ℕ) (D : ℤ[X]) : Coord n D →+* ZMod n :=
  Ideal.Quotient.lift _ ((Int.castRingHom (ZMod n)).comp (evalRingHom 2)) fun a ha => by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [relation, shift]

theorem atTwo_kernel (n : ℕ) (D : ℤ[X]) (a : Coord n D) :
    atTwo n D a = 0 ↔ q n D shift ∣ a := by
  constructor
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change ((eval 2 p : ℤ) : ZMod n) = 0 → _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨k, hk⟩
    have hroot : IsRoot (p - relation n D * C k) 2 := by
      simp [IsRoot, hk, relation, shift]
    obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr hroot
    refine ⟨q n D h, ?_⟩
    rw [← map_mul, q, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨C k, ?_⟩
    unfold shift
    linear_combination hh
  · rintro ⟨b, rfl⟩
    rw [map_mul]
    have h : atTwo n D (q n D shift) = 0 := by
      change ((eval 2 shift : ℤ) : ZMod n) = 0
      simp [shift]
    rw [h, zero_mul]

/-- Splitting for A = ℤ[X]/(n + (X-2)D), B = A/((X-2)R). -/
theorem polynomial_section_iff (hn : n ≠ 0) (D R : ℤ[X]) :
    (∃ s : ZMod n →+ Coord n D ⧸ Ideal.span {q n D shift * q n D R},
      Function.RightInverse s (projection (atTwo n D) (q n D shift) (q n D R)
        ((atTwo_kernel n D _).mpr dvd_rfl))) ↔
    q n D D ∈ Ideal.span {(n : Coord n D), q n D R} := by
  apply section_iff _ _ _ _ (atTwo_kernel n D) (shift_regular hn D)
  rw [← map_mul, ← map_natCast (q n D), ← map_add, q,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_rfl

#print axioms section_iff_lift
#print axioms obstruction
#print axioms section_iff
#print axioms shift_regular
#print axioms atTwo_kernel
#print axioms polynomial_section_iff

end
end Circulant
