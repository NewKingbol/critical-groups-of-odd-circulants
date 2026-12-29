# Splitting the first moment map on critical groups of odd circulant graphs

**New Kingbol**

[Read the paper (PDF)](paper/critical-groups-of-odd-circulants.pdf) · [LaTeX source](paper/critical-groups-of-odd-circulants.tex) · [Lean proofs](lean/Circulant.lean)

Let $G$ be a connected simple circulant on $\mathbb Z/n\mathbb Z$ for odd $n\ge3$. The first moment of a degree-zero divisor induces a surjection from its critical group,

$$
\mu: K(G)\longrightarrow\mathbb Z/n\mathbb Z,\qquad [d]\longmapsto\sum_i i d_i\pmod n .
$$

Can one lift $1$ to an element of order $n$? Let $p$ be the least prime divisor of $n$.

- For degree less than $2p$ the answer is always yes.
- At degree $2p$ the answer is no exactly when all jumps lie in a single nonzero pair of opposite classes modulo $p$. Such graphs exist for every odd composite $n$.
- For squarefree orders and squares of primes, Theorem 2 gives a criterion at every degree.

Proposition 3 gives an integral test for all odd orders. Section 6 recovers a section from a solution of a linear congruence of size $(n-1)/2$. The cyclic quotient is related to the dihedral action studied by [Glass and Merino](https://arxiv.org/abs/1304.6011).

## Lean formalization

For $A=\mathbb Z[Y]/(n+(Y-2)D)$ and $B=A/((Y-2)R)$, the Lean file proves that evaluation at $2$ modulo $n$ on $B$ has an additive section precisely when $D\in(n,R)A$. The proof covers all positive $n$ and integral polynomials $D,R$. The graph identification, local arguments and degree classifications are proved in the paper.

The project pins Lean 4.37.1 and the corresponding Mathlib revision. With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

~~~sh
lake exe cache get
lake env lean -DwarningAsError=true lean/Circulant.lean
~~~

The final `#print axioms` commands display the dependencies of the main declarations.

## Build the paper

The LaTeX source includes the figure and bibliography. With [Tectonic](https://tectonic-typesetting.github.io/) installed, run

~~~sh
mkdir -p build
tectonic --outdir build paper/critical-groups-of-odd-circulants.tex
~~~

## Citation

New Kingbol. *Splitting the first moment map on critical groups of odd circulant graphs*. Preprint, 2026. [Citation metadata](CITATION.cff)

## AI assistance

OpenAI Codex (model `gpt-6.3-astra`) assisted with the proofs, the manuscript and the Lean formalization.
