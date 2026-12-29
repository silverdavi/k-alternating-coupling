# Two 3-alternating functions with no 3-alternating coupling

**David H. Silver** · Remiza · 28 December 2026

[Read the three-page proof](k-alternating-coupling.pdf) · [Lean source](AlternatingCoupling.lean) · [Zenodo archive](https://doi.org/10.5281/zenodo.25735610)

Bérczi, Gehér, Imolay, Lovász, Maga and Schwarcz ask whether every pair of $k$-alternating functions has a $k$-alternating coupling in [*Matroid Products via Submodular Coupling*, §5, Problem 1](https://arxiv.org/pdf/2411.02197v3#page=30). **The answer is no at $k=3$.** This refutes the general assertion. The example leaves each fixed $k>3$ undecided.

## The counterexample

Take $|X|=4$ and $|Y|=10{,}000$. Put $x=\min(t,s)$ and $p_s(t)=sx-\binom{x}{2}$. The functions

$$
f(A)=p_2(|A|),\qquad g(B)=p_{9998}(|B|)
$$

are both 3-alternating. No 3-alternating real-valued set function $K$ on $X\times Y$ satisfies both

$$
K(A\times Y)=f(A)g(Y),\qquad K(X\times B)=f(X)g(B)
$$

for every $A\subseteq X$ and $B\subseteq Y$. These equations prescribe only the cylinder values. The proof considers all possible joint functions, including asymmetric ones.

For $\Delta_P H(S)=H(S)-H(S\cup P)$, third alternation means $H(\varnothing)=0$, $H\ge 0$ and $\Delta_P\Delta_Q\Delta_R H(S)\le 0$ for arbitrary sets. Repeated directions are allowed.

## Why the grid shrinks

Average a hypothetical coupling over row and column permutations. On any proper union of columns the second marginal is quadratic, so its third differences along disjoint groups of columns vanish. The same vanishing passes to arbitrary portions of each group by monotonicity of the third-order loss.

Contracting 9,996 complete columns leaves a four-by-four grid. The quadratic identity tightly bounds three rectangle increments. A sum of 240 nonnegative terms on this grid then has an upper bound of $-3029719305009820/3333$, a contradiction. The [note](k-alternating-coupling.pdf) gives the inequality and its derivation.

## Verify the proof

Install [Elan](https://github.com/leanprover/elan) and run from the repository root.

```sh
lake exe cache get
lake build AlternatingCoupling
lake env leanchecker -v AlternatingCoupling
lake env leanchecker-paranoid -v AlternatingCoupling
python3 -IB check_certificate.py
```

The project pins Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [single Lean file](AlternatingCoupling.lean) imports only Mathlib. Its certificate is embedded, so no solver or external data is required.

- `Coupling.counterexample` proves the result for the explicit pair. The second ground set is `Fin 4 ⊕ Fin 9996` to distinguish the four retained columns.
- `Coupling.no_three_alternating_coupling` states the existential result with the eight-term inequality and precisely the two families of cylinder equations. The file ends with an axiom check. The only dependencies are `propext`, `Classical.choice` and `Quot.sound`.
- [The Python checker](check_certificate.py) needs Python 3.10+ and the standard library. It uses the weights and masks from the Lean file but recomputes the orbits independently. It checks the finite inequality and final bound. Lean also checks the reduction to the grid.

## Palomar verification

[Challenge.lean](Challenge.lean) independently states the result. Its one intentional `sorry` marks the theorem that [Comparator](comparator.json) checks against the proof in [AlternatingCoupling.lean](AlternatingCoupling.lean). The proof does not import the challenge. Run `lake comparator` on Linux with Bubblewrap available.

The [archived release](https://github.com/silverdavi/k-alternating-coupling/tree/v1.0.0) contains the original note and proof. The verification revision adds the Lean module header, public export annotations, an independent statement and Palomar configuration. See [the verification log](Verification.txt) for the checks on this revision.

## Related work and provenance

[The original paper](https://doi.org/10.19086/aic.2026.11) proves a positive result when one input is a coverage function (Theorem 3.18). [Vaseghi](https://doi.org/10.5281/zenodo.25243939) studies a specified rectangular Möbius product. Here the impossibility holds for every choice of joint function satisfying the two cylinder identities.

Under David H. Silver’s direction, OpenAI Codex found the example, wrote the Lean proof and drafted the note. Additional AI agents explored alternatives and checked the argument. The result has not undergone independent human peer review. Reports of earlier appearances are welcome.

The note and code are available under the [MIT license](LICENSE).
