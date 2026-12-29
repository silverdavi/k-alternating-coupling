module

public import Mathlib

/-!
# A pair of 3-alternating functions with no 3-alternating coupling

Bérczi, Gehér, Imolay, Lovász, Maga and Schwarcz ask in Section 5, Problem 1 of
*Matroid Products via Submodular Coupling* (doi:10.19086/aic.2026.11) whether
two k-alternating functions always admit a k-alternating coupling. A negative
instance at order three suffices to refute the universal claim.

The ground sets below have 4 and 10,000 elements. The sum type for the second
set singles out four columns for the proof. A coupling only prescribes the
two families of cylinder values from Section 1.1. The joint function need
not be symmetric. There is no additional condition on other rectangles.

The accompanying note (doi:10.5281/zenodo.25735610) gives explicit functions
and a finite certificate. This statement records the nonexistence result
for some such pair. It makes no claim about minimality or fixed higher orders.
-/

@[expose] public section

namespace Coupling
open Finset

variable {X : Type} [DecidableEq X]

/-- The order-three instance of (k-ALT), expanded over the eight subsets.
    The four sets may overlap, coincide or be empty. -/
def ThreeAlternating (f : Finset X → ℝ) : Prop :=
  f ∅ = 0 ∧ (∀ A, 0 ≤ f A) ∧ ∀ A B C D,
  f A - f (A ∪ B) - f (A ∪ C) - f (A ∪ D) +
  f (A ∪ B ∪ C) + f (A ∪ B ∪ D) + f (A ∪ C ∪ D) - f (A ∪ B ∪ C ∪ D) ≤ 0

/-- A counterexample with precisely the two cylinder conditions in the
    question. The candidate joint function is allowed arbitrary real values. -/
theorem no_three_alternating_coupling :
    ∃ (f : Finset (Fin 4) → ℝ) (g : Finset (Fin 4 ⊕ Fin 9996) → ℝ),
      ThreeAlternating f ∧ ThreeAlternating g ∧
      ¬ ∃ H : Finset (Fin 4 × (Fin 4 ⊕ Fin 9996)) → ℝ,
        ThreeAlternating H ∧
        (∀ A, H (A ×ˢ univ) = f A * g univ) ∧
        (∀ B, H (univ ×ˢ B) = f univ * g B) := by
  sorry

end Coupling
