import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Crossings
import Canon.Published2.HeckeA.Casimir

/-!
# Casimir sums in the Hecke algebra with parameter `s²`

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa sums the products
`X_w g X_(w⁻¹)` and `X_w ⊗ X_(w⁻¹)` over the permutations of a bundle of strands, where `X_w` is the
product of the positive crossings along a reduced word of `w`. The first sum is the official Higman
operator, the second the official Casimir element on two neighbouring bundles. Both statements hold
for every unit `s` and every number of strands.

## Main results

* `Published2.Links.HeckeCasimir.casimir_eq`: the sum of the products.
* `Published2.Links.HeckeCasimir.swapCasimir_eq`: the sum on two bundles.
-/

open LMOV.Congruence Published2.HeckeA Published2.Links.HeckeCrossing

namespace Published2.Links.HeckeCasimir

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- **The Casimir sum of an element** is its value under the official Higman operator of the Hecke
algebra for the standard trace. -/
theorem casimir_eq {m : ℕ} (g : Hk s (m + 1)) :
    LMOV.Congruence.casimir s g = higman s (m + 1) g := by
  rw [higman, LinearMap.sum_apply, ← Equiv.sum_comp (Equiv.inv _)]
  exact Finset.sum_congr rfl fun w _ => by
    rw [permCross_eq, permCross_eq, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, mul_assoc, Equiv.inv_apply]

/-- **The Casimir sum on two bundles of strands** is the image of the official Casimir element of
the Hecke algebra under the parabolic embedding. -/
theorem swapCasimir_eq (m : ℕ) :
    swapCasimir s m = parabolic _ _ le_rfl (HeckeA.casimir s (m + 1)) := by
  rw [HeckeA.casimir, map_sum, ← Equiv.sum_comp (Equiv.inv _)]
  exact Finset.sum_congr rfl fun w _ => by
    rw [permCross_eq, permCross_eq, onBundles_eq, Equiv.inv_apply]

end Published2.Links.HeckeCasimir
