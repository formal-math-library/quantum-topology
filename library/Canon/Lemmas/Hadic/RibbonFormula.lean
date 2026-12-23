/-
The ribbon element of a topological ribbon Hopf algebra in terms of its R-matrix.
-/
import Canon.Hadic.Core
import Canon.Hadic.RibbonElement
import Canon.Lemmas.Hadic.DrinfeldGroupLike

/-!
# The ribbon element as a sum over the R-matrix

Let `A` be a topological ribbon Hopf algebra with universal R-matrix `R = ∑ R₁ ⊗ R₂` and ribbon
element `v`, and let `u` be its Drinfeld element.  Then `g = u v⁻¹` is the balanced element, the
ribbon element is `∑ S(R₁) g R₂`, and its inverse is `∑ R₂ g R₁`.

## Main results

* `Hadic.IsRibbonElement.ribbonFormula_eq`: both sums.
* `Hadic.IsUniversalRMatrix.ribbonFormula_eq_mul`: the sum `∑ S(R₁) g R₂` is `(∑ R₁ S(R₂)) g` for
  every element `g` with `g x = S²(x) g` for all `x`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}

/-- **The ribbon element as a product.**  For a universal R-matrix `R = ∑ R₁ ⊗ R₂` of a topological
Hopf algebra with antipode `S` and an element `g` with `g x = S²(x) g` for all `x`, the sum
`∑ S(R₁) g R₂` is `(∑ R₁ S(R₂)) g`. -/
theorem IsUniversalRMatrix.ribbonFormula_eq_mul (hA : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) {g : A} (hg : ∀ x : A, g * x = S (S x) * g) :
    ribbonFormula k S R g = completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ LinearMap.id S)) R * g := by
  nth_rewrite 2 [← hR.completionLinearMap_map_antipode k hA]
  exact completionLinearLift_lift_eq k _
    (LinearMap.mulRight k⟦X⟧ g ∘ₗ completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ LinearMap.id S)) ∘ₗ
        completionLinearMap k (TensorProduct.map S S))
    (fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, completionLinearMap_map_tmul,
        completionLinearLift_lift_tmul]
      simp [mul_assoc, hg]) R

namespace IsRibbonElement

variable {v : A}

/-- A ribbon element of a topological Hopf algebra is invertible, as its square is. -/
theorem isUnit_of_isAntipode (hA : IsAntipode k Δ ε S) (h : IsRibbonElement k Δ ε S R v) :
    IsUnit v := by
  have hsq : IsUnit (v * v) := by
    rw [h.sq]
    exact (h.toIsUniversalRMatrix.isUnit_drinfeldElement k hA).mul
      (h.toIsUniversalRMatrix.isUnit_antipode_drinfeldElement k hA)
  exact (Commute.isUnit_mul_iff (Commute.refl v)).1 hsq |>.1

/-- **The ribbon element of a topological ribbon Hopf algebra** with universal R-matrix
`R = ∑ R₁ ⊗ R₂` is the sum `∑ S(R₁) g R₂`, and its inverse is `∑ R₂ g R₁`, for the balanced element
`g = u v⁻¹`. -/
theorem ribbonFormula_eq (hA : IsAntipode k Δ ε S) (h : IsRibbonElement k Δ ε S R v) :
    ribbonFormula k S R (drinfeldElement k S R * Ring.inverse v) = v ∧
      ribbonInverse k R (drinfeldElement k S R * Ring.inverse v) = Ring.inverse v := by
  have hv := h.isUnit_of_isAntipode k hA
  have hg : drinfeldElement k S R * Ring.inverse v * v = drinfeldElement k S R := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hv, mul_one]
  exact ⟨h.toIsUniversalRMatrix.completionLinearLift_antipode_mul_mul_eq k hA hv h.central h.sq
    hg, (h.toIsUniversalRMatrix.inverse_eq_completionLinearLift_mul_mul k hA hv h.central
      hg).symm⟩

end IsRibbonElement

end Hadic
