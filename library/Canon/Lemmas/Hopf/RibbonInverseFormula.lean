/-
The formula `∑ R₂ g R₁` for the inverse of the ribbon element, evaluated on the balancing element.
-/
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The formula `v⁻¹ = ∑ R₂ g R₁` for a ribbon element

For a two-tensor `R = ∑ R₁ ⊗ R₂` of a Hopf algebra `A` and an element `g` with `S(g) g = 1` and
`S²(x) = g x S(g)`, the map `a ⊗ b ↦ b g a` sends `R` to `(∑ R₂ S²(R₁)) g`
(`Hopf.lift_flip_mul_eq`).  For a universal R-matrix the first factor is the inverse of the
Drinfeld element `u`, so that for a ribbon element `v` and its balancing element `g = u v⁻¹` the
sum `∑ R₂ g R₁` is `v⁻¹` (`Hopf.IsRibbonElement.lift_flip_mul_balancingElement`), and its product
with `∑ S(R₁) g R₂` is `1` on either side.
-/

namespace Hopf

open TensorProduct HopfAlgebra

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [HopfAlgebra k A]

/-- For an element `g` with `S(g) g = 1` and `S²(x) = g x S(g)`, the map `a ⊗ b ↦ b g a` sends a
two-tensor `T` to `(∑ T₂ S²(T₁)) g`. -/
theorem lift_flip_mul_eq {g : A} (hgg : antipode k g * g = 1)
    (hanti : ∀ x : A, antipode k (antipode k x) = g * x * antipode k g) (T : A ⊗[k] A) :
    TensorProduct.lift ((LinearMap.mul k A).flip.compl₁₂ LinearMap.id
        (LinearMap.mulRight k g)) T = drinfeldInvMap k T * g := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [drinfeldInvMap_tmul, hanti a]
    calc TensorProduct.lift ((LinearMap.mul k A).flip.compl₁₂ LinearMap.id
            (LinearMap.mulRight k g)) (a ⊗ₜ[k] b)
          = b * g * a := rfl
      _ = b * (g * a * (antipode k g * g)) := by rw [hgg, mul_one, mul_assoc]
      _ = b * (g * a * antipode k g) * g := by simp only [mul_assoc]
  | add x y hx hy => rw [map_add, hx, hy, map_add, add_mul]

/-- The formula against the axioms: for a ribbon element `v` of a Hopf algebra with two-tensor
`R = ∑ R₁ ⊗ R₂`, and its balancing element `g = u v⁻¹`, the sum `∑ R₂ g R₁` is the inverse of
`v`. -/
theorem IsRibbonElement.lift_flip_mul_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    TensorProduct.lift ((LinearMap.mul k A).flip.compl₁₂ LinearMap.id
        (LinearMap.mulRight k (balancingElement k R v))) R = Ring.inverse v := by
  have hpiv := hv.isPivotalElem_balancingElement
  rw [lift_flip_mul_eq k hpiv.isGroupLikeElem.antipode_mul_cancel hpiv.antipode_antipode,
    balancingElement, ← mul_assoc, drinfeldElement_eq,
    hv.toIsUniversalRMatrix.drinfeldInvMap_mul_drinfeldMap, one_mul]

end Hopf
