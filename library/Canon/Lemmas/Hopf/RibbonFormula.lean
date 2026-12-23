/-
The formula `∑ S(R₁) g R₂` for the ribbon element, evaluated on the balancing element.
-/
import Canon.Lemmas.Hopf.Ribbon

/-!
# The formula `v = ∑ S(R₁) g R₂` for a ribbon element

For a two-tensor `R = ∑ R₁ ⊗ R₂` of a Hopf algebra `A` and an element `g`, the map
`a ⊗ b ↦ S(a) g b` sends `R` to `S(u) g` when `S²(x) = g x g⁻¹`, where `u = ∑ S(R₂) R₁` is the
Drinfeld element (`Hopf.lift_antipode_mul_eq`).  For a ribbon element `v` and its balancing
element `g = u v⁻¹` this is `v` itself
(`Hopf.IsRibbonElement.lift_antipode_mul_balancingElement`): the formula for the ribbon element
of a quantum group in terms of the universal R-matrix and the balancing element is a consequence
of the axioms of a ribbon element.
-/

namespace Hopf

open TensorProduct HopfAlgebra

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [HopfAlgebra k A]

/-- For an element `g` with `S(g) g = 1` and `S²(x) = g x S(g)`, the map `a ⊗ b ↦ S(a) g b`
sends a two-tensor `T` to `S(u_T) g`, where `u_T = ∑ S(T₂) T₁`. -/
theorem lift_antipode_mul_eq {g : A} (hgg : antipode k g * g = 1)
    (hanti : ∀ x : A, antipode k (antipode k x) = g * x * antipode k g) (T : A ⊗[k] A) :
    TensorProduct.lift ((LinearMap.mul k A).compl₁₂
        (LinearMap.mulRight k g ∘ₗ antipode k) LinearMap.id) T =
      antipode k (drinfeldElement k T) * g := by
  induction T using TensorProduct.induction_on with
  | zero => simp [drinfeldElement]
  | tmul a b =>
    have hd : drinfeldElement k (a ⊗ₜ[k] b) = antipode k b * a := by simp [drinfeldElement]
    rw [hd, antipode_mul_antidistrib, hanti b]
    calc TensorProduct.lift ((LinearMap.mul k A).compl₁₂
            (LinearMap.mulRight k g ∘ₗ antipode k) LinearMap.id) (a ⊗ₜ[k] b)
          = antipode k a * g * b := rfl
      _ = antipode k a * (g * b * (antipode k g * g)) := by rw [hgg, mul_one, mul_assoc]
      _ = antipode k a * (g * b * antipode k g) * g := by simp only [mul_assoc]
  | add x y hx hy =>
    have hd : drinfeldElement k (x + y) = drinfeldElement k x + drinfeldElement k y := by
      simp [drinfeldElement]
    rw [map_add, hx, hy, hd, map_add, add_mul]

/-- The formula against the axioms: for a ribbon element `v` of a Hopf algebra with two-tensor
`R = ∑ R₁ ⊗ R₂`, and its balancing element `g = u v⁻¹`, the sum `∑ S(R₁) g R₂` is `v`. -/
theorem IsRibbonElement.lift_antipode_mul_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    TensorProduct.lift ((LinearMap.mul k A).compl₁₂
        (LinearMap.mulRight k (balancingElement k R v) ∘ₗ antipode k) LinearMap.id) R = v := by
  have hpiv := hv.isPivotalElem_balancingElement
  have hgg : antipode k (balancingElement k R v) * balancingElement k R v = 1 :=
    hpiv.isGroupLikeElem.antipode_mul_cancel
  have hgv : balancingElement k R v * v = drinfeldElement k R :=
    balancingElement_mul hv.isUnit_ribbon
  have hsq := hv.sq
  have hc := hv.central
  rw [lift_antipode_mul_eq k hgg hpiv.antipode_antipode]
  generalize balancingElement k R v = g at hgg hgv ⊢
  -- `S(u) g = v`, from `v² = u S(u)`, `u = g v` and the centrality of `v`
  generalize drinfeldElement k R = u at hgv hsq ⊢
  generalize antipode k u = s at hsq ⊢
  generalize antipode k g = g' at hgg
  have h3 : v = g * s := by
    apply hv.isUnit_ribbon.mul_left_cancel
    calc v * v = g * v * s := by rw [hsq, hgv]
      _ = v * (g * s) := by rw [← hc g, mul_assoc]
  calc s * g = g' * g * s * g := by rw [hgg, one_mul]
    _ = g' * (g * s) * g := by simp only [mul_assoc]
    _ = g' * (v * g) := by rw [← h3, mul_assoc]
    _ = g' * (g * v) := by rw [hc g]
    _ = v := by rw [← mul_assoc, hgg, one_mul]

end Hopf
