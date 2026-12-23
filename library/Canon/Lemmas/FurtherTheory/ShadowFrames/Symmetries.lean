/-
The symmetries of the values at the vertices of a frame.
-/
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.Symmetry
import Canon.Lemmas.FurtherTheory.ShadowFrames.Relist

/-!
# Symmetries of the pairing and of the 6j-symbol, for recast vectors

The tetrahedral symmetries of `FurtherTheory.TetrahedralSymbol`, with the vectors moved to equal
legs by `Geometry.SimplicialComplex.recast` as at the vertices of a frame.

## Main results

* `FurtherTheory.ShadowFrames.multiplicityPairing_symm`
* `FurtherTheory.ShadowFrames.normalisedSixJ_rotate`,
  `FurtherTheory.ShadowFrames.normalisedSixJ_mirror`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing of opposite germs is symmetric. -/
theorem multiplicityPairing_symm (hθ : IsTwist θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z) (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V g (recast V f) = multiplicityPairing k θ V f g := by
  rw [recast_eq V f (by simp [negLeg]) (by simp [negLeg]) (by simp [negLeg])]
  exact TetrahedralSymbol.multiplicityPairing_symm hθ f g

variable [IsFusion k C] (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
  (hr : ∀ i, r i ≠ 0)

include hθ h hr

omit [IsFusion k C] in
/-- **The outer nodes moved on by one.** -/
theorem normalisedSixJ_rotate {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V (a := negLeg c) (b := d) (c := e) (d := f) (e := negLeg a) (f := b)
        f₁ f₂ (recast V f₀) (swapFirst k V r (swapLast k V r f₃)) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  rw [recast_eq V f₀ (by simp [negLeg]) (by simp) (by simp [negLeg])]
  exact TetrahedralSymbol.normalisedSixJ_rotate hθ h hr f₀ f₁ f₂ f₃

/-- **The last two nodes exchanged**, all four relisted. -/
theorem normalisedSixJ_mirror {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V (a := b) (b := a) (c := c) (d := e) (e := d) (f := negLeg f)
        (swapFirst k V r f₀) (swapLast k V r f₁) (swapFirst k V r f₃)
        (recast V (swapFirst k V r f₂)) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  rw [recast_eq V (swapFirst k V r f₂) (by simp [negLeg]) (by simp [negLeg]) (by simp [negLeg])]
  exact TetrahedralSymbol.normalisedSixJ_mirror hθ h hr f₀ f₁ f₂ f₃

end FurtherTheory.ShadowFrames

end
