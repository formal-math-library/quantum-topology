import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsRegular
import Canon.Published2.BimoduleEndofunctor

/-!
# The half-braiding of a bimodule endofunctor

For an endofunctor `F` of a monoidal category that commutes with both regular actions, the proofs
use the half-braiding `F 𝟙 ⊗ c ≅ F c ≅ c ⊗ F 𝟙` of the object `F 𝟙`.  The official half-braiding is
defined for the bimodule endofunctors, which are also right exact and linear.

## Main results

* `Published2.Links.BimoduleEndofunctor.halfBraidingAtUnit_eq`: the half-braidings agree.
-/

open CategoryTheory MonoidalCategory TensorCat BraidedDualizability.ThreeCells

universe w v u

namespace Published2.Links.BimoduleEndofunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

/-- **The half-braidings agree**, for every right exact linear functor `F` that commutes with both
regular actions in a compatible way, that is, for every bimodule endofunctor. -/
theorem halfBraidingAtUnit_eq (F : C ⥤ C) [F.LeftLinear C] [F.RightLinear C]
    (h : IsRightExactLinear k F)
    (hF : ∀ c m d : C, F.map (α_ c m d).hom ≫ (leftLineator F c (m ⊗ d)).inv ≫
      c ◁ (rightLineator F m d).inv = (rightLineator F (c ⊗ m) d).inv ≫
        (leftLineator F c m).inv ▷ d ≫ (α_ c (F.obj m) d).hom) :
    halfBraidingAtUnit F hF = Published2.BimoduleEndofunctor.halfBraiding
      { toFunctor := F, isRightExactLinear := h, middle := hF } := by
  have hβ {X : C} {β γ : HalfBraiding X} (h : ∀ U, β.β U = γ.β U) : β = γ := by
    obtain ⟨_, _, _⟩ := β
    obtain ⟨_, _, _⟩ := γ
    obtain rfl := funext h
    rfl
  refine hβ fun c => ?_
  change (rightLineator F (𝟙_ C) c ≪≫ F.mapIso (λ_ c)) ≪≫
    (leftLineator F c (𝟙_ C) ≪≫ F.mapIso (ρ_ c)).symm =
      rightLineator F (𝟙_ C) c ≪≫ F.mapIso (λ_ c ≪≫ (ρ_ c).symm) ≪≫ (leftLineator F c (𝟙_ C)).symm
  ext
  simp

end Published2.Links.BimoduleEndofunctor
