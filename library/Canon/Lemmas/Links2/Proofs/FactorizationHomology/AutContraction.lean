/-
The contraction that determines the moment map of a braided module category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMapCentral

/-!
# The contraction of a moment map

Officially the moment map of an object `N` of a braided module category is described by its values
on the tensor products of the duals `V*` with `V`: these are adjunct to the maps that apply the
braiding automorphism of `N` and `V*` beside `V` and then evaluate.  The proofs have a name for
these maps, `FactorizationHomology.Bridge.autContraction`.

## Main results

* `Published2.Links.FactorizationHomology.isMomentMap_aut_iff`: the moment map is the map whose
  values are adjunct to these contractions.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction
open FactorizationHomology.Bridge (autContraction besideAut)

universe v u u'

namespace Published2.Links.FactorizationHomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction C M]

/-- **The contractions give the moment map.**  For every braided module category, every object `N`
of it and every coend algebra, a map from the coend to the internal endomorphisms of `N` is
officially the moment map of `N` if and only if its value on `V* ⊗ V` is adjunct to the contraction
of the proofs, for every `V` with a dual. -/
theorem isMomentMap_aut_iff (E : TensorCat.BraidedModuleCategory C M)
    (F : BraidedCategory.CoendAlgebra C) (N : M) [(actionLeft C N).IsLeftAdjoint]
    (ρ : F.X ⟶ (internalEnd N).X) :
    IsMomentMap F N E.aut ρ ↔ ∀ (V : C) [HasRightDual V],
      N ⊴ᵣ (F.ι V ≫ ρ) ≫ internalHomEv N N = autContraction E N V := by
  have h (V : C) [HasRightDual V] : autContraction E N V =
      (αᵣ N (Vᘁ : C) V).hom ≫ (E.aut N (Vᘁ : C)).hom ⊵ᵣ V ≫ (αᵣ N (Vᘁ : C) V).inv ≫
        N ⊴ᵣ ε_ V (Vᘁ : C) ≫ (ρᵣ N).hom := by
    simp only [autContraction, besideAut, Category.assoc]
  simp only [h]
  exact and_iff_right fun f g => E.aut_naturality f g

end Published2.Links.FactorizationHomology
