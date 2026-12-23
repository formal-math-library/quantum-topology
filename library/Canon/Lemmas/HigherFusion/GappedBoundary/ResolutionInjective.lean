import Canon.Lemmas.HigherCat.Strictification
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# The map to the resolution is injective

* `HigherFusion.mono_of_anodyneExtensions`: anodyne extensions are monomorphisms.
* `HigherFusion.resolutionUnit_injective`: the map of a `Γ`-object to its resolution
  is injective on simplices.
-/

open CategoryTheory Simplicial MorphismProperty

universe u

namespace HigherFusion

open HigherCat

/-- Anodyne extensions are monomorphisms. -/
theorem mono_of_anodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : SSet.anodyneExtensions f) : Mono f := by
  have hle : SSet.anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
    rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape, retracts_le_iff]
    refine le_trans (transfiniteCompositionsOfShape_monotone ℕ ?_)
      ((monomorphisms SSet.{u}).transfiniteCompositionsOfShape_le ℕ)
    rw [pushouts_le_iff, coproducts_le_iff]
    exact SSet.modelCategoryQuillen.J_le_monomorphisms
  exact hle f h

/-- The map to the resolution is injective on simplices. -/
theorem resolutionUnit_injective {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : SegalGamma)
    (l : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((((symmMonoidalFun.resolutionUnit A).app m).app l).app Δ) := by
  intro x y h
  have : Mono (kanReplacementUnit.app ((cobar (Functor.uncurry.obj A)).obj (m, l))) :=
      mono_of_anodyneExtensions
    (anodyneExtensions_kanReplacementUnit_app ((cobar (Functor.uncurry.obj A)).obj (m, l)))
  let k := kanReplacementUnit.app ((cobar (Functor.uncurry.obj A)).obj (m, l))
  have hk : Function.Injective (k.app Δ) := (CategoryTheory.mono_iff_injective _).1
    (inferInstanceAs (Mono (k.app Δ)))
  have e : ((cobar.unit (Functor.uncurry.obj A)).app (m, l)).app Δ x =
      ((cobar.unit (Functor.uncurry.obj A)).app (m, l)).app Δ y := hk h
  have hx := fun z => congrArg (fun t => t.app Δ z) (cobar.unit_eval (Functor.uncurry.obj A) (m, l))
  exact (hx x).symm.trans ((congrArg ((cobar.eval (Functor.uncurry.obj A) (m, l)).app Δ)
      e).trans (hx y))

end HigherFusion
