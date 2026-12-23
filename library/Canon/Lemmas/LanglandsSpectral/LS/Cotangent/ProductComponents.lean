import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearFunctors
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Components over a product of vector spaces

A left fibration over simplicial modules that is local along pullback squares with a surjective
leg and has a weakly contractible fibre over zero takes a product of vector spaces in degree zero
to pairs of components.

## Main results

* `LanglandsSpectral.preservesPairs_componentsFunctor`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

/-- The square of a product of modules over the zero module. -/
abbrev productSquare (V W : ModuleCat.{u} K) : WithInitial WalkingCospan ⥤ ModuleCat.{u} K :=
  WithInitial.lift (cospan (0 : V ⟶ ModuleCat.of K PUnit.{u + 1}) (0 : W ⟶ ModuleCat.of K PUnit))
    (Z := ModuleCat.of K (V × W))
    (fun j => match j with
      | none => 0
      | some WalkingPair.left => ModuleCat.ofHom (LinearMap.fst K V W)
      | some WalkingPair.right => ModuleCat.ofHom (LinearMap.snd K V W))
    (fun i j f => (ModuleCat.hom_ext (LinearMap.ext fun z => by
      rcases f with _ | h
      · simp
      · cases h <;> simp)))

/-- The square of a product is a pullback. -/
theorem isPullback_productSquare (V W : ModuleCat.{u} K) :
    IsPullback (C := ModuleCat.{u} K) (P := ModuleCat.of K (V × W))
      (ModuleCat.ofHom (LinearMap.fst K V W)) (ModuleCat.ofHom (LinearMap.snd K V W))
      (0 : V ⟶ ModuleCat.of K PUnit.{u + 1}) (0 : W ⟶ ModuleCat.of K PUnit) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => ModuleCat.ofHom (LinearMap.prod s.fst.hom s.snd.hom))
    (fun s => rfl) (fun s => rfl)
    (fun s m h₁ h₂ => ModuleCat.hom_ext (LinearMap.ext fun z => Prod.ext
      (ConcreteCategory.congr_hom h₁ z) (ConcreteCategory.congr_hom h₂ z)))⟩⟩

/-- **The components over a product are the pairs of components.** -/
theorem preservesPairs_componentsFunctor (hD : leftFibrations D.hom)
    (hpullback : ∀ S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K),
      IsPullback (S.map (WithInitial.homTo WalkingCospan.left))
        (S.map (WithInitial.homTo WalkingCospan.right))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) →
      (∀ n, Function.Surjective
        ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) →
      IsLocalAlong (Over.homMk cospanShape rfl :
        Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S)) D)
    (hzero : HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit
      (moduleFibre D ((Functor.const _).obj (ModuleCat.of K PUnit.{u + 1}))))) :
    PreservesPairs (Functor.const SimplexCategoryᵒᵖ ⋙ componentsFunctor hD) := by
  intro V W
  let S := productSquare V W ⋙ Functor.const SimplexCategoryᵒᵖ
  have hS := (isPullback_productSquare V W).map (Functor.const SimplexCategoryᵒᵖ)
  have sq := fun xl xr => exists_squarePoint_of_edges hD
    (hpullback S hS fun n y => ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩)
    (moduleDiagram_app_mk₀ S _) (moduleDiagram_app_mk₀ S _) (moduleDiagram_app_mk₀ S _)
    (moduleDiagram_app_mk₀ S _) _ (moduleDiagram_app_edgeMk S _) _
    (moduleDiagram_app_edgeMk S _) hzero xl xr
  refine ⟨fun z z' h => ?_, fun ⟨x, y⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective z
    obtain ⟨x', rfl⟩ := π₀.mk_surjective z'
    obtain ⟨xl, hxl⟩ := Transports.exists_right hD
      (arrowClass (S.map (WithInitial.homTo WalkingCospan.left))) x
    obtain ⟨xr, hxr⟩ := Transports.exists_right hD
      (arrowClass (S.map (WithInitial.homTo WalkingCospan.right))) x
    have hl : Transports (arrowClass (S.map (WithInitial.homTo WalkingCospan.left))) x' xl :=
      exists_transports_of_map_eq hD _
        ((congrArg Prod.fst h).symm.trans (componentsFunctor_map_mk hD _ hxl))
    have hr : Transports (arrowClass (S.map (WithInitial.homTo WalkingCospan.right))) x' xr :=
      exists_transports_of_map_eq hD _
        ((congrArg Prod.snd h).symm.trans (componentsFunctor_map_mk hD _ hxr))
    obtain ⟨w, -, huniq⟩ := sq xl xr
    exact (huniq x hxl hxr).trans (huniq x' hl hr).symm
  · obtain ⟨xl, rfl⟩ := π₀.mk_surjective x
    obtain ⟨xr, rfl⟩ := π₀.mk_surjective y
    obtain ⟨w, ⟨hl, hr⟩, -⟩ := sq xl xr
    exact ⟨π₀.mk w, Prod.ext
      (componentsFunctor_map_mk hD (S.map (WithInitial.homTo WalkingCospan.left)) hl)
      (componentsFunctor_map_mk hD (S.map (WithInitial.homTo WalkingCospan.right)) hr)⟩

end LanglandsSpectral

end
