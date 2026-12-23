/-
Representatives in the restriction of a theory with ribbon graphs.
-/
import Canon.FurtherTheory.RestrictedTheory
import Canon.Lemmas.FurtherTheory.PlainRepresentatives

/-!
# Representatives in a restriction

* `FurtherTheory.isRestriction_of_representatives`: a restriction may be checked on any cobordisms
  without ribbons and on the identity cylinders.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S)}

/-- A restriction may be checked on any cobordisms without ribbons and on the identity
cylinders. -/
theorem isRestriction_of_representatives (h : IsGraphFunctor obj map μ u)
    (hmap : ∀ (S S' : ExtendedSurface) (X : ExtendedBordismB S S'),
      ∃ M : DecoratedCobordism (DecoratedSurface.ofExtended (C := C) S) (.ofExtended S'),
        M.toBordismB = X.toBordismB ∧ M.weight = X.weight ∧ M.graph.figure = (∅, ∅) ∧
          Z.map X = (map M).hom)
    (hunit : Z.unit.symm 1 = u.hom.hom (1 : ℂ))
    (htensor : ∀ (S S' : ExtendedSurface) (M : DecoratedCobordism
        ((DecoratedSurface.ofExtended (C := C) S).sum (.ofExtended S')) (.ofExtended (S.sum S'))),
      M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _) →
        ∀ (v : obj (.ofExtended S)) (w : obj (.ofExtended S')),
          Z.tensor S S' (v ⊗ₜ[ℂ] w) = (map M).hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w))) :
    IsRestriction obj map μ u Z where
  isGraphFunctor := h
  map_eq {S S'} X := by
    obtain ⟨M, hW, hn, hM, he⟩ := hmap S S' X
    exact he.trans (congrArg ModuleCat.Hom.hom (h.map_congr _ _
      (isDiffeomorphic_of_figure_eq_empty hW hn hM
        (CobordismGraph.figure_withoutRibbons (S := .ofExtended S) (S' := .ofExtended S') rfl rfl
          X.toBordismB))))
  unit_eq := LinearMap.ext_ring hunit
  tensor_eq S S' := TensorProduct.ext' (htensor S S' _ (isMappingCylinder_plain_sum S S' _))

end FurtherTheory

end
