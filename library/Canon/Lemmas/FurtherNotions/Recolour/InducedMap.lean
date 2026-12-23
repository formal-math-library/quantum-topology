import Canon.Lemmas.FurtherNotions.Recolour.Composition
import Canon.StandardForms.SkeinBaseChange.InducedMap

/-!
# Composition of the maps of skein modules induced by functors

## Main results

* `FurtherNotions.Recolour.isInducedMap_comp`: the map induced by `Φ ⋙ Ψ` is the composite of the
  maps induced by `Φ` and by `Ψ`.
-/

open CategoryTheory MonoidalCategory TensorProduct StandardForms.SkeinBaseChange
open scoped ContDiff

namespace FurtherNotions.Recolour

variable {k K L : Type*} [CommRing k] [CommRing K] [CommRing L] [Algebra k K] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]
  {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V]
  {W : Type*} [Category W] [MonoidalCategory W] [RightRigidCategory W] [BraidedCategory W]
  [Preadditive W] [Linear K W] [MonoidalPreadditive W] [MonoidalLinear K W]
  {U : Type*} [Category U] [MonoidalCategory U] [RightRigidCategory U] [BraidedCategory U]
  [Preadditive U] [Linear L U] [MonoidalPreadditive U] [MonoidalLinear L U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {Φ : V ⥤ W} [Φ.Monoidal] {Ψ : W ⥤ U} [Ψ.Monoidal]
  {θ : 𝟭 V ≅ 𝟭 V} {θ' : 𝟭 W ≅ 𝟭 W} {θ'' : 𝟭 U ≅ 𝟭 U}

/-- **The map induced by a composite functor** is the composite of the induced maps, with the
scalars extended in two steps. -/
theorem isInducedMap_comp
    {φ : K ⊗[k] RibbonSkein.skeinModule k θ o →ₗ[K] RibbonSkein.skeinModule K θ' o}
    {ψ : L ⊗[K] RibbonSkein.skeinModule K θ' o →ₗ[L] RibbonSkein.skeinModule L θ'' o}
    (hφ : IsInducedMap Φ θ θ' φ) (hψ : IsInducedMap Ψ θ' θ'' ψ) :
    IsInducedMap (Φ ⋙ Ψ) θ θ'' (ψ ∘ₗ φ.baseChange L ∘ₗ
      (AlgebraTensorModule.cancelBaseChange k K L L
        (RibbonSkein.skeinModule k θ o)).symm.toLinearMap) := fun T T'' h => by
  obtain ⟨T', h₁, h₂⟩ := exists_isRecolouring_of_comp Φ Ψ h
  simp [hφ T T' h₁, hψ T' T'' h₂]

end FurtherNotions.Recolour
