import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.FurtherTheory.IntegralTransform.FinalArrows
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# The inverse of a monoidal isomorphism as a linear right adjoint

A monoidal functor is linear over every monoidal infinity-category that maps to its source.  If it
has an inverse, the inverse is its right adjoint among linear functors, and preserves colimits.

## Main results

* `FurtherTheory.IntegralTransform.exists_isLinearFunctor`
* `FurtherTheory.IntegralTransform.exists_isLinearAdjunction_of_inverse`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor

namespace FurtherTheory.IntegralTransform

variable {A C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {g : A ⟶ C} {h : C ⟶ E} {h' : E ⟶ C}

/-- A monoidal functor is linear over every monoidal infinity-category that maps to its source. -/
theorem exists_isLinearFunctor {g' : A ⟶ E} (e : g ≫ h = g') (hp : IsCoCartesianFibration p)
    (hqC : IsCoCartesianFibration qC) (hqE : IsCoCartesianFibration qE)
    (hg : IsMonoidalFunctor p qC g) (hh : IsMonoidalFunctor qC qE h) :
    ∃ φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE g',
      IsLinearFunctor p (toAlgebra qC g) (toAlgebra qE g') φ ∧
        φ ≫ arrow qE g' = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map h := by
  subst e
  obtain ⟨φ, hφ, hφa⟩ := hh.exists_moduleMap g
  exact ⟨φ, ⟨hφ, fun _ he => hh.isCoCartesianEdge_moduleMap hφ hφa hg hp hqC hqE he⟩, hφa⟩

/-- **The inverse of a monoidal isomorphism is its linear right adjoint**, and preserves small
colimits. -/
theorem exists_isLinearAdjunction_of_inverse (hp : IsCoCartesianFibration p)
    (hqC : IsCoCartesianFibration qC) (hqE : IsCoCartesianFibration qE)
    (hg : IsMonoidalFunctor p qC g) (hh : IsMonoidalFunctor qC qE h)
    (hh' : IsMonoidalFunctor qE qC h') (h₁ : h ≫ h' = 𝟙 C) (h₂ : h' ≫ h = 𝟙 E) :
    ∃ (hM : Quasicategory (leftModuleOfFunctor qC g))
      (hN : Quasicategory (leftModuleOfFunctor qE (g ≫ h)))
      (φ : (⟨_, hM⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN⟩) (R : (⟨_, hN⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM⟩)
      (adj : InfinityCat.Adjunction φ R)
      (hadj : IsLinearAdjunction p (toAlgebra qC g) (toAlgebra qE (g ≫ h)) adj),
      φ.hom ≫ arrow qE (g ≫ h) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map h ∧
        SSet.PreservesSmallColimits.{w} hadj.2.1.underlying := by
  have hgE := isMonoidalFunctor_comp hg hh
  obtain ⟨φ, hφ, hφa⟩ := exists_isLinearFunctor rfl hp hqC hqE hg hh
  obtain ⟨ψ, hψ, hψa⟩ := exists_isLinearFunctor (g' := g)
    (by rw [Category.assoc, h₁, Category.comp_id]) hp hqE hqC hgE hh'
  have ext : ∀ {D : SSet.{u}} {q : D ⟶ NDelta.{u} 1} {f : A ⟶ D}
      {x : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f}, x ≫ toAlgebra q f = toAlgebra q f →
        x ≫ arrow q f = arrow q f → x = 𝟙 _ := fun hx hy =>
    pullback.hom_ext (hx.trans (Category.id_comp _).symm) ((cancel_mono (selfTensored _).ι).1
      ((Category.assoc _ _ _).trans (hy.trans (Category.id_comp _).symm)))
  have h₃ : φ ≫ ψ = 𝟙 _ := ext (by rw [Category.assoc, hψ.1, hφ.1]) (by
    rw [Category.assoc, hψa, reassoc_of% hφa, ← Functor.map_comp, h₁,
      CategoryTheory.Functor.map_id, Category.comp_id])
  have h₄ : ψ ≫ φ = 𝟙 _ := ext (by rw [Category.assoc, hφ.1, hψ.1]) (by
    rw [Category.assoc, hφa, reassoc_of% hψa, ← Functor.map_comp, h₂,
      CategoryTheory.Functor.map_id, Category.comp_id])
  have := hp.1
  have : InnerFibration (toAlgebra qC g ≫ p) := (hg.isCoCartesianFibration_module hp hqC).1
  have : InnerFibration (toAlgebra qE (g ≫ h) ≫ p) := (hgE.isCoCartesianFibration_module hp hqE).1
  have := quasicategory_nDelta_one.{u}
  have hM := quasicategory_of_innerFibration (toAlgebra qC g ≫ p)
  have hN := quasicategory_of_innerFibration (toAlgebra qE (g ≫ h) ≫ p)
  refine ⟨hM, hN, ObjectProperty.homMk φ, ObjectProperty.homMk ψ,
    { unit := fst _ _
      counit := fst _ _
      ι₀_unit := rfl
      ι₁_unit := h₃.symm
      ι₀_counit := h₄.symm
      ι₁_counit := rfl
      left_triangle := ⟨fst _ _ ≫ φ, rfl, rfl, rfl⟩
      right_triangle := ⟨fst _ _ ≫ ψ, rfl, rfl, rfl⟩ },
    ⟨hφ, hψ, rfl, rfl, ⟨fst _ _ ≫ φ, ?_, rfl, rfl, rfl⟩, fst _ _ ≫ ψ, ?_, rfl, rfl, rfl⟩, hφa, ?_⟩
  · rw [Category.assoc, hφ.1]
  · rw [Category.assoc, hψ.1]
  · have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
      quasicategory_fibre _ _
    have : Quasicategory (tensoredUnderlying p (toAlgebra qE (g ≫ h)) : SSet.{u}) :=
      quasicategory_fibre _ _
    have eφ : hφ.underlying ≫ (tensoredUnderlying p _).ι = (tensoredUnderlying p _).ι ≫ φ :=
      Subcomplex.lift_ι _ (range_fibre_le φ (by rw [← Category.assoc, hφ.1]) _)
    have eψ : hψ.underlying ≫ (tensoredUnderlying p _).ι = (tensoredUnderlying p _).ι ≫ ψ :=
      Subcomplex.lift_ι _ (range_fibre_le ψ (by rw [← Category.assoc, hψ.1]) _)
    have : IsIso hψ.underlying := ⟨hφ.underlying, by
      rw [← cancel_mono (tensoredUnderlying p (toAlgebra qE (g ≫ h))).ι, Category.assoc, eφ,
        reassoc_of% eψ, h₄, Category.comp_id, Category.id_comp], by
      rw [← cancel_mono (tensoredUnderlying p (toAlgebra qC g)).ι, Category.assoc, eψ,
        reassoc_of% eφ, h₃, Category.comp_id, Category.id_comp]⟩
    exact (isEquivalence_of_isIso hψ.underlying).preservesSmallColimits

end FurtherTheory.IntegralTransform
