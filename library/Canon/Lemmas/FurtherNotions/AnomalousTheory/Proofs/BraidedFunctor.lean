/-
Symmetric monoidal functors on filled surfaces are braided functors.
-/
import Canon.Lemmas.FurtherNotions.FilledBordism.Witnesses.EveryObject
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Braided
import Canon.Lemmas.TensorCat.Functor
import Canon.FurtherNotions.AnomalousTheory
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# Symmetric monoidal functors on filled surfaces

Every object of `filledBord E` comes from a filled surface, so the filled surfaces form the same
category. With disjoint unions as tensor products it is symmetric monoidal, and the functors on it
that `FurtherNotions.FilledSurface.TensorFunctor` has are, up to isomorphism, the braided functors.

## Main results

* `FurtherNotions.FilledSurface.isEquivalence_toFilledBord`: the filled surfaces are the same category.
* `FurtherNotions.FilledSurface.exists_forall_tensorFunctor_iff`: the functors are the braided ones.
-/

open CategoryTheory MonoidalCategory HigherCat Bundle BordismB

universe v u

noncomputable section

namespace FurtherNotions.FilledSurface

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
  Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)

/-- **The filled surfaces form the category of filled cobordisms.** -/
theorem isEquivalence_toFilledBord : (toFilledBord hφ).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun c => by
    obtain ⟨N, hN⟩ := exists_filledSurface_cell_eq hφ c.as
    exact ⟨N, ⟨eqToIso (congrArg hoCat.mk hN)⟩⟩⟩

variable [MonoidalCategory (hoCat ((filledBord E).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((filledBord E).obj (1 : ℕ)))] (I : InducedComparisons (filledBord E))

include I in
/-- Let the filled surfaces form a symmetric monoidal category which is that of `filledBord E`. A
functor on them is braided exactly if it is the one of a `TensorFunctor`, up to isomorphism. -/
theorem exists_tensorFunctor_iff [MonoidalCategory (FilledSurface hφ)]
    [SymmetricCategory (FilledSurface hφ)] [(toFilledBord hφ).Braided] {C : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] (F : FilledSurface hφ ⥤ C) :
    (∃ M : TensorFunctor hφ C, Nonempty (M.functor ≅ F)) ↔ Nonempty F.Braided := by
  have := isEquivalence_toFilledBord hφ
  constructor
  · rintro ⟨⟨_, V, τ, rfl⟩, ⟨i⟩⟩
    obtain ⟨_, -⟩ := HoTensorStructure.exists_ofBraided_eq I
      (fun m => I.isSymmetricMonoidal.isEquivalence_hoSegalFunctor m) τ
    let _ : F.Monoidal := Functor.Monoidal.transport i
    have := Functor.Monoidal.natTransIsMonoidal_of_transport i
    exact ⟨{ braided := (Functor.LaxBraided.ofNatIso i).braided }⟩
  · rintro ⟨_⟩
    let e := (toFilledBord hφ).asEquivalence
    let _ : e.functor.Braided := ‹(toFilledBord hφ).Braided›
    let _ : e.inverse.Braided := TensorCat.inverseBraided e
    exact ⟨⟨_, e.inverse ⋙ F, HoTensorStructure.ofBraided I _, rfl⟩,
      ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm F ≪≫
        F.leftUnitor⟩⟩

include I in
/-- **Symmetric monoidal functors on filled surfaces.** The filled surfaces form a symmetric
monoidal category which is that of `filledBord E`, with disjoint unions as tensor products. The
functors on it that a `TensorFunctor` has are, up to isomorphism, the braided functors. -/
theorem exists_forall_tensorFunctor_iff :
    ∃ (_ : MonoidalCategory (FilledSurface hφ)) (_ : SymmetricCategory (FilledSurface hφ)),
      Nonempty (toFilledBord hφ).Braided ∧
      ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
        (F : FilledSurface hφ ⥤ C),
        (∃ M : TensorFunctor hφ C, Nonempty (M.functor ≅ F)) ↔ Nonempty F.Braided := by
  have := isEquivalence_toFilledBord hφ
  let e := (toFilledBord hφ).asEquivalence.symm
  let _ : MonoidalCategory (FilledSurface hφ) :=
    (inferInstance : MonoidalCategory (Monoidal.Transported e))
  let _ : SymmetricCategory (FilledSurface hφ) :=
    (inferInstance : SymmetricCategory (Monoidal.Transported e))
  let _ : (toFilledBord hφ).Braided :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  exact ⟨_, _, ⟨inferInstance⟩, fun C _ _ _ F => exists_tensorFunctor_iff hφ I F⟩

end FurtherNotions.FilledSurface
