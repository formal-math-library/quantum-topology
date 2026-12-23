import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Modular

/-!
# The S-matrix of a graded category

* `FurtherTheory.gradedSMatrix_eq_submatrix`: isomorphic sequences of objects have the same
  S-matrix, up to the numbering.
* `FurtherTheory.gradedSMatrix_symm`: the S-matrix is symmetric.
* `FurtherTheory.isModularGraded_iff_isModular_neutral`: an additive `G`-ribbon `G`-fusion category
  is `G`-modular exactly when its neutral component is a modular category.
-/

universe w w' v u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- The S-matrix is symmetric. -/
theorem gradedSMatrix_symm {n : ℕ} (I : Fin n → C) (hI : ∀ i, S.grading.component 1 (I i))
    (i j : Fin n) : gradedSMatrix S I hI i j = gradedSMatrix S I hI j i :=
  PivotalCategoryB.scalarTrace_comp_comm k _ _

/-- The trace of the double braiding of two objects depends on their isomorphism classes only. -/
theorem scalarTrace_trivialBraiding_congr {X X' Y Y' : C} (hX : S.grading.component 1 X)
    (hX' : S.grading.component 1 X') (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (a : X ≅ X') (b : Y ≅ Y') :
    PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding X hX Y).hom ≫ (S.trivialBraiding Y hY X).hom) =
      PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding X' hX' Y').hom ≫ (S.trivialBraiding Y' hY' X').hom) := by
  let P : X ⊗ Y ≅ X' ⊗ Y' := whiskerRightIso a Y ≪≫ whiskerLeftIso X' b
  have h : P.hom ≫ (S.trivialBraiding X' hX' Y').hom ≫ (S.trivialBraiding Y' hY' X').hom =
      ((S.trivialBraiding X hX Y).hom ≫ (S.trivialBraiding Y hY X).hom) ≫ P.hom := by
    have h1 := S.trivialBraiding_naturality_left hX hX' a.hom Y
    have h2 := S.trivialBraiding_naturality_right X' hX' b.hom
    have h3 := S.trivialBraiding_naturality_left hY hY' b.hom X'
    have h4 := S.trivialBraiding_naturality_right Y hY a.hom
    simp only [P, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h1, h3, reassoc_of% h4]
  rw [← Category.comp_id ((S.trivialBraiding X hX Y).hom ≫ _), ← P.hom_inv_id, ← Category.assoc,
    ← h, Category.assoc, PivotalCategoryB.scalarTrace_comp_comm]
  simp

/-- Isomorphic sequences of objects have the same S-matrix, up to the numbering. -/
theorem gradedSMatrix_eq_submatrix {n m : ℕ} {I : Fin n → C} {J : Fin m → C}
    (hI : ∀ i, S.grading.component 1 (I i)) (hJ : ∀ i, S.grading.component 1 (J i))
    (e : Fin n → Fin m) (he : ∀ i, Nonempty (I i ≅ J (e i))) :
    gradedSMatrix S I hI = (gradedSMatrix S J hJ).submatrix e e := by
  ext i j
  exact scalarTrace_trivialBraiding_congr _ _ _ _ (he i).some (he j).some

/-- **The determinant of the S-matrix does not depend on the representative set.** -/
theorem det_gradedSMatrix_eq {n m : ℕ} {I : Fin n → C} {J : Fin m → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) (hJ : S.grading.IsRepresentativeSimples k 1 J) :
    (gradedSMatrix S I hI.mem).det = (gradedSMatrix S J hJ.mem).det := by
  obtain ⟨e, he⟩ := DefectTQFT.KirbyColour.exists_equiv hI hJ
  rw [gradedSMatrix_eq_submatrix hI.mem hJ.mem e he, Matrix.det_submatrix_equiv_self]

/-- The S-matrix entry of the unit object and an object is the dimension of the latter. -/
theorem scalarTrace_trivialBraiding_unit {X : C} (hX : S.grading.component 1 X) :
    PivotalCategoryB.scalarTrace k ((S.trivialBraiding (𝟙_ C) S.grading.unit_mem X).hom ≫
        (S.trivialBraiding X hX (𝟙_ C)).hom) = PivotalCategoryB.scalarDim k X := by
  have h : (S.trivialBraiding X hX (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
    have hu : Functor.OplaxMonoidal.η (S.action.F 1) = S.action.unitIso.hom.app (𝟙_ C) := by
      rw [← cancel_epi (Functor.LaxMonoidal.ε (S.action.F 1)), Functor.Monoidal.ε_η]
      exact (NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom)).symm
    rw [BraidedGCrossed.trivialBraiding_hom, ← hu]
    exact S.braiding_unit_right 1 X hX
  rw [S.trivialBraiding_unit_left, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  exact PivotalCategoryB.scalarDim_eq_of_iso k (λ_ X)

section Neutral

variable [MonoidalPreadditive C] [MonoidalLinear k C]

attribute [local instance] neutralBraided Grading.componentRigid

local instance neutralPivotal : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- **An additive `G`-ribbon `G`-fusion category is `G`-modular exactly when its neutral component is
a modular category.** -/
theorem isModularGraded_iff_isModular_neutral [HasFiniteBiproducts C]
    (hF : IsFusionGraded k S.grading) (hR : S.IsGRibbon) :
    IsModularGraded S ↔ IsModular k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) := by
  classical
  let P := S.grading.component 1
  refine ⟨fun h => isModular_neutral h.isGModular, fun h => ⟨hF, hR, fun n I hI => ?_⟩⟩
  have := CrossedRibbon.isSpherical hR
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => S.grading.rightDual_mem hX
  obtain ⟨-, e, he⟩ := exists_equiv_simpleClass_neutral S hI
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  obtain ⟨-, _, hdet⟩ := h
  have h0 := (Matrix.nondegenerate_iff_det_ne_zero).1 hdet
  rw [← Matrix.det_submatrix_equiv_self e] at h0
  refine isUnit_iff_ne_zero.2 ?_
  convert h0 using 3
  ext i j
  rw [Matrix.submatrix_apply, gradedSMatrix, Matrix.of_apply, sMatrix,
    ← sPairing_congr _ (he i).some (he j).some,
    sPairing, ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism,
    PivotalCategoryB.scalarTrace]
  let A : P.FullSubcategory := ⟨I i, hI.mem i⟩
  let B : P.FullSubcategory := ⟨I j, hI.mem j⟩
  change _ = endScalar k (PivotalCategoryB.rightTrace ((β_ A B).hom ≫ (β_ B A).hom))
  rw [← IsSpherical.leftTrace_eq_rightTrace]
  symm
  exact endScalar_hom (hF.isGFusion.unit_end k) _

end Neutral

end FurtherTheory
