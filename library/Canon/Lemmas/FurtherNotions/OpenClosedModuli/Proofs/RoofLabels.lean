/-
The roof over cells and surfaces respects the labels of free boundaries.
-/
import Canon.Lemmas.CategoryTheory.Twisted.MarkedProjections
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.LabelProjections
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Labels

/-!
# Labels over cells and surfaces

The projections to the cells and to the surfaces whose free boundaries have labels in a set `S` come
from one projection of the morphisms of the roof over the two categories.

## Main results

* `FurtherNotions.OpenClosedModuli.negligible_roof_iff`
-/

open CategoryTheory ChainFactorization Simplicial StatementNotions.OpenModuli
open SurfaceFamily (detOrientationTheory orientationTheory)

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {α β : OpenBoundary L} {n : ℕ}
  (S : Set L)

theorem openMap_mem_iff (σ : ((surfaceCategory L).hom α.1 β.1).simplices _⦋n⦌) :
    ((labelPart S α.1 β.1).surfaceClasses (detOrientationTheory L)).mem
      ((openMap α β).toFun n σ) ↔ (labelClasses S α.1 β.1).mem σ := by
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
  rw [openMap_cls]
  exact ((labelPart S α.1 β.1).oriented _).mem_classes_iff.trans (isLabelClass_cls x).symm

omit [CharZero K] in
/-- The labels of open surfaces in terms of their classes. -/
theorem equiv_labelProj (x : SurfaceChains (StatementNotions.OpenModuli.det K d α β)) :
    SurfaceChains.equiv K d α β (labelProj (K := K) (d := d) (α := α.1) (β := β.1) S x) =
      ((labelPart S α.1 β.1).surfaceClasses (detOrientationTheory L)).proj K d
        (SurfaceChains.equiv K d α β x) :=
  (equiv_open K d _).trans ((congrArg _ (classEquiv_labelProj x)).trans
    ((OrientedSimplicialSet.Part.proj_mapChains _ _ _ (openMap_mem_iff S) _).trans
      (congrArg _ (equiv_open K d x).symm)))

theorem _root_.CategoryTheory.DGSymmetricMonoidalFunctor.comp_map {R A B C : Type*} [CommRing R]
    [Category* A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
    [DGSymmetricMonoidalCategory R A] [Category* B] [Preadditive B] [Linear R B]
    [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B] [Category* C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
    (F : DGSymmetricMonoidalFunctor R A B) (G : DGSymmetricMonoidalFunctor R B C) {X Y : A}
    (f : X ⟶ Y) : (F.comp G).map f = G.map (F.map f) := rfl

omit [CharZero K] in
theorem toSurfaceClasses_labelProj {X Y : (flaggedSurfaces (orientationTheory L)).ChainCategory K d}
    (y : X ⟶ Y) : (toSurfaceClasses K d L).map
      (((labelPart S X.boundary.1 Y.boundary.1).flaggedClasses (orientationTheory L)).proj K d y) =
    ((labelPart S ((toSurfaceClasses K d L).obj X).boundary.1
      ((toSurfaceClasses K d L).obj Y).boundary.1).surfaceClasses (detOrientationTheory L)).proj K d
        ((toSurfaceClasses K d L).map y) := by
  let P := labelPart S X.boundary.1 Y.boundary.1
  exact (congrArg (((orientedFamilyMap L).functor.map _ _).mapChains K d)
    (OrientedSimplicialSet.Part.proj_mapChains _ _ _
      (P.flaggedSurfacesToSurfaces_mem_iff _) y)).trans
        (OrientedSimplicialSet.Part.proj_mapChains _ _ _ P.orientedFamilyMap_mem_iff _)

theorem labelProjection_comp {A B : Type*} [Category* A] [Preadditive A] [Linear K A]
    [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] [Category* B] [Preadditive B]
    [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
    (P : DGSymmetricMonoidalFunctor K A B) (F : DGSymmetricMonoidalFunctor K B
      (OrientedCategory.ChainCategory (StatementNotions.OpenModuli.surfaceCategory L) K d)) {X Y : A}
    {f f' : X ⟶ Y} (h : F.map (P.map f') = ((labelPart S (F.obj (P.obj X)).boundary.1
      (F.obj (P.obj Y)).boundary.1).surfaceClasses (detOrientationTheory L)).proj K d
        (F.map (P.map f))) :
    ((P.comp (F.comp (ModuliChains.ofClasses K d L))).comp
        (OpenClosedChains.openInclusion K d L)).map f' =
      (OpenClosedChains.labelProjection K d S).app _ _
        (((P.comp (F.comp (ModuliChains.ofClasses K d L))).comp
          (OpenClosedChains.openInclusion K d L)).map f) := by
  let z := F.map (P.map f)
  let g := SurfaceChains.equiv K d (F.obj (P.obj X)).boundary (F.obj (P.obj Y)).boundary
  let p := ((labelPart S (F.obj (P.obj X)).boundary.1 (F.obj (P.obj Y)).boundary.1).surfaceClasses
    (detOrientationTheory L)).proj K d
  rw [DGSymmetricMonoidalFunctor.comp_map, DGSymmetricMonoidalFunctor.comp_map,
    DGSymmetricMonoidalFunctor.comp_map, h, DGSymmetricMonoidalFunctor.comp_map,
    DGSymmetricMonoidalFunctor.comp_map, DGSymmetricMonoidalFunctor.comp_map]
  exact g.injective ((g.apply_symm_apply (p z)).trans
    ((congrArg p (g.apply_symm_apply z).symm).trans (equiv_labelProj S (g.symm z)).symm))

/-- The projections of a morphism of the roof. -/
theorem exists_roof_labels (e : roofObj K d α ⟶ roofObj K d β) :
    ∃ e' : roofObj K d α ⟶ roofObj K d β,
      (ChainDGCategory.d _ _ e = 0 → ChainDGCategory.d _ _ e' = 0) ∧
      (roofCells K d L).map e' =
        (OpenClosed.branesProjection K d S).app _ _ ((roofCells K d L).map e) ∧
      (roofChains K d L).map e' =
        (OpenClosedChains.labelProjection K d S).app _ _ ((roofChains K d L).map e) := by
  let P := labelPart S α.1 β.1
  let x : (roofObj K d α).fst ⟶ (roofObj K d β).fst := DGPullback.left _ _ e
  let y : ((flaggedSurfaces (orientationTheory L)).hom α β).Chains K d := DGPullback.right _ _ e
  have hxy : (toFlags K d L).map x = (forgetStructures K d L).map y :=
    (Category.comp_id _).symm.trans ((DGPullback.w e).trans (Category.id_comp _))
  have hy : (forgetStructures K d L).map ((P.flaggedClasses _).proj K d y) =
      (P.fillingClasses _).proj K d ((forgetStructures K d L).map y) :=
    OrientedSimplicialSet.Part.proj_mapChains _ _ _ (P.flaggedSurfacesToFlags_mem_iff _) y
  obtain ⟨e', h₁, h₂⟩ : ∃ e' : roofObj K d α ⟶ roofObj K d β, DGPullback.left _ _ e' =
      ObjectProperty.homMk (branesProj K d S x.hom) ∧
        DGPullback.right _ _ e' = (P.flaggedClasses (orientationTheory L)).proj K d y :=
    ⟨DGPullback.homMk _ _ ((Category.comp_id _).trans ((respectsLabels x).trans
      ((congrArg _ hxy).trans (hy.symm.trans (Category.id_comp _).symm)))), rfl, rfl⟩
  refine ⟨e', fun he => DGPullback.hom_ext ?_ ?_,
    congrArg (fun f : (roofObj K d α).fst ⟶ (roofObj K d β).fst => f.hom) h₁, ?_⟩
  · have h : CellList.boundaryChain K d α.1 β.1 x.hom = 0 :=
      congrArg (fun f : (roofObj K d α).fst ⟶ (roofObj K d β).fst => f.hom)
        (congrArg (DGPullback.left _ _) he)
    exact (congrArg (ChainDGCategory.d _ _) h₁).trans (ObjectProperty.hom_ext _
      ((boundaryChain_branesProj x.hom).trans ((congrArg _ h).trans (map_zero _))))
  · have h : OrientedSimplicialSet.boundary K d _ y = 0 := congrArg (DGPullback.right _ _) he
    exact (congrArg (ChainDGCategory.d _ _) h₂).trans
      (((P.flaggedClasses _).boundary_proj y).trans ((congrArg _ h).trans (map_zero _)))
  · have h := labelProjection_comp S (DGPullback.sndFunctor (toFlags K d L)
      (forgetStructures K d L)) (toSurfaceClasses K d L)
      ((congrArg (toSurfaceClasses K d L).map h₂).trans (toSurfaceClasses_labelProj S _))
    unfold roofChains forgetFlags Roof
    exact h

/-- **The roof respects the labels of free boundaries.** -/
theorem negligible_roof_iff {e : roofObj K d α ⟶ roofObj K d β}
    (he : ChainDGCategory.d _ _ e = 0) :
    (OpenClosed.branesProjection K d S).negligible ((roofCells K d L).map e) ↔
      (OpenClosedChains.labelProjection K d S).negligible ((roofChains K d L).map e) := by
  obtain ⟨e', hd, h₁, h₂⟩ := exists_roof_labels S e
  have h {C : Type u} [Category.{u} C] [Preadditive C] [Linear K C] [ChainDGCategory K C]
      [DGSymmetricMonoidalCategory K C] {F : DGSymmetricMonoidalFunctor K (Roof K d L) C}
      (hF : IsQuasiFullyFaithful F) : F.map e' ∈ LinearMap.range (ChainDGCategory.d _ _) ↔
        e' ∈ LinearMap.range (ChainDGCategory.d _ _) :=
    ⟨(hF _ _).2.1 e' (hd he), fun ⟨k, hk⟩ => ⟨F.map k, (F.map_d k).symm.trans (congrArg F.map hk)⟩⟩
  have h₃ := h (isQuasiFullyFaithful_roofCells K d L)
  have h₄ := h (isQuasiFullyFaithful_roofChains K d L)
  rw [h₁] at h₃
  rw [h₂] at h₄
  exact h₃.trans h₄.symm

end FurtherNotions.OpenClosedModuli

end
