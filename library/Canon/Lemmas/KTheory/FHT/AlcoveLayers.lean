/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveFiltration
import Canon.Lemmas.KTheory.FHT.TorusPart
import Canon.Lemmas.KTheory.Sections.SliceAlong
import Canon.Lemmas.KTheory.Sections.StrataRestrict

/-!
# The layers of the group, seen from the alcove of the torus

The alcove maps into the group acting on itself by conjugation, equivariantly for the torus, and
the skeleta and cells of the alcove are the preimages of those of the group.  A twisting over the
alcove that maps to the one over the group therefore receives the groups of the strata.  This is
injective when it is so for the centraliser of each face, and its range consists of the classes
whose components at the cells come from the centralisers of their faces.  That it commutes with
the differentials is `IsBundleMapAlong.preimagePullK_differential`, as it stands.

## Main definitions

* `LieStrata.IsCompactFrame.alcoveSlice`: the alcove in the group.
* `LieStrata.IsCompactFrame.alcovePart`: the part of the alcove over a set of points.
* `LieStrata.IsCompactFrame.layerPull`: the pull-back of the groups of a part.
* `LieStrata.IsFactorFrame.faceImage`: the classes at a cell from the centraliser of a face.

## Main results

* `LieStrata.IsFactorFrame.injective_layerPull`: injectivity on strata.
* `LieStrata.IsFactorFrame.mem_range_layerPull_iff`: the range on strata.
-/

open Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace LieStrata

namespace IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

/-- **The alcove in the group**, with the trivial action of the torus. -/
def alcoveSlice (y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove) : Conjugation G :=
  Conjugation.mk (hF.torusElement y.out)

/-- The part of the alcove over a set of points. -/
def alcovePart (s : Set (ι → ℝ)) :
    SubMulAction hF.torusGroup (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove) :=
  invariantPart (fun y => (y.out : ι → ℝ)) (fun _ _ => rfl) s

/-- The point of the class of a point of the alcove. -/
theorem classPoint_alcoveSlice (y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove) :
    hF.classPoint (hF.alcoveSlice y) = (y.out : ι → ℝ) := by
  rw [← one_smul G (hF.alcoveSlice y)]
  exact hF.classPoint_smul_torusElement 1 y.out.2

/-- A part of the alcove is the preimage of the part of the group. -/
theorem alcovePart_eq_preimage (s : Set (ι → ℝ)) :
    (hF.alcovePart s : Set (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove)) =
      hF.alcoveSlice ⁻¹' (hF.classPart s : Set (Conjugation G)) :=
  Set.ext fun y => show (y.out : ι → ℝ) ∈ s ↔ hF.classPoint (hF.alcoveSlice y) ∈ s by
    rw [hF.classPoint_alcoveSlice]

/-- The coordinates of the alcove are continuous. -/
theorem continuous_alcoveCoord : Continuous
    fun y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove => (y.out : ι → ℝ) :=
  (continuous_subtype_val : Continuous fun y : hF.alcoveSystem.alcove => (y : ι → ℝ))

/-- The coordinates of the alcove are invariant. -/
theorem alcoveCoord_smul (k : hF.torusGroup)
    (y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove) :
    ((k • y).out : ι → ℝ) = y.out :=
  rfl

/-- The skeleta of the alcove are closed. -/
theorem isClosed_alcovePart_skeleton (p : ℕ) :
    IsClosed (hF.alcovePart (hF.skeleton p) :
      Set (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove)) :=
  (hF.isClosed_skeleton p).preimage hF.continuous_alcoveCoord

/-- The skeleta of the alcove increase. -/
theorem alcovePart_skeleton_subset (p : ℕ) :
    (hF.alcovePart (hF.skeleton p) :
      Set (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove)) ⊆
      hF.alcovePart (hF.skeleton (p + 1)) :=
  fun _ hy => ⟨hy.1, hy.2.trans p.le_succ⟩

/-- The alcove in the group is continuous. -/
theorem continuous_alcoveSlice : Continuous hF.alcoveSlice :=
  (hF.continuous_torusElement.comp continuous_subtype_val :
    Continuous fun y : hF.alcoveSystem.alcove => (Conjugation.mk (hF.torusElement y) :
      Conjugation G))

/-- The alcove in the group is closed. -/
theorem isClosedEmbedding_alcoveSlice : IsClosedEmbedding hF.alcoveSlice :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun g => (WithTrivialAction.mk ⟨hF.classPoint g, hF.classPoint_mem g⟩ :
      WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove))
    (fun y => Subtype.ext (hF.classPoint_alcoveSlice y))
    (hF.continuous_classPoint.subtype_mk fun g => hF.classPoint_mem g)
    hF.continuous_alcoveSlice

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus lies in the centraliser of every face. -/
theorem torusGroup_le_faceGroup (x₀ : ι → ℝ) : hF.torusGroup ≤ hF.faceGroup x₀ := by
  rintro _ ⟨y, rfl⟩
  show toMatrix G (hF.torusElement y) ∈ centralizerComponent φ θ (torusPoint b φ x₀)
  rw [hF.toMatrix_torusElement]
  exact hF.torusPoint_mem_centralizerComponent x₀ y

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The centraliser of a face is compact. -/
theorem compactSpace_faceGroup [CompactSpace G] (x₀ : ι → ℝ) :
    CompactSpace (hF.faceGroup x₀) :=
  isCompact_iff_compactSpace.1 ((hF.isCompact_centralizerComponent _).isClosed.preimage
    (continuous_subtype_val.comp continuous_subtype_val : Continuous (toMatrix G))).isCompact

/-- The centraliser of a face fixes the closed face. -/
theorem smul_alcoveSlice_of_mem_faceGroup {x₀ : ι → ℝ}
    {y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove}
    (hy : (y.out : ι → ℝ) ∈ hF.closedFace x₀) (g : hF.faceGroup x₀) :
    (g : G) • hF.alcoveSlice y = hF.alcoveSlice y := by
  refine toMatrix_injective ?_
  show toMatrix G ((g : G) • hF.alcoveSlice y).out = toMatrix G (hF.alcoveSlice y).out
  rw [toMatrix_smul, ← hF.adjugate_toMatrix,
    show toMatrix G (hF.alcoveSlice y).out = torusPoint b φ y.out from hF.toMatrix_torusElement _]
  exact hF.conj_eq_self_of_commute (toMatrix_mem_matrixSubmonoid _)
    (commute_of_mem_centralizerComponent (φ := φ) (τ := θ)
      (hF.centralizerComponent_mono (fun α hα ⟨k, hk⟩ => ⟨k, hy.2 α hα k hk⟩) g.2))

variable [CompactSpace G] {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction hF.torusGroup P'] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle hF.torusGroup
    (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove) K P'} {Fm : P' → P}
  (hb : IsBundleMapAlong hF.torusGroup.subtype τ' τ hF.alcoveSlice Fm)

/-- **Pull-back of the groups of a part of the group to the alcove.** -/
def layerPull {S : SubMulAction G (Conjugation G)}
    {S' : SubMulAction hF.torusGroup (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove)}
    (h : (S' : Set (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove)) =
      hF.alcoveSlice ⁻¹' (S : Set (Conjugation G))) (j : ℕ) :
    τ.PartK S j →+ τ'.PartK S' j :=
  hb.preimagePullK (continuous_subgroupSubtype _) hF.isClosedEmbedding_alcoveSlice.isProperMap h j

end IsCompactFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsFactorFrame

variable (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]

include h

open Classical in
/-- A point of the open face of a cell. -/
def facePoint (c : Finset (Σ j, Option (I j))) : (Σ j, I j) → ℝ :=
  if hc : IsCell c then (h.exists_cellSet_eq_openFace hc).choose else 0

omit [CompactSpace G] in
/-- The open face of the point of a cell is the cell. -/
theorem openFace_facePoint {c : Finset (Σ j, Option (I j))} (hc : IsCell c) :
    h.toIsCompactFrame.openFace (h.facePoint c) = h.cellSet c := by
  rw [facePoint, dif_pos hc]
  exact (h.exists_cellSet_eq_openFace hc).choose_spec.2

omit [CompactSpace G] in
/-- The cells on more walls lie in the closed face of a cell. -/
theorem cellSet_subset_closedFace {c r : Finset (Σ j, Option (I j))} (hc : IsCell c) (hcr : c ⊆ r) :
    h.cellSet r ⊆ h.toIsCompactFrame.closedFace (h.facePoint c) := by
  have hx : h.facePoint c ∈ h.cellSet c := by
    rw [facePoint, dif_pos hc]
    exact (h.exists_cellSet_eq_openFace hc).choose_spec.1
  intro y hy
  rw [h.closedFace_eq hx.1]
  exact ⟨hy.1, hx.2.le.trans (hcr.trans hy.2.ge)⟩

variable {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)

include hb

/-- **The classes at the cell `r` that come from the centraliser of the face of `c`.** -/
def faceImage (c r : Finset (Σ j, Option (I j))) (j : ℕ) :
    AddSubgroup (τ'.PartK (h.toIsCompactFrame.alcovePart (h.cellSet r)) j) :=
  haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  hb.imageFrom (continuous_subgroupSubtype _) (h.toIsCompactFrame.faceGroup (h.facePoint c)) _ j

omit [CompactSpace G] hb in
/-- A cell on more walls maps to points fixed by the centraliser of a face it lies on. -/
theorem mapsTo_fixedImage_cell {c r : Finset (Σ j, Option (I j))} (hc : IsCell c) (hcr : c ⊆ r) :
    Set.MapsTo h.toIsCompactFrame.alcoveSlice
      (h.toIsCompactFrame.alcovePart (h.cellSet r))
      (fixedImage h.toIsCompactFrame.alcoveSlice (h.toIsCompactFrame.faceGroup (h.facePoint c))
        (h.toIsCompactFrame.alcovePart (h.cellSet r) :
          Set (WithTrivialAction h.toIsCompactFrame.torusGroup
            h.toIsCompactFrame.alcoveSystem.alcove))) :=
  mapsTo_fixedImage fun _ hy g => h.toIsCompactFrame.smul_alcoveSlice_of_mem_faceGroup
    (h.cellSet_subset_closedFace hc hcr hy) g

omit [CompactSpace G] hb in
/-- The map from a cell to the fixed points of its image is proper. -/
theorem isProperMap_fixedImage_cell {c r : Finset (Σ j, Option (I j))}
    (hm : Set.MapsTo h.toIsCompactFrame.alcoveSlice
      (h.toIsCompactFrame.alcovePart (h.cellSet r))
      (fixedImage h.toIsCompactFrame.alcoveSlice (h.toIsCompactFrame.faceGroup (h.facePoint c))
        (h.toIsCompactFrame.alcovePart (h.cellSet r) :
          Set (WithTrivialAction h.toIsCompactFrame.torusGroup
            h.toIsCompactFrame.alcoveSystem.alcove)))) :
    IsProperMap (Set.MapsTo.restrict h.toIsCompactFrame.alcoveSlice _ _ hm) := by
  refine (IsHomeomorph.homeomorph _ (isHomeomorph_iff_isEmbedding_surjective.2
    ⟨h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isEmbedding.restrict hm, ?_⟩)).isProperMap
  rintro ⟨_, ⟨y, hy, rfl⟩, -⟩
  exact ⟨⟨y, hy⟩, rfl⟩

omit [CompactSpace G] hb in
/-- An open face is locally closed. -/
theorem isLocallyClosed_cellSet (c : Finset (Σ j, Option (I j))) :
    IsLocallyClosed (h.cellSet c) := by
  have hc : ∀ w, Continuous (wallForm C w) := fun w =>
    LinearMap.continuous_of_finiteDimensional _
  have he : h.cellSet c =
      (⋂ (w) (_ : w ∉ c), {y | wallForm C w y ≠ wallLevel w}) ∩
        (h.toIsCompactFrame.alcoveSystem.alcove ∩
          ⋂ (w) (_ : w ∈ c), {y | wallForm C w y = wallLevel w}) := by
    ext y
    simp only [cellSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.ext_iff,
      mem_wallSet, ne_eq]
    exact ⟨fun hy => ⟨fun w hw he => hw ((hy.2 w).1 he), hy.1, fun w hw => (hy.2 w).2 hw⟩,
      fun hy => ⟨hy.2.1, fun w => ⟨fun he => of_not_not fun hn => hy.1 w hn he, hy.2.2 w⟩⟩⟩
  rw [he]
  exact (isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (hc w) continuous_const).isLocallyClosed.inter
    ((h.toIsCompactFrame.alcoveSystem.isCompact_alcove.isClosed.inter (isClosed_iInter fun w =>
      isClosed_iInter fun _ => isClosed_eq (hc w) continuous_const)).isLocallyClosed)

omit [CompactSpace G] hb in
/-- The data of the slice at a cell. -/
private theorem isSlice_cell {c : Finset (Σ j, Option (I j))} (hc : IsCell c) :
    IsClosedEmbedding (Set.MapsTo.restrict id
      (fixedImage h.toIsCompactFrame.alcoveSlice (h.toIsCompactFrame.faceGroup (h.facePoint c))
        (h.toIsCompactFrame.alcovePart (h.cellSet c) :
          Set (WithTrivialAction h.toIsCompactFrame.torusGroup
            h.toIsCompactFrame.alcoveSystem.alcove)) : Set (Conjugation G))
      (h.toIsCompactFrame.classPart (h.cellSet c))
      (fixedImage_subset (h.toIsCompactFrame.alcovePart_eq_preimage (h.cellSet c)).le _)) ∧
    (∀ x ∈ h.toIsCompactFrame.classPart (h.cellSet c), ∃ g : G,
      ∃ y ∈ h.toIsCompactFrame.alcovePart (h.cellSet c),
        g • h.toIsCompactFrame.alcoveSlice y = x) ∧
    ∀ (g : G), ∀ y ∈ h.toIsCompactFrame.alcovePart (h.cellSet c),
      ∀ y' ∈ h.toIsCompactFrame.alcovePart (h.cellSet c),
        g • h.toIsCompactFrame.alcoveSlice y = h.toIsCompactFrame.alcoveSlice y' →
          g ∈ h.toIsCompactFrame.faceGroup (h.facePoint c) := by
  refine ⟨IsClosedEmbedding.inclusion (fixedImage_subset
    (h.toIsCompactFrame.alcovePart_eq_preimage (h.cellSet c)).le _) ?_, fun x hx => ?_, fun g y hy y' hy' hg => ?_⟩
  · refine Topology.IsInducing.subtypeVal.isClosed_iff.2 ⟨Set.range h.toIsCompactFrame.alcoveSlice,
      h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isClosed_range, ?_⟩
    ext x
    refine ⟨?_, fun hx => ⟨_, hx.1.choose_spec.2⟩⟩
    rintro ⟨y, hy⟩
    have hyc : y ∈ h.toIsCompactFrame.alcovePart (h.cellSet c) :=
      (h.toIsCompactFrame.alcovePart_eq_preimage _).ge (show h.toIsCompactFrame.alcoveSlice y ∈ h.toIsCompactFrame.classPart _ from hy ▸ x.2)
    show x.1 ∈ fixedImage _ _ _
    rw [← hy]
    exact h.mapsTo_fixedImage_cell hc subset_rfl hyc
  · obtain ⟨g, hg⟩ := h.toIsCompactFrame.exists_smul_torusElement x
    exact ⟨g, WithTrivialAction.mk ⟨h.toIsCompactFrame.classPoint x, h.toIsCompactFrame.classPoint_mem x⟩, hx, hg⟩
  · have hyo : (y.out : (Σ j, I j) → ℝ) ∈ h.toIsCompactFrame.openFace (h.facePoint c) :=
      (h.openFace_facePoint hc).ge hy
    have hyo' : (y'.out : (Σ j, I j) → ℝ) ∈ h.toIsCompactFrame.openFace (h.facePoint c) :=
      (h.openFace_facePoint hc).ge hy'
    exact h.toIsCompactFrame.mem_faceGroup_of_smul_faceSlice (y := WithTrivialAction.mk ⟨_, hyo⟩)
      (y' := WithTrivialAction.mk ⟨_, hyo'⟩) (Subtype.ext hg)

omit [DecidableEq J] [∀ j, DecidableEq (I j)] [IsKilling ℂ L] [FiniteDimensional ℂ L] hb in
/-- The centraliser of a face has its representations as summands of restricted ones. -/
theorem hasRestrictedSummands_faceGroup (x₀ : (Σ j, I j) → ℝ) :
    HasRestrictedSummands (h.toIsCompactFrame.faceGroup x₀).subtype :=
  haveI := h.toIsCompactFrame.compactSpace_faceGroup x₀
  RestrictedRep.hasRestrictedSummands
    ((Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
    (continuous_subtype_val.comp continuous_subtype_val) toMatrix_injective
    continuous_subtype_val Subtype.val_injective

/-- **At a cell the pull-back has the range of the centraliser of its face.** -/
theorem range_layerPull_cell {c : Finset (Σ j, Option (I j))} (hc : IsCell c) (j : ℕ) :
    (h.toIsCompactFrame.layerPull hb
      (h.toIsCompactFrame.alcovePart_eq_preimage (h.cellSet c)) j).range =
      h.faceImage hb c c j := by
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  obtain ⟨hi, hsurj, hfib⟩ := h.isSlice_cell hc
  have : CompactSpace (Conjugation G) := ‹CompactSpace G›
  have : LocallyCompactSpace (h.toIsCompactFrame.classPart (h.cellSet c)) :=
    ((h.isLocallyClosed_cellSet c).preimage
      h.toIsCompactFrame.continuous_classPoint).locallyCompactSpace
  exact hb.range_pullK_eq_imageFrom (continuous_subgroupSubtype _) _
    (fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2) _ _
    (h.mapsTo_fixedImage_cell hc subset_rfl) (h.isProperMap_fixedImage_cell _) hi hsurj hfib
    (h.hasRestrictedSummands_faceGroup _) j

/-- **The pull-back is injective on a stratum when it is so from the centraliser of each face.** -/
theorem injective_layerPull [CompactSpace (Conjugation G)] {p : ℕ} (j : ℕ)
    (hp : p ≤ ∑ j, Fintype.card (I j))
    (hinj : ∀ c (hc : IsCell c), c.card + p = ∑ j, Fintype.card (I j) →
      haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
      Function.Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
        fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2).pullK
          ((continuous_subgroupSubtype _).subtype_mk _)
          (h.mapsTo_fixedImage_cell (r := c) hc subset_rfl)
          (h.isProperMap_fixedImage_cell (r := c) _) j)) :
    Function.Injective (h.toIsCompactFrame.layerPull hb (IsBundleMapAlong.stratum_preimage
        (F := h.toIsCompactFrame.skeletonPart)
        (F' := fun p => h.toIsCompactFrame.alcovePart (h.toIsCompactFrame.skeleton p))
        (fun _ => h.toIsCompactFrame.alcovePart_eq_preimage _) p) j) := by
  refine hb.injective_preimagePullK_stratum (continuous_subgroupSubtype _) _
    (fun _ => h.toIsCompactFrame.alcovePart_eq_preimage _)
    h.toIsCompactFrame.isClosed_skeletonPart (V := IsCell)
    (N := ∑ j, Fintype.card (I j))
    (C := fun c => h.toIsCompactFrame.classPart (h.cellSet c))
    (C' := fun c => h.toIsCompactFrame.alcovePart (h.cellSet c))
    (fun c => h.toIsCompactFrame.alcovePart_eq_preimage _)
    (fun _ hcard => h.cell_subset_stratum h.toIsCompactFrame.classPoint_smul hcard)
    (h.isOpen_cell_stratum h.toIsCompactFrame.classPoint_smul
      h.toIsCompactFrame.continuous_classPoint)
    (fun _ x hx => h.exists_cell_mem h.toIsCompactFrame.classPoint_smul hx)
    (fun _ _ _ hne => h.disjoint_cell h.toIsCompactFrame.classPoint_smul hne)
    (fun _ hcard => h.cell_subset_stratum h.toIsCompactFrame.alcoveCoord_smul hcard)
    (h.isOpen_cell_stratum h.toIsCompactFrame.alcoveCoord_smul
      h.toIsCompactFrame.continuous_alcoveCoord)
    (fun _ x hx => h.exists_cell_mem h.toIsCompactFrame.alcoveCoord_smul hx)
    (fun _ _ _ hne => h.disjoint_cell h.toIsCompactFrame.alcoveCoord_smul hne) j hp
    fun c hc hcard => ?_
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  obtain ⟨hi, hsurj, hfib⟩ := h.isSlice_cell hc
  have : LocallyCompactSpace (h.toIsCompactFrame.classPart (h.cellSet c)) :=
    ((h.isLocallyClosed_cellSet c).preimage
      h.toIsCompactFrame.continuous_classPoint).locallyCompactSpace
  exact hb.injective_pullK_of_fixed (continuous_subgroupSubtype _) _
    (fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2) _ _
    (h.mapsTo_fixedImage_cell hc subset_rfl) (h.isProperMap_fixedImage_cell _) hi hsurj hfib
    (h.hasRestrictedSummands_faceGroup _) j (hinj c hc hcard)

/-- **The range of the pull-back on a stratum**: the components at the cells come from the
centralisers of their faces. -/
theorem mem_range_layerPull_iff [CompactSpace (Conjugation G)]
    [LocallyCompactSpace (WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove)] {p j : ℕ} (hp : p ≤ ∑ j, Fintype.card (I j))
    (y : τ'.PartK (stratum (fun p =>
      h.toIsCompactFrame.alcovePart (h.toIsCompactFrame.skeleton p)) p) j) :
    y ∈ (h.toIsCompactFrame.layerPull hb (IsBundleMapAlong.stratum_preimage
        (F := h.toIsCompactFrame.skeletonPart)
        (F' := fun p => h.toIsCompactFrame.alcovePart (h.toIsCompactFrame.skeleton p))
        (fun _ => h.toIsCompactFrame.alcovePart_eq_preimage _) p) j).range ↔
      ∀ c, IsCell c → c.card + p = ∑ j, Fintype.card (I j) →
        τ'.cellProj (fun p => h.toIsCompactFrame.alcovePart (h.toIsCompactFrame.skeleton p))
          (fun c => h.toIsCompactFrame.alcovePart (h.cellSet c)) p j c y ∈
            h.faceImage hb c c j := by
  refine (hb.mem_range_preimagePullK_stratum (continuous_subgroupSubtype _)
    h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isProperMap
    (fun _ => h.toIsCompactFrame.alcovePart_eq_preimage _)
    h.toIsCompactFrame.isClosed_skeletonPart
    h.toIsCompactFrame.isClosed_alcovePart_skeleton
    (V := IsCell) (N := ∑ j, Fintype.card (I j))
    (C := fun c => h.toIsCompactFrame.classPart (h.cellSet c))
    (C' := fun c => h.toIsCompactFrame.alcovePart (h.cellSet c))
    (fun c => h.toIsCompactFrame.alcovePart_eq_preimage _)
    (fun _ hcard => h.cell_subset_stratum h.toIsCompactFrame.classPoint_smul hcard)
    (h.isOpen_cell_stratum h.toIsCompactFrame.classPoint_smul
      h.toIsCompactFrame.continuous_classPoint)
    (fun _ x hx => h.exists_cell_mem h.toIsCompactFrame.classPoint_smul hx)
    (fun _ _ _ hne => h.disjoint_cell h.toIsCompactFrame.classPoint_smul hne)
    (fun _ hcard => h.cell_subset_stratum h.toIsCompactFrame.alcoveCoord_smul hcard)
    (h.isOpen_cell_stratum h.toIsCompactFrame.alcoveCoord_smul
      h.toIsCompactFrame.continuous_alcoveCoord)
    (fun _ x hx => h.exists_cell_mem h.toIsCompactFrame.alcoveCoord_smul hx)
    (fun _ _ _ hne => h.disjoint_cell h.toIsCompactFrame.alcoveCoord_smul hne) hp y).trans
    (forall_congr' fun c => forall_congr' fun hc => forall_congr' fun _ => ?_)
  rw [← h.range_layerPull_cell hb hc j]
  rfl

end IsFactorFrame

end LieStrata
