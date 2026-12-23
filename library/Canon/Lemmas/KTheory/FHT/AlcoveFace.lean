/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveImages
import Canon.Lemmas.KTheory.FHT.AlcoveLayers

/-!
# From the vertices to the faces in the alcove of the torus

The centraliser of a face fixes the images of the cells on the closed face.  So the boundary from
a facet to a face on it carries the classes from this centraliser onto one another, and
restriction from the centraliser to the torus is injective at the face when it is so at its
vertices.

## Main results

* `LieStrata.IsFactorFrame.map_faceImage_cellBoundary`: the classes from a centraliser.
* `LieStrata.IsFactorFrame.injective_pullK_of_vertices`: injectivity from the vertices.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)

include h

omit [CompactSpace G] in
/-- The coordinates of the alcove in the torus fill it. -/
theorem alcove_subset_range_out :
    h.toIsCompactFrame.alcoveSystem.alcove ⊆ range fun y : WithTrivialAction
      h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove =>
        (y.out : (Σ j, I j) → ℝ) :=
  fun x hx => ⟨WithTrivialAction.mk ⟨x, hx⟩, rfl⟩

omit [CompactSpace G] in
/-- The centraliser of a face fixes the images of the cells on its closed face. -/
theorem smul_alcoveSlice_of_subset {c R : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hc : IsCell c) (hcR : c ⊆ R)
    {y : WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove}
    (hy : (y.out : (Σ j, I j) → ℝ) ∈ h.cellSet R ∪ h.cellSet (insert i R))
    (g : h.toIsCompactFrame.faceGroup (h.facePoint c)) :
    (g : G) • h.toIsCompactFrame.alcoveSlice y = h.toIsCompactFrame.alcoveSlice y :=
  h.toIsCompactFrame.smul_alcoveSlice_of_mem_faceGroup
    (hy.elim (fun hy => h.cellSet_subset_closedFace hc hcR hy)
      fun hy => h.cellSet_subset_closedFace hc (hcR.trans (Finset.subset_insert i R)) hy) g

include hb

/-- **The boundary from a facet to a face carries the classes from the centraliser of a face
through both onto those at the face.** -/
theorem map_faceImage_cellBoundary {c R : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hcR : c ⊆ R) (hi : i ∉ R) (hr : IsCell (insert i R)) (a : ℕ) :
    (h.faceImage hb c (insert i R) (a + 1)).map
        (τ'.cellBoundary (fun R => h.toIsCompactFrame.alcovePart (h.cellSet R)) a (insert i R) R) =
      h.faceImage hb c R a := by
  have hc : IsCell c := isCell_iff.2 fun j => (isCell_iff.1 hr j).imp fun o ho hoc =>
    ho (Finset.mem_insert_of_mem (hcR hoc))
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  exact h.map_imageFrom_cellBoundary hb (continuous_subgroupSubtype _)
    (f := fun y => (y.out : (Σ j, I j) → ℝ)) (fun _ _ => rfl) IsEmbedding.subtypeVal
    h.alcove_subset_range_out h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isEmbedding
    (h.toIsCompactFrame.faceGroup (h.facePoint c))
    (fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2) hi hr
    (fun _ hy g => h.smul_alcoveSlice_of_subset hc hcR hy g) a

/-- Injectivity passes from a facet to the face. -/
private theorem injective_pullK_of_facet {c R : Finset (Σ j, Option (I j))}
    {i : Σ j, Option (I j)} (hc : IsCell c) (hcR : c ⊆ R) (hi : i ∉ R) (hri : IsCell (insert i R))
    (a : ℕ)
    (hinj : haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
      Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
        fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2).pullK
          ((continuous_subgroupSubtype _).subtype_mk _)
          (h.mapsTo_fixedImage_cell (r := insert i R) hc
            (hcR.trans (Finset.subset_insert i R)))
          (h.isProperMap_fixedImage_cell (r := insert i R) _) (a + 1))) :
    haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
    Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
      fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2).pullK
        ((continuous_subgroupSubtype _).subtype_mk _)
        (h.mapsTo_fixedImage_cell (r := R) hc hcR)
        (h.isProperMap_fixedImage_cell (r := R) _) a) := by
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  exact h.injective_pullK_face hb (continuous_subgroupSubtype _)
    (f := fun y => (y.out : (Σ j, I j) → ℝ)) (fun _ _ => rfl) IsEmbedding.subtypeVal
    h.alcove_subset_range_out h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isEmbedding
    (h.toIsCompactFrame.faceGroup (h.facePoint c))
    (fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2) hi hri
    (fun _ hy g => h.smul_alcoveSlice_of_subset hc hcR hy g)
    (h.mapsTo_fixedImage_cell hc (hcR.trans (Finset.subset_insert i R)))
    (h.isProperMap_fixedImage_cell _) (h.mapsTo_fixedImage_cell hc hcR)
    (h.isProperMap_fixedImage_cell _) a hinj

/-- **Restriction from the centraliser of a face is injective at the cells on it when it is so
at the vertices on it.** -/
theorem injective_pullK_of_vertices {c : Finset (Σ j, Option (I j))} (hc : IsCell c) :
    ∀ {R : Finset (Σ j, Option (I j))}, IsCell R → ∀ (hcR : c ⊆ R) (a : ℕ),
      (∀ v, IsCell v → ∀ hcv : c ⊆ v, v.card = ∑ j, Fintype.card (I j) →
        ∀ b, b + R.card = a + ∑ j, Fintype.card (I j) →
        haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
        Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
          fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2).pullK
            ((continuous_subgroupSubtype _).subtype_mk _)
            (h.mapsTo_fixedImage_cell (r := v) hc hcv)
            (h.isProperMap_fixedImage_cell (r := v) _)
            b)) →
      haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
      Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
        fun t => h.toIsCompactFrame.torusGroup_le_faceGroup _ t.2).pullK
          ((continuous_subgroupSubtype _).subtype_mk _)
          (h.mapsTo_fixedImage_cell (r := R) hc hcR)
          (h.isProperMap_fixedImage_cell (r := R) _) a) := by
  intro R hR hcR a hv
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  obtain ⟨k, hk⟩ : ∃ k, R.card + k = ∑ j, Fintype.card (I j) :=
    ⟨_, Nat.add_sub_cancel' (isFaceSystem_product.card_le hR)⟩
  induction k generalizing R a with
  | zero =>
    exact hv R hR hcR (by omega) a (by omega)
  | succ k ih =>
    obtain ⟨i, hi, hri⟩ := isFaceSystem_product.exists_facet hR (by omega)
    have hcard := Finset.card_insert_of_notMem hi
    exact h.injective_pullK_of_facet hb hc hcR hi hri a
      (ih hri (hcR.trans (Finset.subset_insert i R)) (a + 1)
        (fun v hV hcv hN b hbN => hv v hV hcv hN b (by omega)) (by omega))

end LieStrata.IsFactorFrame
