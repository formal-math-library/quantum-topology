/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveComplex
import Canon.Lemmas.KTheory.FHT.AlcoveFace
import Canon.Lemmas.KTheory.FHT.AlcoveWeights

/-!
# The tower of the group over the alcove

For a twisting of a positive level over the group, the classes at a vertex of the alcove that
come from the centraliser of a face through it are the invariants of the walls of the face, and
restriction from the centralisers is injective at every cell.  So the skeleta of the alcove give
the complex of invariants as the complex of the strata of the group.

## Main definitions

* `LieStrata.IsFactorFrame.HasGroupComplex`: the complex of the group and its coordinates.

## Main results

* `LieStrata.IsFactorFrame.exists_isCellComplex_group`: the complex of the group.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000
-- as for the vertices, the actions on the parts are those of invariant parts
attribute [local instance high] SubMulAction.mulAction SMulMemClass.continuousSMul

noncomputable section

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)

include h

variable [CompactSpace G] {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
  (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
    (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
    fun y' => (ℓ y y' : ℝ))
  {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
    Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)

variable (Λ k) in
-- the parts over the alcove and of the group are compared by unfolding
set_option maxHeartbeats 800000 in
/-- **The complex of the group over the alcove in degrees from `c` on**: it is the complex of the
invariants, in a normal form `e` of the cells of the alcove which at the vertices has, up to the
signs `ε`, the weights along the field `Λ`. -/
def HasGroupComplex [CompactSpace (Conjugation G)]
    [LocallyCompactSpace (WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove)] (c : ℕ) : Prop :=
    ∃ t : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+
        τ'.PartK (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul Q) a,
      (∀ v (_ : IsCell v) (hN : v.card = ∑ j, Fintype.card (I j)) a m (ha : a = 2 * m),
        h.IsVertexWeights Fm Λ hN ha (t v a)) ∧
      ∃ (sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ)
        (ε : Finset (Σ j, Option (I j)) → ℤ)
        (e : ∀ R a, ((∀ j, I j → ℤ) →₀ ℤ) →+
          τ'.PartK (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul R) a)
        (proj : ∀ p j,
          τ.PartK (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul) p) (c + j) →+
            (Finset (Σ j, Option (I j)) → (∀ j, I j → ℤ) →₀ ℤ)),
        IsSign sg ∧
        ((h.alcoveTower h.toIsCompactFrame.classPoint_smul τ
          h.toIsCompactFrame.continuous_classPoint).shift c).IsCellComplex
            (∑ j, Fintype.card (I j)) (invariants C k) sg proj ∧
        (∀ R, ε R * ε R = 1) ∧
        (∀ R a, IsCell R → ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - R.card) →
          Even (a + (∑ j, Fintype.card (I j) - R.card)) → Bijective (e R a)) ∧
        (∀ R a, IsCell R → R.card = ∑ j, Fintype.card (I j) → ∑ j, Fintype.card (I j) ≤ a →
          Even a → ∀ m, e R a m = ε R • t R a m) ∧
        (∀ R i a, i ∉ R → IsCell (insert i R) →
          ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - R.card) →
          Even (a + (∑ j, Fintype.card (I j) - R.card)) → ∀ m,
          τ'.cellBoundary (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul) a
              (insert i R) R (e (insert i R) (a + 1) m) =
            sg R i • e R a m) ∧
        ∀ {j}, Even (∑ j, Fintype.card (I j) + j) → ∀ y,
          e ∅ (c + j) (proj (∑ j, Fintype.card (I j)) j y ∅) =
            τ'.cellProj (h.alcoveSkeleton (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul)
              (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul)
              (∑ j, Fintype.card (I j)) (c + j) ∅
              (h.strataRestrict h.toIsCompactFrame.classPoint_smul τ hb
                (continuous_subgroupSubtype _)
                h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isProperMap
                h.toIsCompactFrame.alcoveCoord_smul h.toIsCompactFrame.classPoint_alcoveSlice
                (∑ j, Fintype.card (I j)) (c + j) y)

include hb hΛ hΛ₀ hℓ hk

-- the parts at the vertex of the group and of the alcove are compared by unfolding
set_option maxHeartbeats 800000 in
-- the search for unused variables does not end on the proof term
set_option linter.unusedSectionVars false in
/-- In even degree, restriction from the centraliser of a face at a vertex on it, for a map with
the weights along the field at the vertex. -/
private theorem injective_and_range_vertex {c v : Finset (Σ j, Option (I j))} (hc : IsCell c)
    (hcv : c ⊆ v) (hN : v.card = ∑ j, Fintype.card (I j)) {a m : ℕ} (ha : a = 2 * m)
    {t : ((∀ j, I j → ℤ) →₀ ℤ) →+
      τ'.PartK (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v) a}
    (ht : Bijective t) (hw : h.IsVertexWeights Fm Λ hN ha t) :
    haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
    Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
        fun s => h.toIsCompactFrame.torusGroup_le_faceGroup _ s.2).pullK
          ((continuous_subgroupSubtype _).subtype_mk _)
          (h.mapsTo_fixedImage_cell (r := v) hc hcv)
          (h.isProperMap_fixedImage_cell (r := v) _) a) ∧
      h.faceImage hb c v a = (invariants C k c).toAddSubgroup.map t := by
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  have := h.subsingleton_alcoveCell hN
  refine hw.elim fun y hy => hy.elim fun q hq => ?_
  have hm := h.mapsTo_fixedImage_cell (r := v) hc hcv
  have hmem : ∀ u ∈ fixedImage h.toIsCompactFrame.alcoveSlice
      (h.toIsCompactFrame.faceGroup (h.facePoint c))
      (h.toIsCompactFrame.alcovePart (h.cellSet v) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup
          h.toIsCompactFrame.alcoveSystem.alcove)),
      u = Conjugation.mk (h.toIsCompactFrame.torusElement (y.out : (Σ j, I j) → ℝ)) := by
    rintro u ⟨⟨w, hw', rfl⟩, -⟩
    exact h.alcoveSlice_eq_of_mem_vertex hN hq.1 w hw'
  have : Subsingleton (fixedImage h.toIsCompactFrame.alcoveSlice
      (h.toIsCompactFrame.faceGroup (h.facePoint c))
      (h.toIsCompactFrame.alcovePart (h.cellSet v) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup
          h.toIsCompactFrame.alcoveSystem.alcove))) :=
    ⟨fun u u' => Subtype.ext ((hmem u u.2).trans (hmem u' u'.2).symm)⟩
  have hxc : wallSet C (h.facePoint c) = c := (h.facePoint_mem hc).2
  have key := h.injective_pullK_and_range_eq (hbT := hb) (hincT := continuous_subgroupSubtype _)
    (hinjT := Subtype.val_injective) (hrangeT := Subtype.range_coe)
    (hΛ := hΛ) (hΛ₀ := hΛ₀) (hℓ := hℓ) (hk := hk)
    (S' := h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v)
    (z := (y.out : (Σ j, I j) → ℝ))
    (hS' := h.alcoveSlice_eq_of_mem_vertex hN hq.1) (q₀ := q) (hj := ha)
    (hb₁ := IsBundleMapAlong.subgroup_subtype τ
      (h.toIsCompactFrame.faceGroup (h.facePoint c)))
    (hinc := continuous_subgroupSubtype _) (hinj := Subtype.val_injective)
    (x := h.facePoint c) (hincx := Subtype.range_coe_subtype)
    (hx := (h.facePoint_mem hc).1)
    (hxz := by rw [hxc, hq.1.2]; exact hcv)
    (hS := fun u hu => hmem u hu)
    (hb := hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
      fun s => h.toIsCompactFrame.torusGroup_le_faceGroup _ s.2)
    (hψ := (continuous_subgroupSubtype _).subtype_mk _) (hincψ := MonoidHom.ext fun _ => rfl)
    (hFψ := rfl) (hmaps := hm) (hp := h.isProperMap_fixedImage_cell _)
    (ht := ht) (htw := hq.2)
  rw [hxc] at key
  exact ⟨key.1, (hb.imageFrom_eq (continuous_subgroupSubtype _) _
    (fun s => h.toIsCompactFrame.torusGroup_le_faceGroup _ s.2) hm
    (h.isProperMap_fixedImage_cell _) a).trans key.2⟩

-- the parts at the vertex of the group and of the alcove are compared by unfolding
set_option maxHeartbeats 800000 in
-- the search for unused variables does not end on the proof term
set_option linter.unusedSectionVars false in
/-- Restriction from the centraliser of the face of a cell is injective at the cell. -/
private theorem injective_pullK_cell {c : Finset (Σ j, Option (I j))} (hc : IsCell c) (a : ℕ) :
    haveI := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
    Injective ((hb.codRestrict (h.toIsCompactFrame.faceGroup (h.facePoint c))
      fun s => h.toIsCompactFrame.torusGroup_le_faceGroup _ s.2).pullK
        ((continuous_subgroupSubtype _).subtype_mk _)
        (h.mapsTo_fixedImage_cell (r := c) hc subset_rfl)
        (h.isProperMap_fixedImage_cell (r := c) _) a) := by
  have := h.toIsCompactFrame.compactSpace_faceGroup (h.facePoint c)
  refine h.injective_pullK_of_vertices hb hc hc subset_rfl a fun v hv hcv hN b _ => ?_
  rcases Nat.even_or_odd b with hbe | hbo
  · exact (h.exists_bijective_vertexWeights hb hΛ hΛ₀ hℓ hk hv hN
      (Nat.two_mul_div_two_of_even hbe).symm).elim fun t ht =>
        (h.injective_and_range_vertex hb hΛ hΛ₀ hℓ hk hc hcv hN _ ht.1 ht.2).1
  · obtain ⟨z, hz⟩ := h.exists_cellSet_eq_openFace hv
    obtain ⟨p, hp⟩ := τ'.surjective_proj (WithTrivialAction.mk ⟨z, hz.1.1⟩)
    have hm := h.mapsTo_fixedImage_cell (r := v) hc hcv
    have hsub : Subsingleton (fixedImage h.toIsCompactFrame.alcoveSlice
        (h.toIsCompactFrame.faceGroup (h.facePoint c))
        (h.toIsCompactFrame.alcovePart (h.cellSet v) :
          Set (WithTrivialAction h.toIsCompactFrame.torusGroup
            h.toIsCompactFrame.alcoveSystem.alcove))) := by
      refine ⟨?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, -⟩ ⟨_, ⟨w', hw', rfl⟩, -⟩
      exact Subtype.ext ((h.alcoveSlice_eq_of_mem_vertex hN hz.1 w hw).trans
        (h.alcoveSlice_eq_of_mem_vertex hN hz.1 w' hw').symm)
    let q₁ : (τ.onSubgroup (h.toIsCompactFrame.faceGroup (h.facePoint c))).frames
        (fixedImage h.toIsCompactFrame.alcoveSlice
          (h.toIsCompactFrame.faceGroup (h.facePoint c))
          (h.toIsCompactFrame.alcovePart (h.cellSet v) :
            Set (WithTrivialAction h.toIsCompactFrame.torusGroup
              h.toIsCompactFrame.alcoveSystem.alcove))) :=
      ⟨Fm p, show τ.proj (Fm p) ∈ fixedImage h.toIsCompactFrame.alcoveSlice
          (h.toIsCompactFrame.faceGroup (h.facePoint c)) _ from
        (hb.proj_map p).symm ▸ hp.symm ▸ hm hz.1⟩
    exact fun u u' _ => (((τ.onSubgroup _).restrict _).point_k0_eq_zero_of_odd q₁ hbo u).trans
      (((τ.onSubgroup _).restrict _).point_k0_eq_zero_of_odd q₁ hbo u').symm

/-- The classes at a vertex from the centraliser of a face through it are the invariants of the
walls of the face. -/
private theorem faceImage_vertex {c v : Finset (Σ j, Option (I j))} (hcv : c ⊆ v) (hv : IsCell v)
    (hN : v.card = ∑ j, Fintype.card (I j)) {a m : ℕ} (ha : a = 2 * m)
    {t : ((∀ j, I j → ℤ) →₀ ℤ) →+
      τ'.PartK (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v) a}
    (ht : Bijective t) (hw : h.IsVertexWeights Fm Λ hN ha t) :
    h.faceImage hb c v a = (invariants C k c).toAddSubgroup.map t :=
  (h.injective_and_range_vertex hb hΛ hΛ₀ hℓ hk
    (isCell_iff.2 fun j => (isCell_iff.1 hv j).imp fun _ ho hoc => ho (hcv hoc))
    hcv hN ha ht hw).2

-- the parts over the alcove and of the group are compared by unfolding
set_option maxHeartbeats 800000 in
-- the search for unused variables does not end on the proof term
set_option linter.unusedSectionVars false in
/-- **The complex of the group over the alcove.**  In high degrees it is the complex of the
invariants, in a normal form of the cells of the alcove. -/
theorem exists_isCellComplex_group [CompactSpace (Conjugation G)]
    [LocallyCompactSpace (WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove)]
    (hC : ∀ j, (C j).IsSimple) (hk₀ : ∀ j, 0 < k j) {c : ℕ}
    (hc : ∑ j, Fintype.card (I j) ≤ c) (hce : Even c) :
    h.HasGroupComplex hb Λ k c := by
  refine (h.exists_vertexWeights hb hΛ hΛ₀ hℓ hk).elim fun t ht => ⟨t, ht.2.1, ?_⟩
  exact h.exists_isCellComplex h.toIsCompactFrame.classPoint_smul τ
    h.toIsCompactFrame.continuous_classPoint hb (continuous_subgroupSubtype _)
    h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isProperMap
    h.toIsCompactFrame.alcoveCoord_smul h.toIsCompactFrame.continuous_alcoveCoord
    h.toIsCompactFrame.classPoint_alcoveSlice (t := t) (im := h.faceImage hb) hC hk₀
    (fun hi hr => h.bijective_cellBoundary_alcove hi hr _)
    (fun hv hN _ ha => ht.1 hv hN ha) (fun _ _ hN => h.isProperMap_inclusion_vertex hN) ht.2.2
    (fun hv hN ha z => h.eq_zero_of_odd_vertex hv hN ha z)
    (fun hPR hi hr _ _ => h.map_faceImage_cellBoundary hb hPR hi hr _)
    (fun hPv hv hN _ ha => h.faceImage_vertex hb hΛ hΛ₀ hℓ hk hPv hv hN
      (Nat.two_mul_div_two_of_even ha).symm (ht.1 hv hN ha) (ht.2.1 _ hv hN _ _ _))
    (fun j hp => h.injective_layerPull hb j hp fun _ hc' _ =>
      h.injective_pullK_cell hb hΛ hΛ₀ hℓ hk hc' j)
    (fun hp y => h.mem_range_layerPull_iff hb hp y) hc hce

end LieStrata.IsFactorFrame
