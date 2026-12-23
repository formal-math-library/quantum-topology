/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveComplex
import Canon.Lemmas.KTheory.FHT.AlcoveFace
import Canon.Lemmas.KTheory.FHT.AlcoveFacet
import Canon.Lemmas.KTheory.FHT.AlcoveTransport
import Canon.Lemmas.KTheory.TwistingFibre

/-!
# The cells of the alcove for the torus

For a twisting of a level and its pull-back to the alcove for the torus, the facets give
bijections of the cells, the vertices have no groups in odd degree and are identified in even
degree with the functions on the weights by classes of the whole alcove.

## Main definitions

* `LieStrata.IsFactorFrame.alcoveCoord`: the coordinates of the alcove.
* `LieStrata.IsFactorFrame.IsVertexWeights`: the maps given by weights at a vertex.

## Main results

* `LieStrata.IsFactorFrame.bijective_cellBoundary_alcove`: the facets.
* `LieStrata.IsFactorFrame.eq_zero_of_odd_vertex`: the odd degrees at the vertices.
* `LieStrata.IsFactorFrame.exists_vertexWeights`: the identifications at the vertices.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000
-- the linter's search through these proof terms takes minutes
set_option linter.unusedSectionVars false
-- a search for the actions on the parts otherwise passes through the instances of matrices
attribute [local instance high] SubMulAction.mulAction SMulMemClass.continuousSMul

noncomputable section

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']

include h

omit [CompactSpace G] in
/-- The coordinates of the alcove. -/
abbrev alcoveCoord (y : WithTrivialAction h.toIsCompactFrame.torusGroup
    h.toIsCompactFrame.alcoveSystem.alcove) : (Σ j, I j) → ℝ :=
  y.out

omit [CompactSpace G] in
/-- The coordinates of the alcove are an embedding. -/
theorem isEmbedding_alcoveCoord : IsEmbedding h.alcoveCoord :=
  (IsEmbedding.subtypeVal : IsEmbedding fun y : h.toIsCompactFrame.alcoveSystem.alcove =>
    (y : (Σ j, I j) → ℝ))

omit [CompactSpace G] in
/-- The alcove is compact. -/
theorem compactSpace_alcove : CompactSpace (WithTrivialAction h.toIsCompactFrame.torusGroup
    h.toIsCompactFrame.alcoveSystem.alcove) :=
  (isCompact_iff_compactSpace.1 h.toIsCompactFrame.alcoveSystem.isCompact_alcove :
    CompactSpace h.toIsCompactFrame.alcoveSystem.alcove)

omit [CompactSpace G] in
/-- The cell of a vertex is one point. -/
theorem subsingleton_alcoveCell {v : Finset (Σ j, Option (I j))}
    (hN : v.card = ∑ j, Fintype.card (I j)) :
    Subsingleton (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) :=
  ⟨fun a b => Subtype.ext (h.isEmbedding_alcoveCoord.injective
    (h.subsingleton_cellSet hN a.2 b.2))⟩

omit [CompactSpace G] in
/-- The point of a cell lies in it. -/
theorem facePoint_mem {c : Finset (Σ j, Option (I j))} (hc : IsCell c) :
    h.facePoint c ∈ h.cellSet c := by
  rw [facePoint, dif_pos hc]
  exact (h.exists_cellSet_eq_openFace hc).choose_spec.1

omit [CompactSpace G] in
/-- The inclusion of the cell of a vertex in the alcove is proper. -/
theorem isProperMap_inclusion_vertex {v : Finset (Σ j, Option (I j))}
    (hN : v.card = ∑ j, Fintype.card (I j)) :
    IsProperMap (Set.inclusion (h.alcoveCell_subset (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v)) := by
  have := h.subsingleton_alcoveCell hN
  exact (continuous_inclusion _).isClosedEmbedding (fun a b _ => Subsingleton.elim a b)
    |>.isProperMap

omit [CompactSpace G] in
/-- The images of the cell of a vertex in the group. -/
theorem alcoveSlice_eq_of_mem_vertex {v : Finset (Σ j, Option (I j))}
    (hN : v.card = ∑ j, Fintype.card (I j)) {z : (Σ j, I j) → ℝ} (hz : z ∈ h.cellSet v) :
    ∀ y ∈ h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v, h.toIsCompactFrame.alcoveSlice y =
      Conjugation.mk (h.toIsCompactFrame.torusElement z) := fun _ hy =>
  congrArg (fun w => Conjugation.mk (h.toIsCompactFrame.torusElement w))
    (h.subsingleton_cellSet hN hy hz)

variable {τ : CompactOperatorBundle G (Conjugation G) K P} {τ' : CompactOperatorBundle
    h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup
    h.toIsCompactFrame.alcoveSystem.alcove) K P'}

omit [CompactSpace G] in
/-- **The boundary from a facet to a face of the alcove is bijective.** -/
theorem bijective_cellBoundary_alcove {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c)) (j : ℕ) :
    Bijective (τ'.cellBoundary (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul) j
      (insert i c) c) :=
  have := h.compactSpace_alcove
  h.bijective_cellBoundary _ h.isEmbedding_alcoveCoord h.alcove_subset_range_out τ' hi hr j

omit [CompactSpace G] in
/-- **A vertex has no groups in odd degree.** -/
theorem eq_zero_of_odd_vertex {v : Finset (Σ j, Option (I j))} (hv : IsCell v)
    (hN : v.card = ∑ j, Fintype.card (I j)) {a : ℕ} (ha : Odd a)
    (x : τ'.PartK (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) a) : x = 0 := by
  have := h.subsingleton_alcoveCell hN
  obtain ⟨y, hy, hyv⟩ := h.exists_wallSet_eq hv
  obtain ⟨q, hq⟩ := τ'.surjective_proj (WithTrivialAction.mk ⟨y, hy⟩)
  have hmem : τ'.proj q ∈ h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v := by
    rw [hq]
    exact ⟨hy, hyv⟩
  exact point_k0_eq_zero_of_odd (τ'.restrict (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v))
    ⟨q, hmem⟩ ha x

variable {Fm : P' → P}
  (hb : IsBundleMapAlong (h.toIsCompactFrame.torusGroup).subtype τ' τ
    h.toIsCompactFrame.alcoveSlice Fm)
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

variable (Fm Λ) in
set_option maxHeartbeats 800000 in
-- the types of the groups of the parts are large
/-- The map `t` takes a function on the weights to the class at the vertex `v` with these weights
along the field. -/
def IsVertexWeights {v : Finset (Σ j, Option (I j))} (hN : v.card = ∑ j, Fintype.card (I j))
    {a m : ℕ} (ha : a = 2 * m) (t : ((∀ j, I j → ℤ) →₀ ℤ) →+
      τ'.PartK (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) a) : Prop :=
  haveI := h.subsingleton_alcoveCell hN
  ∃ (y : WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove)
    (q : τ'.frames (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v)),
    (y.out : (Σ j, I j) → ℝ) ∈ h.cellSet v ∧ ∀ f : (∀ j, I j → ℤ) →₀ ℤ,
      HasPointWeights (τ₀ := τ'.restrict (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v))
        h.toIsCompactFrame.torusElement (Λ (y.out : (Σ j, I j) → ℝ))
        (h.toIsCompactFrame.torusGroup).subtype
        (fun p => Fm p.1) q
        ((τ'.restrict (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v)).pointEquiv q ha (t f)).1
        (f.mapDomain Sigma.uncurry)

include hb hΛ

set_option maxHeartbeats 800000 in
-- the types of the groups of the parts are large
/-- Maps with weights at the vertices along the field come from classes of the alcove. -/
theorem exists_pullK_eq_vertexWeights {a m : ℕ} (ha : a = 2 * m)
    {t : ∀ v, ((∀ j, I j → ℤ) →₀ ℤ) →+
      τ'.PartK (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) a}
    (htw : ∀ v (_ : IsCell v) (hN : v.card = ∑ j, Fintype.card (I j)),
      h.IsVertexWeights Fm Λ hN ha (t v))
    (f : (∀ j, I j → ℤ) →₀ ℤ) :
    ∃ u : τ'.PartK (h.alcovePart (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul) a,
      ∀ v, IsCell v → ∀ (hN : v.card = ∑ j, Fintype.card (I j)),
        τ'.isBundleMap_id.pullK (h.alcoveCell_subset (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) (h.isProperMap_inclusion_vertex hN)
          a u = t v f := by
  have := h.compactSpace_alcove
  let V := {v : Finset (Σ j, Option (I j)) // IsCell v ∧ v.card = ∑ j, Fintype.card (I j)}
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun v hv hN => (hV.false ⟨v, hv, hN⟩).elim⟩
  have : ∀ v : V, Subsingleton (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v.1) :=
    fun v => h.subsingleton_alcoveCell v.2.2
  choose x q hz hw using fun v : V => htw v.1 v.2.1 v.2.2
  obtain ⟨u, hu⟩ := h.exists_pullK_eq_partWeights (f := h.alcoveCoord) hΛ hb
      (continuous_subgroupSubtype _)
    Subtype.val_injective Subtype.range_coe h.toIsCompactFrame.alcoveCoord_smul
    h.isEmbedding_alcoveCoord h.alcove_subset_range_out (fun _ _ => rfl) hV x
    (fun v : V => h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v.1)
    (fun v => Set.ext fun y => ⟨fun hy => h.isEmbedding_alcoveCoord.injective
        (h.subsingleton_cellSet v.2.2 hy (hz v)),
      fun hy => (show y = x v from hy) ▸ hz v⟩)
    (fun v => h.alcoveCell_subset (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v.1) (fun v => h.isProperMap_inclusion_vertex v.2.2) ha q
    (t := fun v => t v.1) hw f
  exact ⟨u, fun v hv hN => hu ⟨v, hv, hN⟩⟩

include hΛ₀ hℓ hk

set_option maxHeartbeats 800000 in
-- the types of the groups of the parts are large
/-- In even degree the weights identify the group at a vertex with the functions on the
weights. -/
theorem exists_bijective_vertexWeights {v : Finset (Σ j, Option (I j))} (hv : IsCell v)
    (hN : v.card = ∑ j, Fintype.card (I j)) {a m : ℕ} (ha : a = 2 * m) :
    ∃ t : ((∀ j, I j → ℤ) →₀ ℤ) →+
        τ'.PartK (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) a,
      Bijective t ∧ h.IsVertexWeights Fm Λ hN ha t := by
  have := h.subsingleton_alcoveCell hN
  obtain ⟨z, hz⟩ := h.exists_cellSet_eq_openFace hv
  let y : WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove :=
    WithTrivialAction.mk ⟨z, hz.1.1⟩
  obtain ⟨p, hp⟩ := τ'.surjective_proj y
  have hmem : τ'.proj p ∈ h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v := by
    rw [hp]
    exact hz.1
  obtain ⟨t, ht, htw⟩ := h.exists_bijective_partWeights (z := (y.out : (Σ j, I j) → ℝ)) hΛ hΛ₀ hℓ
      hk hb
    (continuous_subgroupSubtype _) Subtype.val_injective Subtype.range_coe
    (S' := h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v)
    (h.alcoveSlice_eq_of_mem_vertex hN (z := (y.out : (Σ j, I j) → ℝ)) hz.1) ⟨p, hmem⟩ ha
  exact ⟨t, ht, y, ⟨p, hmem⟩, hz.1, htw⟩

set_option maxHeartbeats 800000 in
-- the types of the groups of the parts are large
/-- **The identifications at the vertices** are given by weights along the field and come from
classes of the alcove. -/
theorem exists_vertexWeights :
    ∃ t : ∀ v a, ((∀ j, I j → ℤ) →₀ ℤ) →+
        τ'.PartK (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) a,
      (∀ {v a}, IsCell v → v.card = ∑ j, Fintype.card (I j) → Even a → Bijective (t v a)) ∧
      (∀ v (_ : IsCell v) (hN : v.card = ∑ j, Fintype.card (I j)) a m (ha : a = 2 * m),
        h.IsVertexWeights Fm Λ hN ha (t v a)) ∧
      ∀ a f, ∃ u : τ'.PartK (h.alcovePart (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul) a,
        ∀ v, IsCell v → ∀ (hN : v.card = ∑ j, Fintype.card (I j)),
          τ'.isBundleMap_id.pullK (h.alcoveCell_subset (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) (h.isProperMap_inclusion_vertex hN)
            a u = t v a f := by
  classical
  have hex : ∀ v a, ∃ t : ((∀ j, I j → ℤ) →₀ ℤ) →+
      τ'.PartK (h.alcoveCell (f := h.alcoveCoord)
      h.toIsCompactFrame.alcoveCoord_smul v) a,
      ∀ (_ : IsCell v) (hN : v.card = ∑ j, Fintype.card (I j)) m (ha : a = 2 * m),
        Bijective t ∧ h.IsVertexWeights Fm Λ hN ha t := fun v a => by
    by_cases hva : (IsCell v ∧ v.card = ∑ j, Fintype.card (I j)) ∧ a = 2 * (a / 2)
    · obtain ⟨t, ht⟩ := h.exists_bijective_vertexWeights hb hΛ hΛ₀ hℓ hk hva.1.1 hva.1.2 hva.2
      refine ⟨t, fun _ _ m ha => ?_⟩
      obtain rfl : m = a / 2 := by omega
      exact ht
    · exact ⟨0, fun hv hN m ha => (hva ⟨⟨hv, hN⟩, by omega⟩).elim⟩
  choose t ht using hex
  refine ⟨t, fun {v a} hv hN hev => (ht v a hv hN (a / 2) (by
      obtain ⟨m, rfl⟩ := hev
      omega)).1,
    fun v hv hN a m ha => (ht v a hv hN m ha).2, fun a f => ?_⟩
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ha
  · exact h.exists_pullK_eq_vertexWeights hb hΛ (show a = 2 * m by omega)
      (fun v hv hN => (ht v a hv hN m (by omega)).2) f
  · refine ⟨0, fun v hv hN => ?_⟩
    rw [map_zero]
    exact (h.eq_zero_of_odd_vertex hv hN ha _).symm

end LieStrata.IsFactorFrame
