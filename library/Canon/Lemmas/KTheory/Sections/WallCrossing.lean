/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.MapsAlong
import Mathlib.Topology.LocallyClosed

/-!
# Crossing a wall

Two open invariant parts `C`, `D` and a wall `Z` between them form an open part, and each side
with the wall is cut into the side and the wall.  The boundaries from the wall to the two sides
cancel after extension by zero to a part that contains all three.  So a map of twistings that
exchanges the sides anticommutes with the extension from a side, on the boundaries from the wall.

## Main results

* `KTheory.CompactOperatorBundle.isCut_side`: a side and the wall.
* `KTheory.CompactOperatorBundle.pushK_boundary_add_eq_zero`: the two sides cancel.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_pushK_boundary`: a map exchanging the
  sides.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {C D Z W T : SubMulAction G X}

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- A part is closed in a part that it covers with a disjoint open one. -/
theorem isClosedEmbedding_inclusion_of_cover (hT : (C : Set X) ⊆ T) (hD : IsOpen (D : Set X))
    (hd : Disjoint (C : Set X) D) (hcov : (T : Set X) ⊆ C ∪ D) :
    IsClosedEmbedding (Set.inclusion hT) := by
  refine IsClosedEmbedding.inclusion hT ?_
  refine ⟨?_⟩
  convert hD.preimage continuous_subtype_val using 1
  exact Set.ext fun x => ⟨fun hc => (hcov x.2).resolve_left hc,
    fun hd' hc => Set.disjoint_left.1 hd hc hd'⟩

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- An open part is cut off from a disjoint part. -/
theorem isCut_side (hC : IsOpen (C : Set X)) (hd : Disjoint (C : Set X) Z) :
    IsCut C (C ⊔ Z) Z where
  left_subset := Set.subset_union_left
  right_subset := Set.subset_union_right
  cover := subset_rfl
  disjoint := hd
  isOpenEmbedding := IsOpenEmbedding.inclusion Set.subset_union_left
    (hC.preimage continuous_subtype_val)
  isClosedEmbedding := isClosedEmbedding_inclusion_of_cover _ hC hd.symm
    (Set.union_comm _ _).subset

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- A side of a wall in an open part is locally closed with the wall. -/
theorem isLocallyClosed_side (hD : IsOpen (D : Set X))
    (hV : IsOpen ((C ⊔ D ⊔ Z : SubMulAction G X) : Set X)) (hd : Disjoint (C : Set X) D)
    (hDZ : Disjoint (D : Set X) Z) : IsLocallyClosed ((C ⊔ Z : SubMulAction G X) : Set X) := by
  refine ⟨_, _, hV, hD.isClosed_compl, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro (h | h)
    · exact ⟨Or.inl (Or.inl h), Set.disjoint_left.1 hd h⟩
    · exact ⟨Or.inr h, Set.disjoint_right.1 hDZ h⟩
  · rintro ⟨(h | h) | h, hD'⟩
    · exact Or.inl h
    · exact absurd h hD'
    · exact Or.inr h

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X]

variable (hC : IsOpen (C : Set X)) (hD : IsOpen (D : Set X))
  (hV : IsOpen ((C ⊔ D ⊔ Z : SubMulAction G X) : Set X)) (hd : Disjoint (C : Set X) D)
  (hCZ : Disjoint (C : Set X) Z) (hDZ : Disjoint (D : Set X) Z)
  (hW : ((C ⊔ D ⊔ Z : SubMulAction G X) : Set X) ⊆ W)

variable [LocallyCompactSpace X]
  [LocallyCompactSpace (C ⊔ Z : SubMulAction G X)] [LocallyCompactSpace (D ⊔ Z : SubMulAction G X)]

include hV hd hW in
/-- **Across a wall the extensions of the two boundaries cancel.** -/
theorem pushK_boundary_add_eq_zero (hCW : (C : Set X) ⊆ W) (hDW : (D : Set X) ⊆ W) (j : ℕ)
    (z : τ.PartK Z (j + 1)) :
    τ.isBundleMap_id.pushK hCW (IsOpenEmbedding.inclusion hCW (hC.preimage continuous_subtype_val))
        j ((isCut_side hC hCZ).boundary j z) +
      τ.isBundleMap_id.pushK hDW (IsOpenEmbedding.inclusion hDW (hD.preimage continuous_subtype_val))
        j ((isCut_side hD hDZ).boundary j z) = 0 := by
  have hU : IsOpen ((C ⊔ D : SubMulAction G X) : Set X) := hC.union hD
  have hUV := isCut_side (Z := Z) hU (Disjoint.union_left hCZ hDZ)
  have : LocallyCompactSpace (C ⊔ D ⊔ Z : SubMulAction G X) := hV.locallyCompactSpace
  have : LocallyCompactSpace (C ⊔ D : SubMulAction G X) := hU.locallyCompactSpace
  have h₁ : IsCut C (C ⊔ D) D := isCut_side hC hd
  have h₂ : IsCut D (C ⊔ D) C :=
    ⟨Set.subset_union_right, Set.subset_union_left, (Set.union_comm _ _).subset, hd.symm,
      IsOpenEmbedding.inclusion Set.subset_union_right (hD.preimage continuous_subtype_val),
      isClosedEmbedding_inclusion_of_cover _ hD hd subset_rfl⟩
  have hsC : ((C ⊔ Z : SubMulAction G X) : Set X) ⊆ (C ⊔ D ⊔ Z : SubMulAction G X) :=
    Set.union_subset_union_left _ Set.subset_union_left
  have hsD : ((D ⊔ Z : SubMulAction G X) : Set X) ⊆ (C ⊔ D ⊔ Z : SubMulAction G X) :=
    Set.union_subset_union_left _ Set.subset_union_right
  have eC := hUV.boundary_pullK (τ := τ) (isCut_side hC hCZ) τ.isBundleMap_id
    (U' := C ⊔ Z) hsC Set.subset_union_left
    (Set.mapsTo_id _)
    (isClosedEmbedding_inclusion_of_cover (C := C ⊔ Z) (T := C ⊔ D ⊔ Z) hsC hD
      (Disjoint.union_left hd hDZ.symm) (Set.union_right_comm _ _ _).subset).isProperMap
    h₂.isClosedEmbedding.isProperMap isProperMap_id j z
  have eD := hUV.boundary_pullK (τ := τ) (isCut_side hD hDZ) τ.isBundleMap_id
    (U' := D ⊔ Z) hsD Set.subset_union_right
    (Set.mapsTo_id _)
    (isClosedEmbedding_inclusion_of_cover (C := D ⊔ Z) (T := C ⊔ D ⊔ Z) hsD hC
      (Disjoint.union_left hd.symm hCZ.symm) fun x hx =>
        hx.elim (fun h => h.elim Or.inr fun h => Or.inl (Or.inl h))
          fun h => Or.inl (Or.inr h)).isProperMap
    h₁.isClosedEmbedding.isProperMap isProperMap_id j z
  have hz : τ.isBundleMap_id.pullK (Set.mapsTo_id (Z : Set X)) isProperMap_id (j + 1) z = z :=
    AlgAction.k0Map_eq_id _ (fun _ => rfl) z
  rw [hz] at eC eD
  let y := hUV.boundary (τ := τ) j z
  have hUW : ((C ⊔ D : SubMulAction G X) : Set X) ⊆ W := Set.union_subset hCW hDW
  have hUWo := IsOpenEmbedding.inclusion hUW (hU.preimage continuous_subtype_val)
  have hVWo := IsOpenEmbedding.inclusion hW (hV.preimage continuous_subtype_val)
  have hy : τ.isBundleMap_id.pushK hUW hUWo j y = 0 := by
    refine ((τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id hW hVWo hUV.left_subset
      hUV.isOpenEmbedding hUWo j y).symm.trans ?_)
    exact (congrArg (τ.isBundleMap_id.pushK hW hVWo j)
      ((hUV.exact_boundary_push j _).2 ⟨z, rfl⟩)).trans (map_zero _)
  have e₁ := τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id hUW hUWo h₁.left_subset
    h₁.isOpenEmbedding (IsOpenEmbedding.inclusion hCW (hC.preimage continuous_subtype_val)) j
    (h₂.pull j y)
  have e₂ := τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id hUW hUWo h₂.left_subset
    h₂.isOpenEmbedding (IsOpenEmbedding.inclusion hDW (hD.preimage continuous_subtype_val)) j
    (h₁.pull j y)
  refine Eq.trans ?_ hy
  refine Eq.trans ?_ (congrArg (τ.isBundleMap_id.pushK hUW hUWo j) (h₁.push_pull_add h₂ j y))
  exact (congrArg₂ (· + ·) ((congrArg _ eC.symm).trans e₁.symm)
    ((congrArg _ eD.symm).trans e₂.symm)).trans (map_add _ _ _).symm

variable {F : P → P} {f : X → X} {φ : G →* G} (hφ : Continuous φ)

include hD hV hd hDZ hW in
/-- **A map that exchanges the sides anticommutes with the extension from a side**, on the
boundaries from the wall. -/
theorem IsBundleMapAlong.pullK_pushK_boundary (hb : IsBundleMapAlong φ τ τ f F)
    (hCW : (C : Set X) ⊆ W) (hDW : (D : Set X) ⊆ W) (hfW : Set.MapsTo f W W)
    (hWp : IsProperMap (hfW.restrict f W W)) (hfD : Set.MapsTo f D C)
    (hDp : IsProperMap (hfD.restrict f D C)) (hfZ : Set.MapsTo f Z Z)
    (hZp : IsProperMap (hfZ.restrict f Z Z))
    (hfT : Set.MapsTo f (D ⊔ Z : SubMulAction G X) (C ⊔ Z : SubMulAction G X))
    (hTp : IsProperMap (hfT.restrict f _ _)) (hpre : ∀ x ∈ W, f x ∈ C → x ∈ D) (j : ℕ)
    (z : τ.PartK Z (j + 1)) :
    hb.pullK hφ hfW hWp j (τ.isBundleMap_id.pushK hCW
        (IsOpenEmbedding.inclusion hCW (hC.preimage continuous_subtype_val)) j
        ((isCut_side hC hCZ).boundary j z)) =
      -τ.isBundleMap_id.pushK hCW
        (IsOpenEmbedding.inclusion hCW (hC.preimage continuous_subtype_val)) j
        ((isCut_side hC hCZ).boundary j (hb.pullK hφ hfZ hZp (j + 1) z)) := by
  refine (hb.pullK_pushK hφ hCW hDW _
    (IsOpenEmbedding.inclusion hDW (hD.preimage continuous_subtype_val)) hfW hfD hWp hDp hpre j
    _).trans ?_
  rw [hb.pullK_boundary hφ (isCut_side hC hCZ) (isCut_side hD hDZ) hfT hfD hfZ hTp hDp hZp j z]
  exact eq_neg_of_add_eq_zero_right
    (pushK_boundary_add_eq_zero hC hD hV hd hCZ hDZ hW hCW hDW j _)

end KTheory.CompactOperatorBundle
