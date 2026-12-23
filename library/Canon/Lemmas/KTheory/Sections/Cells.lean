/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Pieces
import Canon.Lemmas.KTheory.Sections.Skeleta

/-!
# The components of the differential of a filtration by cells

When the strata of a filtration of the base of a twisting are finite disjoint unions of open
invariant parts, the component of the differential from a part `R` to a part `Q` one stratum
higher is the boundary of the cut of `Q ∪ R` into `Q` and `R`.  It vanishes when `R` is open in
`Q ∪ R`, so only the facets contribute.

## Main results

* `KTheory.CompactOperatorBundle.IsCut.boundary_eq_zero`: no component without incidence.
* `KTheory.CompactOperatorBundle.isCut_part`: the cut of two parts in successive strata.
* `KTheory.CompactOperatorBundle.pullK_differential_pushK`: the components.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  {F : ℕ → SubMulAction G X} (hclosed : ∀ p, IsClosed (F p : Set X))
  (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1)) {p : ℕ} {R Q : SubMulAction G X}
  (hR : (R : Set X) ⊆ stratum F p) (hRo : IsOpen (Subtype.val ⁻¹' (R : Set X) : Set (stratum F p)))
  (hQ : (Q : Set X) ⊆ stratum F (p + 1))
  (hQc : IsClosed (Subtype.val ⁻¹' (Q : Set X) : Set (stratum F (p + 1))))

include hclosed hmono in
/-- A stratum cuts its skeleton. -/
theorem isCut_stratum (p : ℕ) : IsCut (stratum F (p + 1)) (F (p + 1)) (F p) where
  left_subset := stratum_subset F (p + 1)
  right_subset := hmono p
  cover x hx := (em (x ∈ F p)).symm.imp (fun h => ⟨hx, h⟩) id
  disjoint := Set.disjoint_left.2 fun _ hx => hx.2
  isOpenEmbedding := isOpenEmbedding_stratum hclosed (p + 1)
  isClosedEmbedding := isClosedEmbedding_inclusion (hmono p) (hclosed p)

include hclosed hR hRo in
/-- A part that is open in its stratum is open in the skeleton. -/
theorem isOpenEmbedding_part :
    IsOpenEmbedding fun x : R => (⟨x.1, stratum_subset F p (hR x.2)⟩ : F p) :=
  (isOpenEmbedding_stratum hclosed p).comp (IsOpenEmbedding.inclusion hR hRo)

include hclosed hR hRo in
/-- A part of a stratum is closed in its union with the next stratum, which is open in the next
skeleton. -/
theorem isOpen_part_sup_stratum :
    IsOpen (Subtype.val ⁻¹' ((stratum F (p + 1) ⊔ R : SubMulAction G X) : Set X) :
      Set (F (p + 1))) := by
  obtain ⟨O, hO, hOR⟩ := isOpen_induced_iff.1 (isOpenEmbedding_part hclosed hR hRo).isOpen_range
  have h : (Subtype.val ⁻¹' ((stratum F (p + 1) ⊔ R : SubMulAction G X) : Set X) :
      Set (F (p + 1))) = Subtype.val ⁻¹' ((F p : Set X)ᶜ ∪ O) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx.2
      · refine Or.inr ?_
        have : (⟨x.1, stratum_subset F p (hR hx)⟩ : F p) ∈ (Subtype.val ⁻¹' O : Set (F p)) :=
          hOR.symm ▸ ⟨⟨x.1, hx⟩, rfl⟩
        exact this
    · intro hx
      by_cases hxp : x.1 ∈ (F p : Set X)
      · rcases hx with hx | hx
        · exact absurd hxp hx
        · have : (⟨x.1, hxp⟩ : F p) ∈ Set.range fun y : R =>
              (⟨y.1, stratum_subset F p (hR y.2)⟩ : F p) := hOR ▸ hx
          obtain ⟨y, hy⟩ := this
          exact Or.inr ((congrArg Subtype.val hy : y.1 = x.1) ▸ y.2)
      · exact Or.inl ⟨x.2, hxp⟩
  rw [h]
  exact ((hclosed p).isOpen_compl.union hO).preimage continuous_subtype_val

omit [TopologicalSpace X] in
include hmono hR in
/-- The next stratum and a part of a stratum lie in the next skeleton. -/
theorem part_sup_stratum_subset :
    ((stratum F (p + 1) ⊔ R : SubMulAction G X) : Set X) ⊆ F (p + 1) :=
  Set.union_subset (stratum_subset F (p + 1)) fun _ hx => hmono p (stratum_subset F p (hR hx))

include hclosed hR in
/-- The next stratum and a part of a stratum form a cut. -/
theorem isCut_stratum_part : IsCut (stratum F (p + 1)) (stratum F (p + 1) ⊔ R) R where
  left_subset := Set.subset_union_left
  right_subset := Set.subset_union_right
  cover := subset_rfl
  disjoint := Set.disjoint_left.2 fun _ hx hxR => hx.2 (stratum_subset F p (hR hxR))
  isOpenEmbedding := IsOpenEmbedding.inclusion _ (by
    show IsOpen (Subtype.val ⁻¹' (stratum F (p + 1) : Set X) : Set ↥(stratum F (p + 1) ⊔ R))
    rw [show (Subtype.val ⁻¹' (stratum F (p + 1) : Set X) : Set ↥(stratum F (p + 1) ⊔ R)) =
      Subtype.val ⁻¹' (F p : Set X)ᶜ from Set.ext fun x => ⟨fun hx => hx.2,
        fun hx => x.2.resolve_right fun h => hx (stratum_subset F p (hR h))⟩]
    exact (hclosed p).isOpen_compl.preimage continuous_subtype_val)
  isClosedEmbedding := IsClosedEmbedding.inclusion _ (by
    show IsClosed (Subtype.val ⁻¹' (R : Set X) : Set ↥(stratum F (p + 1) ⊔ R))
    rw [show (Subtype.val ⁻¹' (R : Set X) : Set ↥(stratum F (p + 1) ⊔ R)) =
      Subtype.val ⁻¹' (F p : Set X) from Set.ext fun x => ⟨fun hx => stratum_subset F p (hR hx),
        fun hx => x.2.resolve_left fun h => h.2 hx⟩]
    exact (hclosed p).preimage continuous_subtype_val)

include hclosed hR hQc in
/-- A part of the next stratum with `R` is closed in the next stratum with `R`. -/
theorem isClosed_part_sup :
    IsClosed (Subtype.val ⁻¹' ((Q ⊔ R : SubMulAction G X) : Set X) :
      Set ↥(stratum F (p + 1) ⊔ R)) := by
  have hS := isCut_stratum_part hclosed hR
  have h : (Subtype.val ⁻¹' ((Q ⊔ R : SubMulAction G X) : Set X) :
      Set ↥(stratum F (p + 1) ⊔ R))ᶜ =
      Set.inclusion hS.left_subset ''
        (Subtype.val ⁻¹' (Q : Set X) : Set (stratum F (p + 1)))ᶜ := by
    apply Set.ext
    intro y
    constructor
    · intro hy
      rcases y.2 with h | h
      · exact ⟨⟨y.1, h⟩, fun hq => hy (Or.inl hq), rfl⟩
      · exact absurd (Or.inr h) hy
    · rintro ⟨z, hz, rfl⟩ (h | h)
      · exact hz h
      · exact Set.disjoint_left.1 hS.disjoint z.2 h
  rw [← isOpen_compl_iff, h]
  exact hS.isOpenEmbedding.isOpenMap _ hQc.isOpen_compl

include hclosed hR hQ in
/-- **A part of a stratum and a part of the next one form a cut.** -/
theorem isCut_part : IsCut Q (Q ⊔ R) R where
  left_subset := Set.subset_union_left
  right_subset := Set.subset_union_right
  cover := subset_rfl
  disjoint := (isCut_stratum_part hclosed hR).disjoint.mono_left hQ
  isOpenEmbedding := IsOpenEmbedding.inclusion _ (by
    show IsOpen (Subtype.val ⁻¹' (Q : Set X) : Set ↥(Q ⊔ R))
    rw [show (Subtype.val ⁻¹' (Q : Set X) : Set ↥(Q ⊔ R)) =
      Subtype.val ⁻¹' (F p : Set X)ᶜ from Set.ext fun x => ⟨fun hx => (hQ hx).2,
        fun hx => x.2.resolve_right fun h => hx (stratum_subset F p (hR h))⟩]
    exact (hclosed p).isOpen_compl.preimage continuous_subtype_val)
  isClosedEmbedding := IsClosedEmbedding.inclusion _ (by
    show IsClosed (Subtype.val ⁻¹' (R : Set X) : Set ↥(Q ⊔ R))
    rw [show (Subtype.val ⁻¹' (R : Set X) : Set ↥(Q ⊔ R)) =
      Subtype.val ⁻¹' (F p : Set X) from Set.ext fun x => ⟨fun hx => stratum_subset F p (hR hx),
        fun hx => x.2.resolve_left fun h => (hQ h).2 hx⟩]
    exact (hclosed p).preimage continuous_subtype_val)

variable [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] in
include hclosed hmono hR hRo in
/-- The next stratum with a part of a stratum is locally compact. -/
theorem locallyCompactSpace_part_sup_stratum :
    LocallyCompactSpace ↥(stratum F (p + 1) ⊔ R) :=
  have : LocallyCompactSpace (F (p + 1)) := (hclosed (p + 1)).locallyCompactSpace
  (IsOpenEmbedding.inclusion (part_sup_stratum_subset hmono hR)
    (isOpen_part_sup_stratum hclosed hR hRo)).locallyCompactSpace

omit [T2Space X] in
include hclosed hmono hR hRo hQ hQc in
/-- Two parts in successive strata together are locally compact. -/
theorem locallyCompactSpace_part_sup : LocallyCompactSpace ↥(Q ⊔ R) :=
  have := locallyCompactSpace_part_sup_stratum hclosed hmono hR hRo
  (IsClosedEmbedding.inclusion (s := ((Q ⊔ R : SubMulAction G X) : Set X))
    (t := ((stratum F (p + 1) ⊔ R : SubMulAction G X) : Set X))
    (Set.union_subset_union_left _ hQ)
    (isClosed_part_sup hclosed hR hQc)).locallyCompactSpace

variable [TopologicalSpace G] [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

omit [LocallyCompactSpace X] in
/-- **No component without incidence**: the boundary of a cut whose closed part is open is
zero. -/
theorem IsCut.boundary_eq_zero {O U C : SubMulAction G X} [LocallyCompactSpace U]
    (hc : IsCut O U C) (ho : IsOpen (Subtype.val ⁻¹' (C : Set X) : Set U)) (j : ℕ)
    (x : τ.PartK C (j + 1)) : hc.boundary j x = 0 :=
  (hc.exact_pull_boundary j x).2 ⟨τ.isBundleMap_id.pushK hc.right_subset
    (IsOpenEmbedding.inclusion hc.right_subset ho) (j + 1) x,
    τ.isBundleMap_id.pullK_pushK hc.right_subset _ _ (j + 1) x⟩

variable (τ)

/-- **The components of the differential.**  A class of a part of a stratum, extended to the
stratum, has as its differential on a part of the next stratum the boundary of their cut. -/
theorem pullK_differential_pushK (j : ℕ) (x : τ.PartK R (j + 1)) :
    τ.isBundleMap_id.pullK hQ (IsClosedEmbedding.inclusion hQ hQc).isProperMap j
        ((τ.skeletaTower hclosed hmono).differential p j
          (τ.isBundleMap_id.pushK hR (IsOpenEmbedding.inclusion hR hRo) (j + 1) x)) =
      haveI := locallyCompactSpace_part_sup hclosed hmono hR hRo hQ hQc
      (isCut_part hclosed hR hQ).boundary j x := by
  have := locallyCompactSpace_part_sup hclosed hmono hR hRo hQ hQc
  have := locallyCompactSpace_part_sup_stratum hclosed hmono hR hRo
  have : LocallyCompactSpace (F (p + 1)) := (hclosed (p + 1)).locallyCompactSpace
  have hS := isCut_stratum_part hclosed hR
  have hU : Set.MapsTo id ((stratum F (p + 1) ⊔ R : SubMulAction G X) : Set X) (F (p + 1)) :=
    part_sup_stratum_subset hmono hR
  have hQU : Set.MapsTo id ((Q ⊔ R : SubMulAction G X) : Set X)
      ((stratum F (p + 1) ⊔ R : SubMulAction G X) : Set X) := Set.union_subset_union_left _ hQ
  have hUo : IsOpenEmbedding (hU.restrict id _ _) :=
    IsOpenEmbedding.inclusion (part_sup_stratum_subset hmono hR)
      (isOpen_part_sup_stratum hclosed hR hRo)
  have e₁ : (τ.skeletaTower hclosed hmono).differential p j
      (τ.isBundleMap_id.pushK hR (IsOpenEmbedding.inclusion hR hRo) (j + 1) x) =
      hS.boundary j x := by
    have e₀ := hS.boundary_pushK (isCut_stratum hclosed hmono p) τ.isBundleMap_id hU
      (Set.mapsTo_id _) (fun _ hy => stratum_subset F p (hR hy)) hUo IsOpenEmbedding.id
      (isOpenEmbedding_part hclosed hR hRo) j x
    refine Eq.trans ?_ (((pushK_id _ j (hS.boundary j x)).symm.trans e₀).symm)
    show (τ.skeletaTower hclosed hmono).boundary p j ((τ.skeletaTower hclosed hmono).inclusion p
      (j + 1) _) = _
    have e₂ := τ.isBundleMap_id.pushK_pushK (τ.isBundleMap_id) (stratum_subset F p)
      (isOpenEmbedding_stratum hclosed p) hR (IsOpenEmbedding.inclusion hR hRo)
      (isOpenEmbedding_part hclosed hR hRo) (j + 1) x
    unfold IsCut.boundary
    refine congrArg ((τ.skeletaTower hclosed hmono).boundary p j) (Eq.trans ?_ e₂)
    unfold IsBundleMap.pushK
    rfl
  rw [e₁, hS.boundary_pullK (isCut_part hclosed hR hQ) τ.isBundleMap_id hQU hQ
    (Set.mapsTo_id _) (IsClosedEmbedding.inclusion hQU
      (isClosed_part_sup hclosed hR hQc)).isProperMap
    (IsClosedEmbedding.inclusion hQ hQc).isProperMap isProperMap_id]
  congr 1
  exact pullK_id _ (j + 1) x

end KTheory.CompactOperatorBundle
