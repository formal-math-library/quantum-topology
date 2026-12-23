/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CellTower
import Canon.Lemmas.KTheory.Sections.Cells
import Canon.Lemmas.KTheory.Sections.Layers

/-!
# The tower of a filtration by cells

When the strata of a filtration of the base of a twisting consist of cells indexed by sets of
walls, and a cell is open in its union with a cell of the stratum below that is no facet of it,
the tower of the filtration has these cells as a cell decomposition.

## Main definitions

* `KTheory.CompactOperatorBundle.cellProj`: the component of a class of a stratum at a cell.
* `KTheory.CompactOperatorBundle.cellBoundary`: the component of the differential.

## Main results

* `KTheory.CompactOperatorBundle.bijective_cellProj`: a class of a stratum is the family of its
  components.
* `KTheory.CompactOperatorBundle.isCellDecomposition`: the decomposition.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [T2Space X] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (F : ℕ → SubMulAction G X) {ι : Type*} (C : Finset ι → SubMulAction G X)

open Classical in
/-- The component at a cell of a class of a stratum. -/
def cellProj (p j : ℕ) (c : Finset ι) : τ.PartK (stratum F p) j →+ τ.PartK (C c) j :=
  if h : ∃ hsub : (C c : Set X) ⊆ stratum F p, IsProperMap (Set.inclusion hsub) then
    τ.isBundleMap_id.pullK h.1 h.2 j
  else 0

open Classical in
/-- The component of the differential from a cell to a cell of the next stratum. -/
def cellBoundary (j : ℕ) (r c : Finset ι) : τ.PartK (C r) (j + 1) →+ τ.PartK (C c) j :=
  if h : IsCut (C c) (C c ⊔ C r) (C r) ∧ LocallyCompactSpace ↥(C c ⊔ C r) then
    haveI := h.2
    h.1.boundary j
  else 0

variable {F C}

omit [T2Space X] in
/-- The component at a cell is the restriction to it. -/
theorem cellProj_eq {p j : ℕ} {c : Finset ι} (hsub : (C c : Set X) ⊆ stratum F p)
    (hp : IsProperMap (Set.inclusion hsub)) (x : τ.PartK (stratum F p) j) :
    τ.cellProj F C p j c x = τ.isBundleMap_id.pullK hsub hp j x :=
  DFunLike.congr_fun (dif_pos (c := ∃ hsub : (C c : Set X) ⊆ stratum F p,
    IsProperMap (Set.inclusion hsub)) ⟨hsub, hp⟩) x

/-- The component of the differential is the boundary of the cut of the two cells. -/
theorem cellBoundary_eq {r c : Finset ι} [hl : LocallyCompactSpace ↥(C c ⊔ C r)]
    (h : IsCut (C c) (C c ⊔ C r) (C r)) (j : ℕ) (x : τ.PartK (C r) (j + 1)) :
    τ.cellBoundary C j r c x = h.boundary j x :=
  DFunLike.congr_fun (dif_pos (c := IsCut (C c) (C c ⊔ C r) (C r) ∧
    LocallyCompactSpace ↥(C c ⊔ C r)) ⟨h, hl⟩) x

variable [DecidableEq ι] [Fintype ι] [LocallyCompactSpace X] {V : Finset ι → Prop} {N : ℕ}
  (hclosed : ∀ p, IsClosed (F p : Set X)) (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1))
  (hsub : ∀ {p c}, V c → c.card + p = N → (C c : Set X) ⊆ stratum F p)
  (hopen : ∀ {p c}, V c → c.card + p = N →
    IsOpen (Subtype.val ⁻¹' (C c : Set X) : Set (stratum F p)))
  (hcover : ∀ {p}, p ≤ N → ∀ x ∈ stratum F p, ∃ c, V c ∧ c.card + p = N ∧ x ∈ C c)
  (hdisj : ∀ {c c'}, V c → V c' → c.card = c'.card → c ≠ c' → Disjoint (C c : Set X) (C c'))
  (hfacet : ∀ {c r}, V c → V r → r.card = c.card + 1 → ¬c ⊆ r →
    IsOpen (Subtype.val ⁻¹' (C r : Set X) : Set ↥(C c ⊔ C r)))

omit [TopologicalSpace G] [ContinuousSMul G X] [T2Space X] [IsTopologicalGroup G] [CompactSpace G]
  [DecidableEq ι] [Fintype ι] [LocallyCompactSpace X] in
include hopen hcover hdisj in
/-- A cell is closed in its stratum. -/
theorem isClosed_cell {p : ℕ} {c : Finset ι} (hc : V c) (hcard : c.card + p = N) :
    IsClosed (Subtype.val ⁻¹' (C c : Set X) : Set (stratum F p)) := by
  have h : (Subtype.val ⁻¹' (C c : Set X) : Set (stratum F p))ᶜ =
      ⋃ c' : {c' : Finset ι // V c' ∧ c'.card + p = N ∧ c' ≠ c},
        Subtype.val ⁻¹' (C c'.1 : Set X) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨c', hc', hcard', hx'⟩ := hcover (by omega) x.1 x.2
      exact ⟨⟨c', hc', hcard', fun e => hx (e ▸ hx')⟩, hx'⟩
    · rintro ⟨⟨c', hc', hcard', hne⟩, hx'⟩ hx
      exact Set.disjoint_left.1 (hdisj hc' hc (by omega) hne) hx' hx
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun c' => hopen c'.2.1 c'.2.2.1

omit [TopologicalSpace G] [ContinuousSMul G X] [T2Space X] [IsTopologicalGroup G] [CompactSpace G]
  [DecidableEq ι] [Fintype ι] [LocallyCompactSpace X] in
include hsub hopen hcover hdisj in
/-- The inclusion of a cell in its stratum is proper. -/
theorem isProperMap_cell {p : ℕ} {c : Finset ι} (hc : V c) (hcard : c.card + p = N) :
    IsProperMap fun x : C c => (⟨x.1, hsub hc hcard x.2⟩ : stratum F p) :=
  (IsClosedEmbedding.inclusion (hsub hc hcard)
    (isClosed_cell hopen hcover hdisj hc hcard)).isProperMap

omit [DecidableEq ι] in
include hclosed hsub hopen hcover hdisj in
/-- A class of a stratum is the family of its components at the cells. -/
theorem bijective_cellProj {p j : ℕ} (hp : p ≤ N) : Function.Bijective fun
    (x : τ.PartK (stratum F p) j) (c : {c : Finset ι // V c ∧ c.card + p = N}) =>
      τ.cellProj F C p j c.1 x := by
  classical
  have := locallyCompactSpace_stratum hclosed p
  have hcover' : (stratum F p : Set X) ⊆
      ⋃ c : {c : Finset ι // V c ∧ c.card + p = N}, (C c.1 : Set X) := fun x hx => by
    obtain ⟨c, hc, hcard, hxc⟩ := hcover hp x hx
    exact Set.mem_iUnion.2 ⟨⟨c, hc, hcard⟩, hxc⟩
  have hdisj' : Pairwise fun c c' : {c : Finset ι // V c ∧ c.card + p = N} =>
      Disjoint (C c.1 : Set X) (C c'.1) := fun c c' hne =>
    hdisj c.2.1 c'.2.1 (by have := c.2.2; have := c'.2.2; omega) fun e => hne (Subtype.ext e)
  have hb := (layerEquiv (T := stratum F p) (fun c => hsub c.2.1 c.2.2) hcover' hdisj' τ
    (fun c => hopen c.2.1 c.2.2) (EuclideanSpace ℝ (Fin j))).bijective
  refine (iff_of_eq (congrArg Function.Bijective (funext fun x => funext fun c => ?_))).1 hb
  refine ((layerEquiv_apply _ hcover' hdisj' τ (fun c => hopen c.2.1 c.2.2) _ x c).trans
    ?_).trans (cellProj_eq τ (hsub c.2.1 c.2.2)
      (isProperMap_cell hsub hopen hcover hdisj c.2.1 c.2.2) x).symm
  unfold IsBundleMap.pullK
  rfl

/-- The class of a cell, extended by zero to its stratum. -/
abbrev cellExtend {p : ℕ} (j : ℕ) {r : Finset ι} (hr : V r) (hcard : r.card + p = N) :
    τ.PartK (C r) j →+ τ.PartK (stratum F p) j :=
  τ.isBundleMap_id.pushK (hsub hr hcard)
    (IsOpenEmbedding.inclusion (hsub hr hcard) (hopen hr hcard)) j

omit [DecidableEq ι] [Fintype ι] [LocallyCompactSpace X] in
include hsub hopen hcover hdisj in
/-- The components of an extended class. -/
private theorem cellProj_cellExtend {p j : ℕ} {r c : Finset ι} (hr : V r) (hrp : r.card + p = N)
    (hc : V c) (hcp : c.card + p = N) (hne : r ≠ c) (y : τ.PartK (C r) j) :
    τ.cellProj F C p j c (τ.cellExtend hsub hopen j hr hrp y) = 0 := by
  rw [cellProj_eq τ (hsub hc hcp) (isProperMap_cell hsub hopen hcover hdisj hc hcp), cellExtend]
  unfold IsBundleMap.pullK IsBundleMap.pushK
  refine (AlgAction.k0Map_k0Map _ _ y).trans (AlgAction.k0Map_eq_zero _ (fun φ => ?_) y)
  exact ZeroAtInftyContinuousMap.ext fun z => Sections.ext fun q =>
    (τ.isBundleMap_id.restrictParts (S' := C r) (S := stratum F p)
      (hsub hr hrp)).extend_apply_of_not_mem
      (IsOpenEmbedding.inclusion (hsub hr hrp) (hopen hr hrp)) (φ z)
      (q := ⟨q.1, hsub hc hcp q.2⟩) fun ⟨w, hw⟩ =>
        Set.disjoint_left.1 (hdisj hr hc (by omega) hne) w.2
          ((show w.1 = τ.proj q.1 from congrArg Subtype.val hw).symm ▸ q.2)

omit [DecidableEq ι] [Fintype ι] [LocallyCompactSpace X] in
include hsub hopen hcover hdisj in
/-- The component at the cell of an extended class is the class. -/
private theorem cellProj_cellExtend_self {p j : ℕ} {r : Finset ι} (hr : V r)
    (hrp : r.card + p = N) (y : τ.PartK (C r) j) :
    τ.cellProj F C p j r (τ.cellExtend hsub hopen j hr hrp y) = y := by
  rw [cellProj_eq τ (hsub hr hrp) (isProperMap_cell hsub hopen hcover hdisj hr hrp)]
  exact τ.isBundleMap_id.pullK_pushK (hsub hr hrp) _ _ j y

omit [DecidableEq ι] [Fintype ι] in
include hclosed hmono hsub hopen hcover hdisj hfacet in
/-- The differential of an extended class. -/
private theorem cellProj_differential_cellExtend {p j : ℕ} {r c : Finset ι} (hr : V r)
    (hrp : r.card + p = N) (hc : V c) (hcp : c.card + (p + 1) = N) [Decidable (c ⊆ r)]
    (y : τ.PartK (C r) (j + 1)) :
    τ.cellProj F C (p + 1) j c ((τ.skeletaTower hclosed hmono).differential p j
        (τ.cellExtend hsub hopen (j + 1) hr hrp y)) =
      if c ⊆ r then τ.cellBoundary C j r c y else 0 := by
  have hcl := isClosed_cell hopen hcover hdisj hc hcp
  have hs := isCut_part hclosed (hsub hr hrp) (hsub hc hcp)
  have := locallyCompactSpace_part_sup hclosed hmono (hsub hr hrp) (hopen hr hrp) (hsub hc hcp) hcl
  refine (cellProj_eq τ (hsub hc hcp) (isProperMap_cell hsub hopen hcover hdisj hc hcp) _).trans
    ((τ.pullK_differential_pushK hclosed hmono (hsub hr hrp) (hopen hr hrp)
      (hsub hc hcp) hcl j y).trans ?_)
  split_ifs with h
  · exact (cellBoundary_eq τ hs j y).symm
  · exact hs.boundary_eq_zero (hfacet hc hr (by omega) h) j y

include hclosed hmono hsub hopen hcover hdisj hfacet in
/-- **The tower of a filtration by cells has a cell decomposition.** -/
theorem isCellDecomposition :
    (τ.skeletaTower hclosed hmono).IsCellDecomposition
      (E := fun c j => τ.PartK (C c) j) V N
      (fun p j c => τ.cellProj F C p j c) (fun j r c => τ.cellBoundary C j r c) :=
  SkeletalTower.isCellDecomposition_of_extend
    (τ.bijective_cellProj hclosed hsub hopen hcover hdisj)
    (τ.cellExtend hsub hopen)
    (τ.cellProj_cellExtend_self hsub hopen hcover hdisj)
    (τ.cellProj_cellExtend hsub hopen hcover hdisj)
    (τ.cellProj_differential_cellExtend hclosed hmono hsub hopen hcover hdisj hfacet)

end KTheory.CompactOperatorBundle
