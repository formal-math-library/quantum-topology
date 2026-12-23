/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.ClosedBox
import Canon.Lemmas.KTheory.Sections.ConvexCell
import Canon.Lemmas.KTheory.Sections.Exhaustion
import Mathlib.Topology.LocallyClosed

/-!
# Boxes without some of their facets

For a group that acts trivially on a base with real coordinates, restriction from a closed box to
a face is bijective, so a box without one facet has no suspended groups.  Removing further facets
keeps this, as long as one coordinate keeps exactly one end: by exactness, since the part removed
at each step is a box of the same kind.  An exhaustion extends this to closed half spaces, and it
gives bijective extension by zero between nested open cubes.

## Main definitions

* `KTheory.cutBox`: a closed box without some of its facets.

## Main results

* `KTheory.CompactOperatorBundle.IsCut.bijective_boundary_of_eq_zero`: the boundary is bijective
  when the whole vanishes.
* `KTheory.CompactOperatorBundle.cutBox_eq_zero`: boxes with a half-open side have no groups.
* `KTheory.CompactOperatorBundle.suspended_eq_zero_of_halfSpace`: closed half spaces have none.
* `KTheory.CompactOperatorBundle.hasCubeExcision`: extension between nested cubes is bijective.
-/

open Function Set Topology Metric
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

variable {ι : Type*}

/-- The box from `a` to `b` without its lower facets in the directions of `lo` and its upper
facets in those of `hi`. -/
def cutBox (a b : ι → ℝ) (lo hi : Finset ι) : Set (ι → ℝ) :=
  Icc a b ∩ {v | (∀ i ∈ lo, a i < v i) ∧ ∀ i ∈ hi, v i < b i}

/-- Membership of a box without some facets. -/
theorem mem_cutBox {a b v : ι → ℝ} {lo hi : Finset ι} :
    v ∈ cutBox a b lo hi ↔
      (a ≤ v ∧ v ≤ b) ∧ (∀ i ∈ lo, a i < v i) ∧ ∀ i ∈ hi, v i < b i :=
  Iff.rfl

/-- Boxes without some facets are locally closed. -/
theorem isLocallyClosed_cutBox (a b : ι → ℝ) (lo hi : Finset ι) :
    IsLocallyClosed (cutBox a b lo hi) := by
  refine ⟨{v | (∀ i ∈ lo, a i < v i) ∧ ∀ i ∈ hi, v i < b i}, Icc a b, ?_, isClosed_Icc,
    inter_comm _ _⟩
  rw [show {v : ι → ℝ | (∀ i ∈ lo, a i < v i) ∧ ∀ i ∈ hi, v i < b i} =
    (⋂ i ∈ lo, (fun v => v i) ⁻¹' Ioi (a i)) ∩ ⋂ i ∈ hi, (fun v => v i) ⁻¹' Iio (b i) from
      Set.ext fun v => by simp]
  exact (isOpen_biInter_finset fun i _ => isOpen_Ioi.preimage (continuous_apply i)).inter
    (isOpen_biInter_finset fun i _ => isOpen_Iio.preimage (continuous_apply i))

variable [DecidableEq ι]

/-- The points of a box without some facets that are not above the lower end in one direction
form the box over that end. -/
theorem cutBox_update_hi {a b : ι → ℝ} {lo hi : Finset ι} {i : ι} (hab : a ≤ b)
    (hlt : i ∈ hi → a i < b i) :
    cutBox a (update b i (a i)) lo (hi.erase i) = cutBox a b lo hi ∩ {v | a i < v i}ᶜ := by
  ext v
  simp only [mem_cutBox, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨⟨h₁, h₂.trans (update_le_self_iff.2 (hab i))⟩, h₃, fun k hk => ?_⟩,
      by simpa using h₂ i⟩
    rcases eq_or_ne k i with rfl | hki
    · exact lt_of_le_of_lt (by simpa using h₂ k) (hlt hk)
    · simpa [hki] using h₄ k ⟨hki, hk⟩
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
    exact ⟨⟨h₁, le_update_iff.2 ⟨h₅, fun k _ => h₂ k⟩⟩, h₃,
      fun k hk => by simpa [hk.1] using h₄ k hk.2⟩

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

omit [TopologicalSpace G] in
/-- An open set cuts a part into its points inside and its points outside. -/
theorem isCut_of_isOpen {O U C : SubMulAction G X} {W : Set X} (hW : IsOpen W)
    (hO : (O : Set X) = (U : Set X) ∩ W) (hC : (C : Set X) = (U : Set X) ∩ Wᶜ) :
    IsCut O U C where
  left_subset := hO ▸ inter_subset_left
  right_subset := hC ▸ inter_subset_left
  cover x hx := (em (x ∈ W)).imp (fun h => hO ▸ ⟨hx, h⟩) fun h => hC ▸ ⟨hx, h⟩
  disjoint := by
    rw [hO, hC]
    exact Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
  isOpenEmbedding := IsOpenEmbedding.inclusion _ <| by
    rw [hO, show (Subtype.val ⁻¹' ((U : Set X) ∩ W) : Set (U : Set X)) = Subtype.val ⁻¹' W from
      Set.ext fun x => and_iff_right x.2]
    exact hW.preimage continuous_subtype_val
  isClosedEmbedding := IsClosedEmbedding.inclusion _ <| by
    rw [hC, show (Subtype.val ⁻¹' ((U : Set X) ∩ Wᶜ) : Set (U : Set X)) = Subtype.val ⁻¹' Wᶜ from
      Set.ext fun x => and_iff_right x.2]
    exact hW.isClosed_compl.preimage continuous_subtype_val

omit [DecidableEq ι] [TopologicalSpace G] [TopologicalSpace X] in
/-- The points of the part over a set of coordinates. -/
theorem coe_coordPart (c : X → ι → ℝ) (hG : ∀ (g : G) x, c (g • x) = c x) (s : Set (ι → ℝ)) :
    (coordPart c hG s : Set X) = c ⁻¹' s :=
  rfl

omit [DecidableEq ι] [TopologicalSpace G] [TopologicalSpace X] in
/-- The points of the part over a box. -/
theorem coe_boxSet (c : X → ι → ℝ) (hG : ∀ (g : G) x, c (g • x) = c x) (a b : ι → ℝ) :
    (boxSet hG a b : Set X) = c ⁻¹' Icc a b :=
  rfl

variable [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G]
  {τ : CompactOperatorBundle G X H P}

/-- A part with no point has no groups. -/
theorem partK_eq_zero_of_forall_not_mem {S : SubMulAction G X} (h : ∀ x, x ∉ S) {j : ℕ}
    (x : τ.PartK S j) : x = 0 :=
  (AlgAction.k0Map_eq_id (f := NonUnitalAlgHom.id ℂ _) (fun _ _ => rfl) (fun _ => rfl) x).symm.trans
    (AlgAction.k0Map_eq_zero (f := NonUnitalAlgHom.id ℂ _) (fun _ _ => rfl)
      (fun _ => ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun p => absurd p.2 (h _)) x)

section Cut

variable [T2Space X] {O U C : SubMulAction G X} [LocallyCompactSpace U] (hc : IsCut O U C)

include hc

/-- **The boundary is bijective when the whole vanishes.** -/
theorem IsCut.bijective_boundary_of_eq_zero (hU : ∀ i (x : τ.PartK U i), x = 0) (j : ℕ) :
    Bijective (hc.boundary (τ := τ) j) :=
  ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
      obtain ⟨y, rfl⟩ := (hc.exact_pull_boundary (τ := τ) j z).1 hz
      rw [hU (j + 1) y, map_zero],
    fun z => (hc.exact_boundary_push (τ := τ) j z).1 (hU j _)⟩

/-- Extension by zero is bijective when the closed part vanishes. -/
theorem IsCut.bijective_push_of_eq_zero (hC : ∀ i (x : τ.PartK C i), x = 0) (j : ℕ) :
    Bijective (hc.push (τ := τ) j) :=
  ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
      obtain ⟨y, rfl⟩ := (hc.exact_boundary_push (τ := τ) j z).1 hz
      rw [hC (j + 1) y, map_zero],
    fun z => (hc.exact_push_pull (τ := τ) j z).1 (hC j _)⟩

/-- The open part vanishes when restriction to the closed part is bijective. -/
theorem IsCut.eq_zero_of_bijective_pull (h : ∀ i, Bijective (hc.pull (τ := τ) i)) {j : ℕ}
    (x : τ.PartK O j) : x = 0 := by
  have hx : hc.push j x = 0 := (h j).1 ((hc.pull_push j x).trans (map_zero _).symm)
  obtain ⟨y, rfl⟩ := (hc.exact_boundary_push (τ := τ) j x).1 hx
  obtain ⟨z, rfl⟩ := (h (j + 1)).2 y
  exact (hc.exact_pull_boundary (τ := τ) j _).2 ⟨z, rfl⟩

/-- The open part vanishes when the whole and the closed part do. -/
theorem IsCut.eq_zero_left (hU : ∀ i (x : τ.PartK U i), x = 0)
    (hC : ∀ i (x : τ.PartK C i), x = 0) {j : ℕ} (x : τ.PartK O j) : x = 0 :=
  (hc.bijective_push_of_eq_zero hC j).1 ((hU j _).trans (map_zero _).symm)

end Cut

section Boxes

variable [T2Space G] [T2Space X] [LocallyCompactSpace X] [Fintype ι] {c : X → ι → ℝ}
  (τ) (hG : ∀ (g : G) x, c (g • x) = c x) (hc : IsEmbedding c) {a₀ b₀ : ι → ℝ}
  (hrange : Icc a₀ b₀ ⊆ range c)

omit [DecidableEq ι] [Fintype ι] [TopologicalSpace G] [ContinuousSMul G X] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [T2Space X] in
include hc in
/-- The part over a box without some facets is locally compact. -/
theorem locallyCompactSpace_cutBox (a b : ι → ℝ) (lo hi : Finset ι) :
    LocallyCompactSpace (coordPart c hG (cutBox a b lo hi)) :=
  ((isLocallyClosed_cutBox a b lo hi).preimage hc.continuous).locallyCompactSpace

include hc hrange

/-- Restriction from a box to a face is bijective. -/
theorem bijective_pull_boxSet {a b a' b' : ι → ℝ} (h₁ : a₀ ≤ a) (h₃ : b ≤ b₀) (g₁ : a ≤ a')
    (g₂ : a' ≤ b') (g₃ : b' ≤ b) {O : SubMulAction G X}
    (hcut : IsCut O (boxSet hG a b) (boxSet hG a' b')) (j : ℕ) :
    Bijective (hcut.pull (τ := τ) j) := by
  have hU := τ.isPointwise_boxRestriction hG hc hrange h₁ (g₁.trans (g₂.trans g₃)) h₃ j a' g₁
    (g₂.trans g₃)
  have hC := τ.isPointwise_boxRestriction hG hc hrange (h₁.trans g₁) g₂ (g₃.trans h₃) j a' le_rfl g₂
  have he : ∀ x, hcut.pull (τ := τ) j x = (τ.boxRestriction hG hc.continuous).res g₁ g₃ x :=
    fun x => rfl
  refine (Bijective.of_comp_iff' hC _).1 ?_
  refine (congrArg Bijective (funext fun x => ?_)).mpr hU
  exact (congrArg _ (he x)).trans
    ((τ.boxRestriction hG hc.continuous).res_res g₁ g₃ le_rfl g₂ x)

/-- A box without one upper facet has no groups. -/
theorem cutBox_singleton_hi_eq_zero {a b : ι → ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀)
    (i : ι) {j : ℕ} (x : τ.PartK (coordPart c hG (cutBox a b ∅ {i})) j) : x = 0 := by
  have hcut : IsCut (coordPart c hG (cutBox a b ∅ {i})) (boxSet hG a b)
      (boxSet hG (update a i (b i)) b) := by
    refine isCut_of_isOpen (W := {x | c x i < b i})
      (isOpen_lt ((continuous_apply i).comp hc.continuous) continuous_const) ?_ ?_
    · ext x
      simp [coe_coordPart, coe_boxSet, cutBox]
    · ext x
      simp only [coe_boxSet, mem_preimage, mem_Icc, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨g₁, g₂⟩
        exact ⟨⟨(le_update_self_iff.2 (h₂ i)).trans g₁, g₂⟩, by simpa using g₁ i⟩
      · rintro ⟨⟨g₁, g₂⟩, g₃⟩
        exact ⟨update_le_iff.2 ⟨g₃, fun k _ => g₁ k⟩, g₂⟩
  have : LocallyCompactSpace (boxSet hG a b) :=
    (isClosed_boxSet hG hc.continuous a b).locallyCompactSpace
  exact hcut.eq_zero_of_bijective_pull (τ.bijective_pull_boxSet hG hc hrange h₁ h₃
    (le_update_self_iff.2 (h₂ i)) (update_le_iff.2 ⟨le_rfl, fun k _ => h₂ k⟩) le_rfl hcut) x

/-- A box without one lower facet has no groups. -/
theorem cutBox_singleton_lo_eq_zero {a b : ι → ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀)
    (i : ι) {j : ℕ} (x : τ.PartK (coordPart c hG (cutBox a b {i} ∅)) j) : x = 0 := by
  have hcut : IsCut (coordPart c hG (cutBox a b {i} ∅)) (boxSet hG a b)
      (boxSet hG a (update b i (a i))) := by
    refine isCut_of_isOpen (W := {x | a i < c x i})
      (isOpen_lt continuous_const ((continuous_apply i).comp hc.continuous)) ?_ ?_
    · ext x
      simp [coe_coordPart, coe_boxSet, cutBox]
    · ext x
      simp only [coe_boxSet, mem_preimage, mem_Icc, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨g₁, g₂⟩
        exact ⟨⟨g₁, g₂.trans (update_le_self_iff.2 (h₂ i))⟩, by simpa using g₂ i⟩
      · rintro ⟨⟨g₁, g₂⟩, g₃⟩
        exact ⟨g₁, le_update_iff.2 ⟨g₃, fun k _ => g₂ k⟩⟩
  have : LocallyCompactSpace (boxSet hG a b) :=
    (isClosed_boxSet hG hc.continuous a b).locallyCompactSpace
  exact hcut.eq_zero_of_bijective_pull (τ.bijective_pull_boxSet hG hc hrange h₁ h₃
    le_rfl (le_update_iff.2 ⟨le_rfl, fun k _ => h₂ k⟩) (update_le_self_iff.2 (h₂ i)) hcut) x

/-- **A box that keeps exactly one end in one coordinate has no groups**, whatever other facets
are removed. -/
theorem cutBox_eq_zero {a b : ι → ℝ} {lo hi : Finset ι} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀)
    {i : ι} (hi' : Xor (i ∈ lo) (i ∈ hi)) {j : ℕ}
    (x : τ.PartK (coordPart c hG (cutBox a b lo hi)) j) : x = 0 := by
  suffices H : ∀ n, ∀ (a b : ι → ℝ) (lo hi : Finset ι), lo.card + hi.card = n → a₀ ≤ a → a ≤ b →
      b ≤ b₀ → Xor (i ∈ lo) (i ∈ hi) → ∀ j (x : τ.PartK (coordPart c hG (cutBox a b lo hi)) j),
      x = 0 from H _ a b lo hi rfl h₁ h₂ h₃ hi' j x
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro a b lo hi hn h₁ h₂ h₃ hi' j x
  by_cases hk : ∃ k ∈ lo, k ≠ i
  · obtain ⟨k, hk, hki⟩ := hk
    by_cases hlt : k ∈ hi → a k < b k
    swap
    · push Not at hlt
      exact partK_eq_zero_of_forall_not_mem (fun z hz => absurd
        (((mem_cutBox.1 hz).2.1 k hk).trans_le ((mem_cutBox.1 hz).1.2 k)) (not_lt.2 hlt.2)) x
    have hs := Finset.card_erase_lt_of_mem hk
    have hh := hi.card_erase_le (a := k)
    have := locallyCompactSpace_cutBox hG hc a b (lo.erase k) hi
    have hO : cutBox a b lo hi = cutBox a b (lo.erase k) hi ∩ {v | a k < v k} := by
      ext v
      simp only [mem_cutBox, mem_inter_iff, mem_ofPred_eq, Finset.mem_erase]
      refine ⟨fun h => ⟨⟨h.1, fun l hl => h.2.1 l hl.2, h.2.2⟩, h.2.1 k hk⟩,
        fun h => ⟨h.1.1, fun l hl => ?_, h.1.2.2⟩⟩
      rcases eq_or_ne l k with rfl | hlk
      · exact h.2
      · exact h.1.2.1 l ⟨hlk, hl⟩
    have hC := cutBox_update_hi (lo := lo.erase k) h₂ hlt
    have hcut : IsCut (coordPart c hG (cutBox a b lo hi))
        (coordPart c hG (cutBox a b (lo.erase k) hi))
        (coordPart c hG (cutBox a (update b k (a k)) (lo.erase k) (hi.erase k))) := by
      refine isCut_of_isOpen (W := c ⁻¹' {v | a k < v k}) ((isOpen_lt continuous_const
        (continuous_apply k)).preimage hc.continuous) ?_ ?_
      · rw [coe_coordPart, coe_coordPart]
        rw [hO, preimage_inter]
      · rw [coe_coordPart, coe_coordPart]
        rw [hC, preimage_inter, preimage_compl]
    refine hcut.eq_zero_left (fun l => ih _ (by omega) a b _ hi rfl h₁ h₂ h₃ ?_ l)
      (fun l => ih _ (by omega) a _ _ _ rfl h₁ (le_update_iff.2 ⟨le_rfl, fun l _ => h₂ l⟩)
        ((update_le_self_iff.2 (h₂ k)).trans h₃) ?_ l) x <;>
    simpa [Finset.mem_erase, Ne.symm hki] using hi'
  by_cases hk' : ∃ k ∈ hi, k ≠ i
  · obtain ⟨k, hk', hki⟩ := hk'
    have hklo : k ∉ lo := fun h => hk ⟨k, h, hki⟩
    have hs := Finset.card_erase_lt_of_mem hk'
    have := locallyCompactSpace_cutBox hG hc a b lo (hi.erase k)
    have hO : cutBox a b lo hi = cutBox a b lo (hi.erase k) ∩ {v | v k < b k} := by
      ext v
      simp only [mem_cutBox, mem_inter_iff, mem_ofPred_eq, Finset.mem_erase]
      refine ⟨fun h => ⟨⟨h.1, h.2.1, fun l hl => h.2.2 l hl.2⟩, h.2.2 k hk'⟩,
        fun h => ⟨h.1.1, h.1.2.1, fun l hl => ?_⟩⟩
      rcases eq_or_ne l k with rfl | hlk
      · exact h.2
      · exact h.1.2.2 l ⟨hlk, hl⟩
    have hC : cutBox (update a k (b k)) b lo (hi.erase k) =
        cutBox a b lo (hi.erase k) ∩ {v | v k < b k}ᶜ := by
      ext v
      simp only [mem_cutBox, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨⟨g₁, g₂⟩, g₃, g₄⟩
        exact ⟨⟨⟨(le_update_self_iff.2 (h₂ k)).trans g₁, g₂⟩, fun l hl => by
          simpa [ne_of_mem_of_not_mem hl hklo] using g₃ l hl, g₄⟩, by simpa using g₁ k⟩
      · rintro ⟨⟨⟨g₁, g₂⟩, g₃, g₄⟩, g₅⟩
        exact ⟨⟨update_le_iff.2 ⟨g₅, fun l _ => g₁ l⟩, g₂⟩, fun l hl => by
          simpa [ne_of_mem_of_not_mem hl hklo] using g₃ l hl, g₄⟩
    have hcut : IsCut (coordPart c hG (cutBox a b lo hi))
        (coordPart c hG (cutBox a b lo (hi.erase k)))
        (coordPart c hG (cutBox (update a k (b k)) b lo (hi.erase k))) := by
      refine isCut_of_isOpen (W := c ⁻¹' {v | v k < b k}) ((isOpen_lt (continuous_apply k)
        continuous_const).preimage hc.continuous) ?_ ?_
      · rw [coe_coordPart, coe_coordPart]
        rw [hO, preimage_inter]
      · rw [coe_coordPart, coe_coordPart]
        rw [hC, preimage_inter, preimage_compl]
    refine hcut.eq_zero_left (fun l => ih _ (by omega) a b lo _ rfl h₁ h₂ h₃ ?_ l)
      (fun l => ih _ (by omega) _ b lo _ rfl (h₁.trans (le_update_self_iff.2 (h₂ k)))
        (update_le_iff.2 ⟨le_rfl, fun l _ => h₂ l⟩) h₃ ?_ l) x <;>
    simpa [Finset.mem_erase, Ne.symm hki] using hi'
  push Not at hk hk'
  rcases hi' with ⟨hl, hh⟩ | ⟨hh, hl⟩
  · obtain rfl : lo = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hl, hk⟩
    obtain rfl : hi = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => hh (hk' l hl ▸ hl)
    exact τ.cutBox_singleton_lo_eq_zero hG hc hrange h₁ h₂ h₃ i x
  · obtain rfl : hi = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hh, hk'⟩
    obtain rfl : lo = ∅ := Finset.eq_empty_of_forall_notMem fun l hl' => hl (hk l hl' ▸ hl')
    exact τ.cutBox_singleton_hi_eq_zero hG hc hrange h₁ h₂ h₃ i x

end Boxes

section HalfSpace

variable [T2Space G] [T2Space X] [Fintype ι] {c : X → ι → ℝ}

/-- **The suspended groups over a closed half space vanish.** -/
theorem suspended_eq_zero_of_halfSpace (τ : CompactOperatorBundle G X H P)
    (hG : ∀ (g : G) x, c (g • x) = c x) (hc : IsEmbedding c) {k : ι}
    (hrange : range c = {v | 0 ≤ v k}) {j : ℕ}
    (x : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) : x = 0 := by
  have hcl : IsClosedEmbedding c :=
    ⟨hc, hrange ▸ isClosed_le continuous_const (continuous_apply k)⟩
  have : LocallyCompactSpace X := hcl.locallyCompactSpace
  let T : SubMulAction G X := coordPart c hG univ
  have : LocallyCompactSpace T := (isClosed_univ.preimage hc.continuous).locallyCompactSpace
  let b : ℕ → ι → ℝ := fun n _ => n + 1
  let a : ℕ → ι → ℝ := fun n l => if l = k then 0 else -(n + 1 : ℝ)
  have ha : ∀ n, a n k = 0 := fun n => if_pos rfl
  have ha' : ∀ n l, l ≠ k → a n l = -(n + 1 : ℝ) := fun n l hl => if_neg hl
  let W : ℕ → Set (ι → ℝ) := fun n => {v | (∀ l, l ≠ k → -(n + 1 : ℝ) < v l) ∧ ∀ l, v l < n + 1}
  have hW : ∀ n, IsOpen (W n) := fun n => by
    rw [show W n = (⋂ l, ⋂ _ : l ≠ k, (fun v => v l) ⁻¹' Ioi (-(n + 1 : ℝ))) ∩
        ⋂ l, (fun v => v l) ⁻¹' Iio (n + 1 : ℝ) from Set.ext fun v => by simp [W]]
    exact (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_Ioi.preimage (continuous_apply l)).inter
        (isOpen_iInter_of_finite fun l => isOpen_Iio.preimage (continuous_apply l))
  have hpos : ∀ z, 0 ≤ c z k := fun z => hrange.subset ⟨z, rfl⟩
  have hmem : ∀ n z, c z ∈ cutBox (a n) (b n) (Finset.univ.erase k) Finset.univ ↔ c z ∈ W n := by
    intro n z
    simp only [mem_cutBox, Finset.mem_erase, Finset.mem_univ, and_true, forall_const, W,
      mem_ofPred_eq]
    refine ⟨fun h => ⟨fun l hl => ha' n l hl ▸ h.2.1 l hl, h.2.2⟩, fun h =>
      ⟨⟨fun l => ?_, fun l => (h.2 l).le⟩, fun l hl => (ha' n l hl).symm ▸ h.1 l hl, h.2⟩⟩
    rcases eq_or_ne l k with rfl | hl
    · exact ha n ▸ hpos z
    · exact ha' n l hl ▸ (h.1 l hl).le
  have hT : ∀ y : τ.PartK T j, y = 0 := by
    refine eq_zero_of_exhaustion
      (fun n => coordPart c hG (cutBox (a n) (b n) (Finset.univ.erase k) Finset.univ))
      (fun n z _ => mem_univ (c z)) (fun n => IsOpenEmbedding.inclusion _ ?_)
      (fun {m n} hmn z hz => ?_) (fun z _ => ?_) (fun n => ?_)
    · rw [show (Subtype.val ⁻¹' (coordPart c hG
          (cutBox (a n) (b n) (Finset.univ.erase k) Finset.univ) : Set X) : Set (T : Set X)) =
          Subtype.val ⁻¹' (c ⁻¹' W n) from Set.ext fun z => hmem n z.1]
      exact ((hW n).preimage hc.continuous).preimage continuous_subtype_val
    · have hc' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
      obtain ⟨h₁, h₂⟩ := (hmem m z).1 hz
      exact (hmem n z).2 ⟨fun l hl => (h₁ l hl).trans_le' (by linarith),
        fun l => (h₂ l).trans_le (by linarith)⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖c z‖
      have hl : ∀ l, |c z l| < n + 1 := fun l =>
        lt_of_le_of_lt (norm_le_pi_norm (c z) l) (by linarith)
      exact ⟨n, (hmem n z).2 ⟨fun l _ => (abs_lt.1 (hl l)).1, fun l => (abs_lt.1 (hl l)).2⟩⟩
    · have hab : a n ≤ b n := fun l => by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        simp only [a, b]
        split_ifs <;> linarith
      exact fun y => τ.cutBox_eq_zero hG hc
        (fun v hv => hrange.symm ▸ (ha n ▸ hv.1 k : 0 ≤ v k)) le_rfl hab le_rfl
        (Or.inr ⟨Finset.mem_univ k, Finset.notMem_erase k _⟩) y
  have hbm := τ.isBundleMap_restrict T
  have he : IsOpenEmbedding ((↑) : T → X) :=
    IsOpen.isOpenEmbedding_subtypeVal (isOpen_univ.preimage hc.continuous)
  have hp : IsProperMap ((↑) : T → X) :=
    (IsClosed.isClosedEmbedding_subtypeVal (isClosed_univ.preimage hc.continuous)).isProperMap
  refine ((AlgAction.k0Map_eq_id _ (fun φ => ?_) x).symm.trans
    (AlgAction.k0Map_k0Map ((hbm.isEquivariant_pullback hp).mapValues (hbm.continuous_pullback hp))
      ((hbm.isEquivariant_extend he).mapValues (hbm.continuous_extend he)) x).symm).trans ?_
  · refine ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun q => ?_
    obtain ⟨p, rfl⟩ := hbm.exists_map_eq (q := q) ⟨⟨τ.proj q, mem_univ _⟩, rfl⟩
    exact hbm.extend_apply_map he _ p
  · exact (congrArg _ (hT _)).trans (map_zero _)

end HalfSpace

section Excision

variable [T2Space G] [T2Space X] [Fintype ι]

omit [T2Space G] in
/-- Extension by zero through an open part in between. -/
theorem IsPushBijective.trans {A B C : SubMulAction G X} (hAB : (A : Set X) ⊆ B)
    (hBC : (B : Set X) ⊆ C) (hA : IsOpen (A : Set X)) (hB : IsOpen (B : Set X))
    (h₁ : τ.IsPushBijective A B) (h₂ : τ.IsPushBijective B C) : τ.IsPushBijective A C :=
  fun j h ho => by
  convert (h₂ j hBC (IsOpenEmbedding.inclusion hBC (hB.preimage continuous_subtype_val))).comp
    (h₁ j hAB (IsOpenEmbedding.inclusion hAB (hA.preimage continuous_subtype_val))) using 1
  exact funext fun x => (pushK_inclusion_pushK hAB hBC hA hB j x).symm

omit [DecidableEq ι] in
/-- The open boxes. -/
theorem mem_cutBox_univ {a b v : ι → ℝ} :
    v ∈ cutBox a b Finset.univ Finset.univ ↔ ∀ l, a l < v l ∧ v l < b l :=
  ⟨fun h l => ⟨h.2.1 l (Finset.mem_univ l), h.2.2 l (Finset.mem_univ l)⟩,
    fun h => ⟨⟨fun l => (h l).1.le, fun l => (h l).2.le⟩, fun l _ => (h l).1, fun l _ => (h l).2⟩⟩

omit [DecidableEq ι] in
/-- Open boxes are open. -/
theorem isOpen_cutBox_univ (a b : ι → ℝ) : IsOpen (cutBox a b Finset.univ Finset.univ) := by
  classical
  rw [show cutBox a b Finset.univ Finset.univ = ⋂ l, (fun v => v l) ⁻¹' Ioo (a l) (b l) from
    Set.ext fun v => by simp [mem_cutBox_univ]]
  exact isOpen_iInter_of_finite fun l => isOpen_Ioo.preimage (continuous_apply l)

variable [LocallyCompactSpace X] {c : X → ι → ℝ} (hG : ∀ (g : G) x, c (g • x) = c x)
  (hc : IsEmbedding c) {a₀ b₀ : ι → ℝ} (hrange : Icc a₀ b₀ ⊆ range c) {a b : ι → ℝ} {i : ι} {t : ℝ}

include hc hrange

/-- An open box may be enlarged at an upper side. -/
theorem isPushBijective_cutBox_update_hi (τ : CompactOperatorBundle G X H P) (h₁ : a₀ ≤ a)
    (h₂ : a ≤ b) (h₃ : b ≤ b₀) (hat : a i < t) (htb : t ≤ b i) :
    τ.IsPushBijective (coordPart c hG (cutBox a (update b i t) Finset.univ Finset.univ))
      (coordPart c hG (cutBox a b Finset.univ Finset.univ)) := by
  intro j h ho
  have := locallyCompactSpace_cutBox hG hc a b Finset.univ Finset.univ
  have hcut : IsCut (coordPart c hG (cutBox a (update b i t) Finset.univ Finset.univ))
      (coordPart c hG (cutBox a b Finset.univ Finset.univ))
      (coordPart c hG (cutBox (update a i t) b (Finset.univ.erase i) Finset.univ)) := by
    refine isCut_of_isOpen (W := c ⁻¹' {v | v i < t}) ((isOpen_lt (continuous_apply i)
      continuous_const).preimage hc.continuous) ?_ ?_
    · rw [coe_coordPart, coe_coordPart, ← preimage_inter]
      refine congrArg (c ⁻¹' ·) (Set.ext fun v => ?_)
      simp only [mem_cutBox_univ, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun h => ⟨fun l => ⟨(h l).1, (h l).2.trans_le (update_le_self_iff.2 htb l)⟩,
        by simpa using (h i).2⟩, fun h l => ⟨(h.1 l).1, ?_⟩⟩
      rcases eq_or_ne l i with rfl | hli
      · simpa using h.2
      · simpa [hli] using (h.1 l).2
    · rw [coe_coordPart, coe_coordPart, ← preimage_compl, ← preimage_inter]
      refine congrArg (c ⁻¹' ·) (Set.ext fun v => ?_)
      simp only [mem_cutBox_univ, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt]
      constructor
      · intro hv
        have gi : t ≤ v i := by simpa using (mem_cutBox.1 hv).1.1 i
        refine ⟨fun l => ⟨?_, (mem_cutBox.1 hv).2.2 l (Finset.mem_univ l)⟩, gi⟩
        rcases eq_or_ne l i with rfl | hli
        · exact hat.trans_le gi
        · simpa [hli] using
            (mem_cutBox.1 hv).2.1 l (Finset.mem_erase.2 ⟨hli, Finset.mem_univ l⟩)
      · rintro ⟨g, gi⟩
        exact ⟨⟨update_le_iff.2 ⟨gi, fun l _ => (g l).1.le⟩, fun l => (g l).2.le⟩,
          fun l hl => by simpa [(Finset.mem_erase.1 hl).1] using (g l).1, fun l _ => (g l).2⟩
  exact hcut.bijective_push_of_eq_zero (fun l y => τ.cutBox_eq_zero hG hc hrange
    (h₁.trans (le_update_self_iff.2 hat.le)) (update_le_iff.2 ⟨htb, fun k _ => h₂ k⟩) h₃
    (Or.inr ⟨Finset.mem_univ i, Finset.notMem_erase i _⟩) y) j

/-- An open box may be enlarged at a lower side. -/
theorem isPushBijective_cutBox_update_lo (τ : CompactOperatorBundle G X H P) (h₁ : a₀ ≤ a)
    (h₂ : a ≤ b) (h₃ : b ≤ b₀) (hat : a i ≤ t) (htb : t < b i) :
    τ.IsPushBijective (coordPart c hG (cutBox (update a i t) b Finset.univ Finset.univ))
      (coordPart c hG (cutBox a b Finset.univ Finset.univ)) := by
  intro j h ho
  have := locallyCompactSpace_cutBox hG hc a b Finset.univ Finset.univ
  have hcut : IsCut (coordPart c hG (cutBox (update a i t) b Finset.univ Finset.univ))
      (coordPart c hG (cutBox a b Finset.univ Finset.univ))
      (coordPart c hG (cutBox a (update b i t) Finset.univ (Finset.univ.erase i))) := by
    refine isCut_of_isOpen (W := c ⁻¹' {v | t < v i}) ((isOpen_lt continuous_const
      (continuous_apply i)).preimage hc.continuous) ?_ ?_
    · rw [coe_coordPart, coe_coordPart, ← preimage_inter]
      refine congrArg (c ⁻¹' ·) (Set.ext fun v => ?_)
      simp only [mem_cutBox_univ, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun h => ⟨fun l => ⟨(le_update_self_iff.2 hat l).trans_lt (h l).1, (h l).2⟩,
        by simpa using (h i).1⟩, fun h l => ⟨?_, (h.1 l).2⟩⟩
      rcases eq_or_ne l i with rfl | hli
      · simpa using h.2
      · simpa [hli] using (h.1 l).1
    · rw [coe_coordPart, coe_coordPart, ← preimage_compl, ← preimage_inter]
      refine congrArg (c ⁻¹' ·) (Set.ext fun v => ?_)
      simp only [mem_cutBox_univ, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt]
      constructor
      · intro hv
        have gi : v i ≤ t := by simpa using (mem_cutBox.1 hv).1.2 i
        refine ⟨fun l => ⟨(mem_cutBox.1 hv).2.1 l (Finset.mem_univ l), ?_⟩, gi⟩
        rcases eq_or_ne l i with rfl | hli
        · exact gi.trans_lt htb
        · simpa [hli] using
            (mem_cutBox.1 hv).2.2 l (Finset.mem_erase.2 ⟨hli, Finset.mem_univ l⟩)
      · rintro ⟨g, gi⟩
        exact ⟨⟨fun l => (g l).1.le, le_update_iff.2 ⟨gi, fun l _ => (g l).2.le⟩⟩,
          fun l _ => (g l).1, fun l hl => by simpa [(Finset.mem_erase.1 hl).1] using (g l).2⟩
  exact hcut.bijective_push_of_eq_zero (fun l y => τ.cutBox_eq_zero hG hc hrange
    h₁ (le_update_iff.2 ⟨hat, fun k _ => h₂ k⟩) ((update_le_self_iff.2 htb.le).trans h₃)
    (Or.inl ⟨Finset.mem_univ i, Finset.notMem_erase i _⟩) y) j

omit [LocallyCompactSpace X] hc hrange in
/-- **Extension by zero between nested centred cubes is bijective** in every system of invariant
coordinates. -/
theorem hasCubeExcision (τ : CompactOperatorBundle G X H P) : τ.HasCubeExcision (ι := ι) := by
  intro c hG r R hr hrR
  have : LocallyCompactSpace X := c.isClosedEmbedding.locallyCompactSpace
  -- the cubes enlarged on the sides in `s`
  let w : Finset ι → ι → ℝ := fun s l => if l ∈ s then R else r
  let Q : Finset ι → Finset ι → SubMulAction G X := fun p q =>
    coordPart c hG (cutBox (fun l => -w q l) (w p) Finset.univ Finset.univ)
  have hw : ∀ s l, 0 < w s l ∧ w s l ≤ R := fun s l => by
    simp only [w]
    split_ifs
    · exact ⟨hr.trans_le hrR, le_rfl⟩
    · exact ⟨hr, hrR⟩
  have hw' : ∀ {i : ι} {s : Finset ι} (l : ι), w s l ≤ w (insert i s) l := fun {i s} l => by
    simp only [w]
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, absurd (Finset.mem_insert_of_mem h₁) h₂, hrR, le_rfl]
  have hins : ∀ {i : ι} {s : Finset ι}, i ∉ s → update (w (insert i s)) i r = w s := fun {i s} hi =>
    funext fun l => by rcases eq_or_ne l i with rfl | hli <;> simp [w, *]
  have hins' : ∀ {i : ι} {s : Finset ι}, i ∉ s →
      update (fun l => -w (insert i s) l) i (-r) = fun l => -w s l := fun {i s} hi =>
    funext fun l => by rcases eq_or_ne l i with rfl | hli <;> simp [w, *]
  have hopen : ∀ p q, IsOpen (Q p q : Set X) := fun p q =>
    (isOpen_cutBox_univ _ _).preimage c.continuous
  have hab : ∀ p q, (fun l => -w q l) ≤ w p := fun p q l =>
    (neg_nonpos.2 (hw q l).1.le).trans (hw p l).1.le
  have hrange : Icc (fun _ : ι => -R) (fun _ => R) ⊆ range c := fun v _ => c.surjective v
  have hlo : ∀ q, (fun _ : ι => -R) ≤ fun l => -w q l := fun q l => neg_le_neg (hw q l).2
  have key : ∀ s : Finset ι, τ.IsPushBijective (Q ∅ ∅) (Q s s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun j h ho => τ.isBundleMap_id.bijective_pushK h ho (fun y => ⟨⟨y.1, y.2⟩, rfl⟩) j
    | insert i s hi ih =>
      have hwe : ∀ l, w ∅ l ≤ w s l := fun l => by
        simp only [w, Finset.notMem_empty, if_false]
        split_ifs <;> linarith
      have sub : ∀ {p p' q q' : Finset ι}, (∀ l, w p l ≤ w p' l) → (∀ l, w q l ≤ w q' l) →
          (Q p q : Set X) ⊆ Q p' q' := fun {p p' q q'} hp hq x hx => by
        refine mem_cutBox_univ.2 fun l => ?_
        obtain ⟨g₁, g₂⟩ := mem_cutBox_univ.1 hx l
        exact ⟨(neg_le_neg (hq l)).trans_lt g₁, g₂.trans_le (hp l)⟩
      refine IsPushBijective.trans (sub hwe hwe) (sub hw' hw') (hopen _ _) (hopen s s) ih
        (IsPushBijective.trans (sub hw' fun _ => le_rfl) (sub (fun _ => le_rfl) hw')
          (hopen _ _) (hopen (insert i s) s) ?_ ?_)
      · have h := isPushBijective_cutBox_update_hi hG c.isEmbedding hrange τ (i := i) (t := r)
          (hlo s) (hab (insert i s) s) (fun l => (hw _ l).2)
          ((neg_lt_zero.2 (hw s i).1).trans hr) (by simp [w, hrR])
        rwa [hins hi] at h
      · have h := isPushBijective_cutBox_update_lo hG c.isEmbedding hrange τ (i := i) (t := -r)
          (hlo (insert i s)) (hab (insert i s) (insert i s)) (fun l => (hw _ l).2)
          (by simp [w, hrR]) ((neg_lt_zero.2 hr).trans (hw _ i).1)
        rwa [hins' hi] at h
  have e : ∀ {u : ℝ} {s : Finset ι}, 0 < u → (∀ l, w s l = u) →
      coordPart c hG (ball 0 u) = Q s s := fun {u s} hu hs => SetLike.ext fun x => by
    rw [mem_coordPart, mem_coordPart, mem_cutBox_univ, mem_ball_zero_iff, pi_norm_lt_iff hu]
    simp [hs, abs_lt]
  rw [e hr (s := ∅) (fun l => by simp [w]),
    e (hr.trans_le hrR) (s := Finset.univ) (fun l => by simp [w])]
  exact key Finset.univ

end Excision

end CompactOperatorBundle

end KTheory
