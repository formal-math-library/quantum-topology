/-
Spaces with necks, cut along the levels of functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks
import Mathlib.Topology.Compactness.Compact

/-!
# Necks and levels of functions

If a space is cut along the middle of a neck, then the time on the neck is a function on the whole
space: it is constant on the rest of each part.  Conversely the levels of a function cut a space.

## Main results

* `FurtherProofs.InstantonKnot.Join.isCut_of_level`: cutting along a level.
* `FurtherProofs.InstantonKnot.Join.IsCut.exists_level`: **the time on a neck**.
-/

open Set Filter Function
open scoped Topology

namespace FurtherProofs.InstantonKnot.Join

/-- A space is cut along the level `r` of a function, if this is the time on the necks, up to a
factor. -/
theorem isCut_of_level {M η η' : Type*} [TopologicalSpace M] [IsEmpty η'] {Z : η → Type*}
    {Z' : η' → Type*} [∀ k, TopologicalSpace (Z k)] [∀ k, TopologicalSpace (Z' k)]
    {c : ∀ k, OpenPartialHomeomorph (ℝ × Z k) M} (c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M)
    (hc : ∀ k, (c k).source = Ioo (-1) 1 ×ˢ univ) {f : M → ℝ} (hf : Continuous f) {r ε : ℝ}
    (hε : 0 < ε) (h : ∀ k, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, f (c k (t, y)) = r + ε * t)
    (hr : ∀ x, f x = r → ∃ k, x ∈ (c k).target) : IsCut c c' {x | f x < r} {x | r < f x} where
  isOpen_left := isOpen_lt hf continuous_const
  isOpen_right := isOpen_lt continuous_const hf
  disjoint := disjoint_left.2 fun x hx hx' => lt_asymm (show f x < r from hx) hx'
  compl_eq := by
    rw [iUnion_of_empty fun k => range fun y => c' k (0, y), union_empty]
    ext x
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_iUnion, mem_range, not_or, not_lt]
    constructor
    · intro hx
      have hx := le_antisymm hx.2 hx.1
      obtain ⟨k, hk⟩ := hr x hx
      have h1 := (hc k).le ((c k).map_target hk)
      have h2 := h k _ h1.1 ((c k).symm x).2
      rw [show (((c k).symm x).1, ((c k).symm x).2) = (c k).symm x from rfl,
        (c k).right_inv hk, hx, left_eq_add, mul_eq_zero, or_iff_right hε.ne'] at h2
      refine ⟨k, ((c k).symm x).2, ?_⟩
      rw [← h2]
      exact (c k).right_inv hk
    · rintro ⟨k, y, rfl⟩
      rw [h k 0 (by norm_num), mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
  source_eq := hc
  source_eq' := isEmptyElim
  mem_left k t y h0 h1 := by
    rw [mem_ofPred_eq, h k t ⟨h0, h1.trans one_pos⟩, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hε h1
  mem_right k t y h0 h1 := by
    rw [mem_ofPred_eq, h k t ⟨(neg_lt_zero.2 one_pos).trans h0, h1⟩, lt_add_iff_pos_right]
    exact mul_pos hε h0
  mem_right' := isEmptyElim
  mem_left' := isEmptyElim

variable {M Z : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Z] [CompactSpace Z]
  {c : OpenPartialHomeomorph (ℝ × Z) M}

/-- Far from the middle of a neck the points outside the neck have neighbourhoods. -/
theorem eventually_le_abs (hc : c.source = Ioo (-1) 1 ×ˢ univ) {r : ℝ} (hr : r < 1) {x : M}
    (hx : x ∉ c.target) : ∀ᶠ y in 𝓝 x, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ k, c (t, k) = y → r ≤ |t| := by
  have h1 : IsCompact (c '' (Icc (-r) r ×ˢ univ)) := by
    refine (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (c.continuousOn.mono ?_)
    rw [hc]
    exact prod_mono (Icc_subset_Ioo (neg_lt_neg hr) hr) subset_rfl
  have h2 : x ∉ c '' (Icc (-r) r ×ˢ univ) := by
    rintro ⟨p, hp, rfl⟩
    exact hx (c.map_source (hc.ge ⟨Icc_subset_Ioo (neg_lt_neg hr) hr hp.1, trivial⟩))
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds h2] with y hy t ht k hk
  by_contra h3
  exact hy ⟨(t, k), ⟨abs_le.1 (le_of_not_ge h3), trivial⟩, hk⟩

variable {η' : Type*} [IsEmpty η'] {Z' : η' → Type*} [∀ k, TopologicalSpace (Z' k)]
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M} {U V : Set M}

/-- **The time on a neck** as a function on the whole space. -/
theorem IsCut.exists_level (h : IsCut (fun _ : Unit => c) c' U V) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, f (c (t, y)) = t) ∧
      (∀ x, f x ∈ Ioo (-1) 1 → x ∈ c.target) ∧ (∀ x, 0 < f x ↔ x ∈ V) ∧
        ∀ x, f x < 1 → x ∈ U ∪ c.target := by
  classical
  have hc := h.source_eq ()
  have htarget {x : M} (hx : x ∈ c.target) : (c.symm x).1 ∈ Ioo (-1 : ℝ) 1 :=
    (hc.le (c.map_target hx)).1
  have hcV {x : M} (hx : x ∈ c.target) : 0 < (c.symm x).1 ↔ x ∈ V := by
    have h1 := htarget hx
    have h2 : c ((c.symm x).1, (c.symm x).2) = x := c.right_inv hx
    refine ⟨fun h3 => h2 ▸ h.mem_right () _ _ h3 h1.2, fun h3 => ?_⟩
    by_contra h4
    rcases (not_lt.1 h4).lt_or_eq with h5 | h5
    · exact disjoint_left.1 h.disjoint (h2 ▸ h.mem_left () _ _ h1.1 h5) h3
    · exact h.compl_eq.ge (.inl (mem_iUnion.2 ⟨(), (c.symm x).2, h5 ▸ h2⟩)) (.inr h3)
  have hUV {x : M} (hx : x ∉ c.target) (hxV : x ∉ V) : x ∈ U := by
    by_contra h1
    have h2 := h.compl_eq.le (show x ∈ (U ∪ V)ᶜ from fun h3 => h3.elim h1 hxV)
    rw [iUnion_of_empty fun k => range fun y => c' k (0, y), union_empty, mem_iUnion] at h2
    obtain ⟨-, y, rfl⟩ := h2
    exact hx (c.map_source (hc.ge ⟨by norm_num, trivial⟩))
  let f (x : M) : ℝ := if x ∈ c.target then (c.symm x).1 else if x ∈ V then 1 else -1
  have hft {x : M} (hx : x ∈ c.target) : f x = (c.symm x).1 := if_pos hx
  have hfV {x : M} (hx : x ∉ c.target) (hxV : x ∈ V) : f x = 1 := (if_neg hx).trans (if_pos hxV)
  have hfU {x : M} (hx : x ∉ c.target) (hxV : x ∉ V) : f x = -1 :=
    (if_neg hx).trans (if_neg hxV)
  have hf (x : M) : 0 < f x ↔ x ∈ V := by
    by_cases h1 : x ∈ c.target
    · rw [hft h1, hcV h1]
    · by_cases h2 : x ∈ V
      · exact iff_of_true (one_pos.trans_eq (hfV h1 h2).symm) h2
      · exact iff_of_false (by rw [hfU h1 h2]; norm_num) h2
  have hf1 (x : M) : |f x| ≤ 1 ∧ (|f x| < 1 → x ∈ c.target) := by
    by_cases h1 : x ∈ c.target
    · exact ⟨hft h1 ▸ (abs_lt.2 (htarget h1)).le, fun _ => h1⟩
    · have h2 : |f x| = 1 := by
        by_cases h2 : x ∈ V
        · rw [hfV h1 h2, abs_one]
        · rw [hfU h1 h2, abs_neg, abs_one]
      exact ⟨h2.le, fun h3 => (h3.ne h2).elim⟩
  refine ⟨f, continuous_iff_continuousAt.2 fun x => ?_, fun t ht y => ?_,
    fun x hx => (hf1 x).2 (abs_lt.2 hx), hf, fun x hx => ?_⟩
  · by_cases hx : x ∈ c.target
    · refine (continuousAt_fst.comp (c.continuousAt_symm hx)).congr ?_
      filter_upwards [c.open_target.mem_nhds hx] with y hy using (hft hy).symm
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : ∀ᶠ y in 𝓝 x, 1 - ε < |f y| := by
      filter_upwards [eventually_le_abs hc (r := 1 - ε / 2) (by linarith) hx] with y hy
      rcases lt_or_ge |f y| 1 with h1 | h1
      · have h2 := (hf1 y).2 h1
        rw [hft h2]
        linarith [hy _ (htarget h2) _ (c.right_inv h2)]
      · linarith
    by_cases hxV : x ∈ V
    · filter_upwards [h.isOpen_right.mem_nhds hxV, h1] with y hy hy'
      rw [abs_of_pos ((hf y).2 hy)] at hy'
      rw [hfV hx hxV, Real.dist_eq, abs_lt]
      constructor <;> linarith [(abs_le.1 (hf1 y).1).2]
    · filter_upwards [h.isOpen_left.mem_nhds (hUV hx hxV), h1] with y hy hy'
      rw [abs_of_nonpos (not_lt.1 fun h2 => disjoint_left.1 h.disjoint hy ((hf y).1 h2))] at hy'
      rw [hfU hx hxV, Real.dist_eq, abs_lt]
      constructor <;> linarith [(abs_le.1 (hf1 y).1).1]
  · have h1 : (t, y) ∈ c.source := hc.ge ⟨ht, trivial⟩
    rw [hft (c.map_source h1), c.left_inv h1]
  · by_cases h1 : x ∈ c.target
    · exact .inr h1
    · exact .inl (hUV h1 fun h2 => (hfV h1 h2 ▸ hx).false)

end FurtherProofs.InstantonKnot.Join
