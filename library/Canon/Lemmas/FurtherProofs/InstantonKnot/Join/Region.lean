/-
Open parts of spaces with ends, and the regions between two graphs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks

/-!
# Regions

An open part of a space may have ends which are half cylinders.  In the product of the line with a
compact space this holds for the part between the graphs of two functions.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.IsRegion U e e'`: the part `U` with its ends.
* `FurtherProofs.InstantonKnot.Join.IsGraphNeck q a h ε c`: the neck `c` runs along the graph of
  `h`.

## Main results

* `FurtherProofs.InstantonKnot.Join.isRegion_between`: the part between two graphs.
-/

open scoped Topology
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {M : Type*} [TopologicalSpace M] {ι κ : Type*} {N : ι → Type*} {N' : κ → Type*}
  [∀ i, TopologicalSpace (N i)] [∀ k, TopologicalSpace (N' k)]

/-- The open part `U` of a space has the ends `e` at negative and `e'` at positive times. -/
structure IsRegion (U : Set M) (e : ∀ i, OpenPartialHomeomorph (ℝ × N i) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × N' k) M) : Prop where
  isOpen : IsOpen U
  source_incoming (i : ι) : (e i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (e' k).source = {p | 0 < p.1}
  target_incoming (i : ι) : (e i).target ⊆ U
  target_outgoing (k : κ) : (e' k).target ⊆ U
  isClosed_incoming (i : ι) : IsClosed (Subtype.val ⁻¹' (e i '' {p | p.1 ≤ -1}) : Set U)
  isClosed_outgoing (k : κ) : IsClosed (Subtype.val ⁻¹' (e' k '' {p | 1 ≤ p.1}) : Set U)
  disjoint : Pairwise (onFun Disjoint (Sum.elim (fun i => (e i).target) fun k => (e' k).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact (U \ ((⋃ i, e i '' {p | p.1 < -r}) ∪
    ⋃ k, e' k '' {p | r < p.1}))

variable {Y : Type*} [TopologicalSpace Y] {K K' : Type*} [TopologicalSpace K] [TopologicalSpace K']

/-- The neck `c` in the space `M`, which is the product of the line with `Y`, runs with speed `ε`
along the graph of `h`. -/
structure IsGraphNeck (q : M ≃ₜ ℝ × Y) (a : K ≃ₜ Y) (h : Y → ℝ) (ε : ℝ)
    (c : OpenPartialHomeomorph (ℝ × K) M) : Prop where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  apply_eq {s : ℝ} (y : K) : s ∈ Ioo (-1) 1 → q (c (s, y)) = (h (a y) + ε * s, a y)

/-- The part between the graphs of `h` and `h'`. -/
def between (q : M ≃ₜ ℝ × Y) (h h' : Y → ℝ) : Set M :=
  {x | h (q x).2 < (q x).1 ∧ (q x).1 < h' (q x).2}

variable {q : M ≃ₜ ℝ × Y} {a : K ≃ₜ Y} {a' : K' ≃ₜ Y} {h h' : Y → ℝ} {ε ε' : ℝ}
  {c : OpenPartialHomeomorph (ℝ × K) M} {c' : OpenPartialHomeomorph (ℝ × K') M}

namespace IsGraphNeck

/-- The points of the neck. -/
theorem exists_apply_eq_iff (hc : IsGraphNeck q a h ε c) (hε : 0 < ε) {s s' : ℝ} (hs : -1 ≤ s)
    (hs' : s' ≤ 1) {x : M} : (∃ t y, s < t ∧ t < s' ∧ c (t, y) = x) ↔
      h (q x).2 + ε * s < (q x).1 ∧ (q x).1 < h (q x).2 + ε * s' := by
  constructor
  · rintro ⟨t, y, h1, h2, rfl⟩
    rw [hc.apply_eq y ⟨hs.trans_lt h1, h2.trans_le hs'⟩]
    exact ⟨add_lt_add_right (mul_lt_mul_of_pos_left h1 hε) _,
      add_lt_add_right (mul_lt_mul_of_pos_left h2 hε) _⟩
  · rintro ⟨h1, h2⟩
    have h3 : s < ((q x).1 - h (q x).2) / ε := by rw [lt_div_iff₀' hε]; linarith
    have h4 : ((q x).1 - h (q x).2) / ε < s' := by rw [div_lt_iff₀' hε]; linarith
    refine ⟨_, a.symm (q x).2, h3, h4, q.injective ?_⟩
    rw [hc.apply_eq _ ⟨hs.trans_lt h3, h4.trans_le hs'⟩, a.apply_symm_apply,
      mul_div_cancel₀ _ hε.ne', add_sub_cancel]

theorem mem_image_earlyEnd (hc : IsGraphNeck q a h ε c) (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) {x : M} :
    x ∈ earlyEnd c '' {p | p.1 < -r} ↔
      h (q x).2 < (q x).1 ∧ (q x).1 < h (q x).2 + ε * (1 + r)⁻¹ := by
  rw [Join.mem_image_earlyEnd hr, hc.exists_apply_eq_iff hε (by norm_num)
    (inv_le_one_of_one_le₀ (by linarith)), mul_zero, add_zero]

theorem mem_image_lateEnd (hc : IsGraphNeck q a h ε c) (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) {x : M} :
    x ∈ lateEnd c '' {p | r < p.1} ↔
      h (q x).2 - ε * (1 + r)⁻¹ < (q x).1 ∧ (q x).1 < h (q x).2 := by
  rw [Join.mem_image_lateEnd hr, hc.exists_apply_eq_iff hε
    (neg_le_neg (inv_le_one_of_one_le₀ (by linarith))) zero_le_one, mul_zero, add_zero, mul_neg,
    sub_eq_add_neg]

theorem mem_target_earlyEnd (hc : IsGraphNeck q a h ε c) (hε : 0 < ε) {x : M} :
    x ∈ (earlyEnd c).target ↔ h (q x).2 < (q x).1 ∧ (q x).1 < h (q x).2 + ε := by
  rw [Join.mem_target_earlyEnd hc.source_eq, hc.exists_apply_eq_iff hε (by norm_num) le_rfl,
    mul_zero, add_zero, mul_one]

theorem mem_target_lateEnd (hc : IsGraphNeck q a h ε c) (hε : 0 < ε) {x : M} :
    x ∈ (lateEnd c).target ↔ h (q x).2 - ε < (q x).1 ∧ (q x).1 < h (q x).2 := by
  rw [Join.mem_target_lateEnd hc.source_eq, hc.exists_apply_eq_iff hε le_rfl zero_le_one, mul_zero,
    add_zero, mul_neg, mul_one, sub_eq_add_neg]

theorem apply_zero (hc : IsGraphNeck q a h ε c) (y : K) : q (c (0, y)) = (h (a y), a y) := by
  rw [hc.apply_eq y ⟨neg_lt_zero.2 one_pos, one_pos⟩, mul_zero, add_zero]

end IsGraphNeck

/-- The part between two graphs and the graphs is compact. -/
theorem isCompact_between [CompactSpace Y] (q : M ≃ₜ ℝ × Y) (hh : Continuous h)
    (hh' : Continuous h') : IsCompact {x | h (q x).2 ≤ (q x).1 ∧ (q x).1 ≤ h' (q x).2} := by
  obtain ⟨m, hm⟩ := (isCompact_range hh).bddBelow
  obtain ⟨m', hm'⟩ := (isCompact_range hh').bddAbove
  have h1 : IsClosed {x | h (q x).2 ≤ (q x).1 ∧ (q x).1 ≤ h' (q x).2} :=
    (isClosed_le (f := fun x => h (q x).2) (by fun_prop) (by fun_prop)).inter
      (isClosed_le (g := fun x => h' (q x).2) (by fun_prop) (by fun_prop))
  refine (q.isCompact_preimage.2 (isCompact_Icc.prod isCompact_univ)).of_isClosed_subset h1
    fun x hx => ⟨⟨(hm (mem_range_self (q x).2)).trans hx.1, hx.2.trans (hm' (mem_range_self _))⟩,
      mem_univ _⟩

/-- **The part between two graphs** has two ends. -/
theorem isRegion_between [CompactSpace Y] [T2Space Y] (hh : Continuous h) (hh' : Continuous h')
    (hε : 0 < ε) (hε' : 0 < ε') (hc : IsGraphNeck q a h ε c) (hc' : IsGraphNeck q a' h' ε' c')
    (hlt : ∀ y, h y + ε ≤ h' y - ε') :
    IsRegion (between q h h') (fun _ : Unit => earlyEnd c) fun _ : Unit => lateEnd c' := by
  have : T2Space M := q.symm.t2Space
  have : CompactSpace K := a.symm.compactSpace
  have : CompactSpace K' := a'.symm.compactSpace
  have hdisj : Disjoint (earlyEnd c).target (lateEnd c').target :=
    disjoint_left.2 fun x hx hx' => by
      linarith [((hc.mem_target_earlyEnd hε).1 hx).2, ((hc'.mem_target_lateEnd hε').1 hx').1,
        hlt (q x).2]
  have hopen : IsOpen (between q h h') :=
    (isOpen_lt (f := fun x => h (q x).2) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (g := fun x => h' (q x).2) (by fun_prop) (by fun_prop))
  refine ⟨hopen, fun _ => source_earlyEnd hc.source_eq, fun _ => source_lateEnd hc'.source_eq,
    fun _ x hx => ?_, fun _ x hx => ?_, fun _ => isClosed_earlyEnd hc.source_eq fun y hy => ?_,
    fun _ => isClosed_lateEnd hc'.source_eq fun y hy => ?_, ?_, fun r hr => ?_⟩
  · have h1 := (hc.mem_target_earlyEnd hε).1 hx
    exact ⟨h1.1, by linarith [hlt (q x).2]⟩
  · have h1 := (hc'.mem_target_lateEnd hε').1 hx
    exact ⟨by linarith [hlt (q x).2], h1.2⟩
  · have h1 := hy.1
    rw [hc.apply_zero] at h1
    exact lt_irrefl _ h1
  · have h1 := hy.2
    rw [hc'.apply_zero] at h1
    exact lt_irrefl _ h1
  · rintro (i | i) (k | k) hik
    · exact absurd rfl hik
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hik
  · have h0 : (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h0' : 0 < (1 + r)⁻¹ := inv_pos.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_left h0 hε.le
    have h2 := mul_le_mul_of_nonneg_left h0 hε'.le
    have h3 := mul_pos hε h0'
    have h4 := mul_pos hε' h0'
    convert isCompact_between q (h := fun y => h y + ε * (1 + r)⁻¹)
      (h' := fun y => h' y - ε' * (1 + r)⁻¹) (by fun_prop) (by fun_prop) using 1
    ext x
    simp only [mem_sdiff, mem_union, mem_iUnion, exists_const, hc.mem_image_earlyEnd hε hr,
      hc'.mem_image_lateEnd hε' hr, not_or, not_and, not_lt]
    have h5 := hlt (q x).2
    constructor
    · rintro ⟨⟨h6, h7⟩, h8, h9⟩
      exact ⟨h8 h6, not_lt.1 fun h10 => absurd h7 (not_lt.2 (h9 h10))⟩
    · rintro ⟨h6, h7⟩
      have h6 : h (q x).2 + ε * (1 + r)⁻¹ ≤ (q x).1 := h6
      have h7 : (q x).1 ≤ h' (q x).2 - ε' * (1 + r)⁻¹ := h7
      exact ⟨⟨by linarith, by linarith⟩, fun _ => h6, fun h8 => absurd h7 (not_le.2 h8)⟩

end FurtherProofs.InstantonKnot.Join
