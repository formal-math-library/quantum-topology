/-
The parity of a point with respect to closed polygons in the plane.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Parities of closed polygons

Segments of which no two vertices have one height and at each vertex of which one arrives and one
leaves give every point off them a parity, that of the segments passing its height on its left.
The parity is locally constant.  So each segment has one parity, that of the points just beside
it with the direction counted in, following segments have the same, and two segments that run in
the same sense along a strip free of segments have different ones.

## Main definitions

* `FloerLinks.Sweep.IsLevelCycles`: the segments.
* `FloerLinks.Sweep.sideParity`: the parity of a segment.

## Main results

* `FloerLinks.Sweep.eventually_crossParity`: the parity is locally constant.
* `FloerLinks.Sweep.IsLevelCycles.sideParity_next`: following segments have one parity.
* `FloerLinks.Sweep.IsLevelCycles.sideParity_ne`: **neighbours have different parities**.
-/

open Set Filter Topology

noncomputable section

namespace FloerLinks.Sweep

variable {ι : Type*} (a b : ι → ℝ × ℝ)

/-- The abscissa of the line of a segment at a height. -/
def abscissaAt (e : ι) (y : ℝ) : ℝ :=
  (a e).1 + (y - (a e).2) * (((b e).1 - (a e).1) / ((b e).2 - (a e).2))

/-- The height lies between the ends of the segment, the lower one counted in. -/
def Spans (e : ι) (y : ℝ) : Prop :=
  (a e).2 ≤ y ∧ y < (b e).2 ∨ (b e).2 ≤ y ∧ y < (a e).2

open Classical in
/-- Whether the segment passes the height of the point on its left. -/
def leftOf (e : ι) (q : ℝ × ℝ) : ZMod 2 :=
  if Spans a b e q.2 ∧ abscissaAt a b e q.2 < q.1 then 1 else 0

open Classical in
/-- The parity of the segments outside `S` passing the height of the point on its left. -/
def crossParity [Fintype ι] (S : Finset ι) (q : ℝ × ℝ) : ZMod 2 :=
  ∑ e ∈ Sᶜ, leftOf a b e q

open Classical in
/-- The parity of a segment: that at its midpoint, with its direction counted in. -/
def sideParity [Fintype ι] (e : ι) : ZMod 2 :=
  crossParity a b {e} (((2⁻¹ : ℝ) • a e + (2⁻¹ : ℝ) • b e)) + if (b e).2 < (a e).2 then 1 else 0

/-- Segments of closed polygons in general position for the height. -/
structure IsLevelCycles : Prop where
  /-- No segment is level. -/
  flat : ∀ e, (a e).2 ≠ (b e).2
  /-- Two vertices of one height are one. -/
  level : ∀ p ∈ range a, ∀ q ∈ range a, p.2 = q.2 → p = q
  /-- One segment leaves a vertex. -/
  tail_injective : Function.Injective a
  /-- One segment arrives at a vertex. -/
  head_injective : Function.Injective b
  /-- The segments close up. -/
  range_eq : range b = range a
  /-- Two segments have at most common ends in common. -/
  meet : ∀ e f, e ≠ f →
    segment ℝ (a e) (b e) ∩ segment ℝ (a f) (b f) ⊆ ({a e, b e} : Set (ℝ × ℝ)) ∩ {a f, b f}

variable {a b} {e f : ι} {q : ℝ × ℝ}

/-- A point at a height between the ends is on the segment at the abscissa of its line. -/
theorem mem_segment_abscissaAt (hne : (a e).2 ≠ (b e).2) {y : ℝ}
    (hy : y ∈ uIcc (a e).2 (b e).2) : (abscissaAt a b e y, y) ∈ segment ℝ (a e) (b e) := by
  rw [segment_eq_image']
  have hd : (b e).2 - (a e).2 ≠ 0 := sub_ne_zero.2 hne.symm
  refine ⟨(y - (a e).2) / ((b e).2 - (a e).2), ?_, ?_⟩
  · rcases Set.mem_uIcc.1 hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have : 0 < (b e).2 - (a e).2 := lt_of_le_of_ne (sub_nonneg.2 (h₁.trans h₂)) hd.symm
      exact ⟨div_nonneg (sub_nonneg.2 h₁) this.le, (div_le_one this).2 (sub_le_sub h₂ le_rfl)⟩
    · have : (b e).2 - (a e).2 < 0 := lt_of_le_of_ne (sub_nonpos.2 (h₁.trans h₂)) hd
      exact ⟨div_nonneg_of_nonpos (sub_nonpos.2 h₂) this.le,
        (div_le_one_of_neg this).2 (sub_le_sub h₁ le_rfl)⟩
  · ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abscissaAt]
      field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      exact add_sub_cancel _ _

/-- A point of the segment has the abscissa of its line. -/
theorem eq_abscissaAt_of_mem (hne : (a e).2 ≠ (b e).2) (hq : q ∈ segment ℝ (a e) (b e)) :
    q.1 = abscissaAt a b e q.2 ∧ q.2 ∈ uIcc (a e).2 (b e).2 := by
  rw [segment_eq_image'] at hq
  obtain ⟨u, ⟨h₀, h₁⟩, rfl⟩ := hq
  have hd : (b e).2 - (a e).2 ≠ 0 := sub_ne_zero.2 hne.symm
  constructor
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, smul_eq_mul, abscissaAt]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    rcases le_total (a e).2 (b e).2 with h | h
    · exact Set.mem_uIcc_of_le (by nlinarith)
        (le_sub_iff_add_le'.1 (mul_le_of_le_one_left (sub_nonneg.2 h) h₁))
    · exact Set.mem_uIcc_of_ge (by nlinarith) (by nlinarith)

/-- The heights between the ends are those spanned and the upper end. -/
theorem mem_uIcc_of_spans {y : ℝ} (h : Spans a b e y) : y ∈ uIcc (a e).2 (b e).2 :=
  h.elim (fun h => Set.mem_uIcc_of_le h.1 h.2.le) fun h => Set.mem_uIcc_of_ge h.1 h.2.le

/-- The abscissa is continuous in the height. -/
theorem continuous_abscissaAt (e : ι) : Continuous (abscissaAt a b e) := by
  unfold abscissaAt
  fun_prop

/-- A segment without end at the height of a point off it keeps its side. -/
theorem eventually_leftOf (hne : (a e).2 ≠ (b e).2) (hq : q ∉ segment ℝ (a e) (b e))
    (ha : (a e).2 ≠ q.2) (hb : (b e).2 ≠ q.2) :
    ∀ᶠ z in 𝓝 q, leftOf a b e z = leftOf a b e q := by
  have hy : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 q) (𝓝 q.2) := continuous_snd.continuousAt
  have hstable : ∀ c : ℝ, c ≠ q.2 → ∀ᶠ z : ℝ × ℝ in 𝓝 q, (c ≤ z.2 ↔ c ≤ q.2) ∧
      (z.2 < c ↔ q.2 < c) := fun c hc => by
    rcases lt_or_gt_of_ne hc with h | h
    · filter_upwards [hy.eventually (eventually_gt_nhds h)] with z hz
      exact ⟨iff_of_true hz.le h.le, iff_of_false (not_lt.2 hz.le) (not_lt.2 h.le)⟩
    · filter_upwards [hy.eventually (eventually_lt_nhds h)] with z hz
      exact ⟨iff_of_false (not_le.2 hz) (not_le.2 h), iff_of_true hz h⟩
  have hsp : ∀ᶠ z : ℝ × ℝ in 𝓝 q, (Spans a b e z.2 ↔ Spans a b e q.2) := by
    filter_upwards [hstable _ ha, hstable _ hb] with z h₁ h₂
    simp only [Spans, h₁.1, h₁.2, h₂.1, h₂.2]
  by_cases hs : Spans a b e q.2
  · have hx : abscissaAt a b e q.2 ≠ q.1 := fun h => hq (by
      have := mem_segment_abscissaAt hne (mem_uIcc_of_spans hs)
      rwa [h] at this)
    have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 - abscissaAt a b e z.2) q :=
      (continuous_fst.sub ((continuous_abscissaAt e).comp continuous_snd)).continuousAt
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [hsp, hc.eventually (eventually_gt_nhds (sub_pos.2 h))] with z hz hz'
      rw [leftOf, leftOf, if_pos ⟨hz.2 hs, sub_pos.1 hz'⟩, if_pos ⟨hs, h⟩]
    · filter_upwards [hc.eventually (eventually_lt_nhds (sub_neg.2 h))] with z hz'
      rw [leftOf, leftOf, if_neg fun h' => (sub_neg.1 hz').not_gt h'.2,
        if_neg fun h' => h.not_gt h'.2]
  · filter_upwards [hsp] with z hz
    rw [leftOf, leftOf, if_neg fun h' => hs (hz.1 h'.1), if_neg fun h' => hs h'.1]

open Classical in
/-- Next to the height of one of its ends, on the right of it, a segment is passed on the side of
its other end. -/
theorem eventually_leftOf_of_end {p o : ℝ × ℝ} (hpo : a e = p ∧ b e = o ∨ a e = o ∧ b e = p)
    (hne : (a e).2 ≠ (b e).2) (hq : p.2 = q.2) (hlt : p.1 < q.1) :
    ∀ᶠ z in 𝓝 q, leftOf a b e z = if q.2 < o.2 ↔ q.2 ≤ z.2 then 1 else 0 := by
  have hx : abscissaAt a b e q.2 = p.1 := by
    have hmem : p ∈ segment ℝ (a e) (b e) := by
      rcases hpo with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rw [(eq_abscissaAt_of_mem hne hmem).1, hq]
  have hy : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 q) (𝓝 q.2) := continuous_snd.continuousAt
  have ho : o.2 ≠ q.2 := by
    rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hq ▸ hne.symm, hq ▸ hne]
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 - abscissaAt a b e z.2) q :=
    (continuous_fst.sub ((continuous_abscissaAt e).comp continuous_snd)).continuousAt
  have hside : ∀ᶠ z : ℝ × ℝ in 𝓝 q, (z.2 < o.2 ↔ q.2 < o.2) ∧ (o.2 ≤ z.2 ↔ ¬ q.2 < o.2) := by
    rcases lt_or_gt_of_ne ho with h | h
    · filter_upwards [hy.eventually (eventually_gt_nhds h)] with z hz
      exact ⟨iff_of_false hz.not_gt h.not_gt, iff_of_true hz.le h.not_gt⟩
    · filter_upwards [hy.eventually (eventually_lt_nhds h)] with z hz
      exact ⟨iff_of_true hz h, iff_of_false hz.not_ge (not_not.2 h)⟩
  filter_upwards [hc.eventually (eventually_gt_nhds (sub_pos.2 (hx ▸ hlt))), hside]
    with z z₁ ⟨k₁, k₂⟩
  refine if_congr ?_ rfl rfl
  rw [and_iff_left (sub_pos.1 z₁), Spans]
  rcases hpo with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb, hq, k₁, k₂] <;>
    by_cases u : q.2 < o.2 <;> simp [u, not_le]

variable [Fintype ι]

/-- **The parity is locally constant**, leaving out the segments through the point. -/
theorem eventually_crossParity (h : IsLevelCycles a b) {S : Finset ι}
    (hin : ∀ e ∈ S, q ∈ segment ℝ (a e) (b e))
    (hout : ∀ e ∉ S, q ∉ segment ℝ (a e) (b e)) :
    ∀ᶠ z in 𝓝 q, crossParity a b S z = crossParity a b S q := by
  classical
  let G : Finset ι := Sᶜ.filter fun e => (a e).2 = q.2 ∨ (b e).2 = q.2
  have hrest : ∀ᶠ z in 𝓝 q, ∀ e ∈ Sᶜ \ G, leftOf a b e z = leftOf a b e q := by
    refine (Sᶜ \ G).eventually_all.2 fun e he => ?_
    simp only [G, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_compl, not_and, not_or] at he
    exact eventually_leftOf (h.flat e) (hout e he.1) (he.2 he.1).1 (he.2 he.1).2
  suffices hG : ∀ᶠ z in 𝓝 q, ∑ e ∈ G, leftOf a b e z = ∑ e ∈ G, leftOf a b e q by
    filter_upwards [hrest, hG] with z hz hz'
    rw [crossParity, crossParity, ← Finset.sum_sdiff (Finset.filter_subset _ Sᶜ : G ⊆ Sᶜ), hz',
      Finset.sum_congr rfl hz, Finset.sum_sdiff (Finset.filter_subset _ Sᶜ : G ⊆ Sᶜ)]
  rcases G.eq_empty_or_nonempty with hG | ⟨e₀, he₀⟩
  · simp [hG]
  obtain ⟨he₀S, he₀q⟩ := Finset.mem_filter.1 he₀
  rw [Finset.mem_compl] at he₀S
  obtain ⟨p, hp, hpq, hpe⟩ : ∃ p ∈ range a, p.2 = q.2 ∧ p ∈ segment ℝ (a e₀) (b e₀) := by
    rcases he₀q with h' | h'
    · exact ⟨_, ⟨_, rfl⟩, h', left_mem_segment ℝ _ _⟩
    · exact ⟨_, h.range_eq.subset ⟨_, rfl⟩, h', right_mem_segment ℝ _ _⟩
  have hne : p ≠ q := fun e => hout _ he₀S (e ▸ hpe)
  have hfst : p.1 ≠ q.1 := fun e => hne (Prod.ext e hpq)
  have hend : ∀ e, ((a e).2 = q.2 ∨ (b e).2 = q.2) ↔ a e = p ∨ b e = p := fun e => by
    refine ⟨fun he => he.imp (fun h' => h.level _ ⟨e, rfl⟩ _ hp (h'.trans hpq.symm))
      fun h' => h.level _ (h.range_eq.subset ⟨e, rfl⟩) _ hp (h'.trans hpq.symm), ?_⟩
    rintro (rfl | rfl) <;> simp [hpq]
  have hGset : G = Finset.univ.filter fun e => a e = p ∨ b e = p := by
    ext e
    simp only [G, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, hend e,
      and_iff_right_iff_imp]
    intro he hS
    have hmem : p ∈ segment ℝ (a e) (b e) := by
      rcases he with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    exact hne (Prod.ext (by rw [(eq_abscissaAt_of_mem (h.flat e) hmem).1,
      (eq_abscissaAt_of_mem (h.flat e) (hin e hS)).1, hpq]) hpq)
  obtain ⟨e₁, rfl⟩ := hp
  obtain ⟨e₂, he₂⟩ := h.range_eq.superset ⟨e₁, rfl⟩
  have h12 : e₂ ≠ e₁ := fun e => h.flat e₁ (by rw [e] at he₂; rw [he₂])
  have hpair : G = {e₁, e₂} := by
    rw [hGset]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun he => he.imp (fun h' => h.tail_injective h')
      fun h' => h.head_injective (h'.trans he₂.symm), ?_⟩
    rintro (rfl | rfl) <;> simp [he₂]
  have habs : ∀ e ∈ G, abscissaAt a b e q.2 = (a e₁).1 := fun e he => by
    rw [hGset, Finset.mem_filter] at he
    have hmem : a e₁ ∈ segment ℝ (a e) (b e) := by
      rcases he.2 with h' | h' <;> rw [← h']
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rw [(eq_abscissaAt_of_mem (h.flat e) hmem).1, hpq]
  simp only [hpair, Finset.sum_pair h12.symm]
  rcases lt_or_gt_of_ne hfst with hlt | hgt
  · have k₁ := eventually_leftOf_of_end (Or.inl ⟨rfl, rfl⟩) (h.flat e₁) hpq hlt
    have k₂ := eventually_leftOf_of_end (Or.inr ⟨rfl, he₂⟩) (h.flat e₂) hpq hlt
    filter_upwards [k₁, k₂] with z z₁ z₂
    rw [z₁, z₂, k₁.self_of_nhds, k₂.self_of_nhds]
    by_cases u₁ : q.2 < (b e₁).2 <;> by_cases u₂ : q.2 < (a e₂).2 <;>
      by_cases u : q.2 ≤ z.2 <;> simp [u₁, u₂, u] <;> decide
  · have hc : ∀ e, ContinuousAt (fun z : ℝ × ℝ => z.1 - abscissaAt a b e z.2) q := fun e =>
      (continuous_fst.sub ((continuous_abscissaAt e).comp continuous_snd)).continuousAt
    have q₁ := habs e₁ (by simp [hpair])
    have q₂ := habs e₂ (by simp [hpair])
    filter_upwards [(hc e₁).eventually (eventually_lt_nhds (sub_neg.2 (q₁ ▸ hgt))),
      (hc e₂).eventually (eventually_lt_nhds (sub_neg.2 (q₂ ▸ hgt)))] with z z₁ z₂
    simp [leftOf, (sub_neg.1 z₁).le.not_gt, (sub_neg.1 z₂).le.not_gt, (q₁ ▸ hgt).le.not_gt,
      (q₂ ▸ hgt).le.not_gt]

omit [Fintype ι] in
/-- A point inside a segment is on no other. -/
theorem IsLevelCycles.notMem_of_openSegment (h : IsLevelCycles a b)
    (hq : q ∈ openSegment ℝ (a e) (b e)) (hfe : f ≠ e) : q ∉ segment ℝ (a f) (b f) := fun hf => by
  have hne : a e ≠ b e := fun he => h.flat e (by rw [he])
  rcases (h.meet e f hfe.symm ⟨openSegment_subset_segment ℝ _ _ hq, hf⟩).1 with hqa | hqb
  · rw [hqa] at hq
    exact hne (left_mem_openSegment_iff.1 hq)
  · rw [mem_singleton_iff.1 hqb] at hq
    exact hne (right_mem_openSegment_iff.1 hq)

open Classical in
/-- The parity is one along the inside of a segment. -/
theorem IsLevelCycles.crossParity_eq_sideParity (h : IsLevelCycles a b)
    (hq : q ∈ openSegment ℝ (a e) (b e)) :
    crossParity a b {e} q = sideParity a b e + if (b e).2 < (a e).2 then 1 else 0 := by
  have hm : (2⁻¹ : ℝ) • a e + (2⁻¹ : ℝ) • b e ∈ openSegment ℝ (a e) (b e) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hloc : IsLocallyConstant fun z : openSegment ℝ (a e) (b e) => crossParity a b {e} z.1 :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => (continuous_subtype_val.tendsto z).eventually
      (eventually_crossParity h (fun f hf => Finset.mem_singleton.1 hf ▸
        openSegment_subset_segment ℝ _ _ z.2) fun f hf => h.notMem_of_openSegment z.2
          (Finset.notMem_singleton.1 hf))
  have : PreconnectedSpace (openSegment ℝ (a e) (b e)) :=
    Subtype.preconnectedSpace (convex_openSegment _ _).isPreconnected
  rw [sideParity, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact hloc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨_, hm⟩

open Classical in
/-- The parity beside a segment is that along it, with the segment counted where it is passed. -/
theorem crossParity_erase {S : Finset ι} (he : e ∈ S) :
    crossParity a b (S.erase e) q = crossParity a b S q + leftOf a b e q := by
  rw [crossParity, crossParity, Finset.compl_erase,
    Finset.sum_insert (by simpa using he), add_comm]

open Classical in
/-- **Following segments have one parity.** -/
theorem IsLevelCycles.sideParity_next (h : IsLevelCycles a b) (hef : b e = a f) :
    sideParity a b e = sideParity a b f := by
  have hne : e ≠ f := fun he => h.flat f (by rw [he] at hef; rw [hef])
  have hpe : a f ∈ segment ℝ (a e) (b e) := hef ▸ right_mem_segment ℝ _ _
  have hpf : a f ∈ segment ℝ (a f) (b f) := left_mem_segment ℝ _ _
  have hS := eventually_crossParity h (q := a f) (S := {e, f})
    (fun g hg => by
      rcases Finset.mem_insert.1 hg with rfl | hg
      exacts [hpe, Finset.mem_singleton.1 hg ▸ hpf])
    fun g hg hg' => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      rcases (h.meet g e hg.1 ⟨hg', hpe⟩).1 with hga | hgb
      · exact hg.2 (h.tail_injective hga.symm)
      · exact hg.1 (h.head_injective (hgb.symm.trans hef.symm))
  have hpt : ∀ g, a f ∈ segment ℝ (a g) (b g) →
      Tendsto (fun y => (abscissaAt a b g y, y)) (𝓝 (a f).2) (𝓝 (a f)) := fun g hg => by
    have hc : Continuous fun y => (abscissaAt a b g y, y) :=
      (continuous_abscissaAt g).prodMk continuous_id
    convert hc.tendsto (a f).2 using 2
    exact Prod.ext (eq_abscissaAt_of_mem (h.flat g) hg).1 rfl
  have near : ∀ g, a f ∈ segment ℝ (a g) (b g) → ∀ᶠ y in 𝓝 (a f).2,
      crossParity a b {e, f} (abscissaAt a b g y, y) = crossParity a b {e, f} (a f) :=
    fun g hg => (hpt g hg).eventually hS
  have stay : ∀ c : ℝ, ∀ᶠ y in 𝓝 (a f).2, (c < (a f).2 → c < y) ∧ ((a f).2 < c → y < c) :=
    fun c => by
      refine Eventually.and ?_ ?_
      · by_cases hh : c < (a f).2
        · exact (eventually_gt_nhds hh).mono fun y hy _ => hy
        · exact Eventually.of_forall fun y h' => absurd h' hh
      · by_cases hh : (a f).2 < c
        · exact (eventually_lt_nhds hh).mono fun y hy _ => hy
        · exact Eventually.of_forall fun y h' => absurd h' hh
  have all := ((near e hpe).and (near f hpf)).and ((stay (a e).2).and (stay (b f).2))
  obtain ⟨u, hu, ⟨ue, uf⟩, su, su'⟩ : ∃ y, y < (a f).2 ∧ _ :=
    ((eventually_mem_nhdsWithin (s := Iio (a f).2)).and
      (all.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w, hw, ⟨we, wf⟩, sw, sw'⟩ : ∃ y, (a f).2 < y ∧ _ :=
    ((eventually_mem_nhdsWithin (s := Ioi (a f).2)).and
      (all.filter_mono nhdsWithin_le_nhds)).exists
  have key : ∀ g : ι, ∀ y, y ≠ (a g).2 → y ≠ (b g).2 → y ∈ uIcc (a g).2 (b g).2 →
      (abscissaAt a b g y, y) ∈ openSegment ℝ (a g) (b g) := fun g y h₁ h₂ hy =>
    mem_openSegment_of_ne_left_right (fun e => h₁ (congrArg Prod.snd e).symm)
      (fun e => h₂ (congrArg Prod.snd e).symm) (mem_segment_abscissaAt (h.flat g) hy)
  have valE : ∀ y, y ≠ (a e).2 → y ≠ (b e).2 → y ∈ uIcc (a e).2 (b e).2 →
      crossParity a b {e, f} (abscissaAt a b e y, y) = crossParity a b {e, f} (a f) →
      sideParity a b e = crossParity a b {e, f} (a f) +
        leftOf a b f (abscissaAt a b e y, y) + if (b e).2 < (a e).2 then 1 else 0 :=
    fun y h₁ h₂ hy hval => by
      rw [← hval, ← crossParity_erase (by simp : f ∈ ({e, f} : Finset ι)),
        show ({e, f} : Finset ι).erase f = {e} by ext; simp; grind,
        h.crossParity_eq_sideParity (key e y h₁ h₂ hy), add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
  have valF : ∀ y, y ≠ (a f).2 → y ≠ (b f).2 → y ∈ uIcc (a f).2 (b f).2 →
      crossParity a b {e, f} (abscissaAt a b f y, y) = crossParity a b {e, f} (a f) →
      sideParity a b f = crossParity a b {e, f} (a f) +
        leftOf a b e (abscissaAt a b f y, y) + if (b f).2 < (a f).2 then 1 else 0 :=
    fun y h₁ h₂ hy hval => by
      rw [← hval, ← crossParity_erase (by simp : e ∈ ({e, f} : Finset ι)),
        show ({e, f} : Finset ι).erase e = {f} by ext; simp; grind,
        h.crossParity_eq_sideParity (key f y h₁ h₂ hy), add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
  have hb : (b e).2 = (a f).2 := congrArg Prod.snd hef
  have hf' := h.flat f
  have he' := h.flat e
  rw [hb] at he' valE
  have hdiff : ∀ y, y ≠ (a e).2 → y ≠ (a f).2 → y ∈ uIcc (a e).2 (a f).2 →
      y ∈ uIcc (a f).2 (b f).2 → abscissaAt a b e y ≠ abscissaAt a b f y := fun y h₀ h₁ h₂ h₃ hx => by
    refine h.notMem_of_openSegment (key e y h₀ (hb.symm ▸ h₁) (hb.symm ▸ h₂)) hne.symm ?_
    rw [hx]
    exact mem_segment_abscissaAt (h.flat f) h₃
  rcases lt_or_gt_of_ne he' with ce | ce <;> rcases lt_or_gt_of_ne hf' with cf | cf
  · rw [valE u (su.1 ce).ne' hu.ne (Set.mem_uIcc_of_le (su.1 ce).le hu.le) ue,
      valF w hw.ne' (sw'.2 cf).ne (Set.mem_uIcc_of_le hw.le (sw'.2 cf).le) wf]
    simp [leftOf, Spans, hb, ce.not_gt, cf.not_gt, hu.not_ge, hw.not_gt,
      (hu.trans cf).not_ge, (ce.trans hw).not_gt]
  · have hx := hdiff u (su.1 ce).ne' hu.ne (Set.mem_uIcc_of_le (su.1 ce).le hu.le)
      (Set.mem_uIcc_of_ge (su'.1 cf).le hu.le)
    rw [valE u (su.1 ce).ne' hu.ne (Set.mem_uIcc_of_le (su.1 ce).le hu.le) ue,
      valF u hu.ne (su'.1 cf).ne' (Set.mem_uIcc_of_ge (su'.1 cf).le hu.le) uf]
    rcases lt_or_gt_of_ne hx with hx | hx <;>
      simp [leftOf, Spans, hb, ce.not_gt, cf, hu, (su'.1 cf).le, (su.1 ce).le, hx, hx.not_gt,
        add_assoc, CharTwo.add_self_eq_zero]
  · have hx := hdiff w (sw.2 ce).ne hw.ne' (Set.mem_uIcc_of_ge hw.le (sw.2 ce).le)
      (Set.mem_uIcc_of_le hw.le (sw'.2 cf).le)
    rw [valE w (sw.2 ce).ne hw.ne' (Set.mem_uIcc_of_ge hw.le (sw.2 ce).le) we,
      valF w hw.ne' (sw'.2 cf).ne (Set.mem_uIcc_of_le hw.le (sw'.2 cf).le) wf]
    rcases lt_or_gt_of_ne hx with hx | hx <;>
      simp [leftOf, Spans, hb, ce, cf.not_gt, hw.le, sw'.2 cf, sw.2 ce, hx, hx.not_gt,
        add_assoc, CharTwo.add_self_eq_zero]
  · rw [valE w (sw.2 ce).ne hw.ne' (Set.mem_uIcc_of_ge hw.le (sw.2 ce).le) we,
      valF u hu.ne (su'.1 cf).ne' (Set.mem_uIcc_of_ge (su'.1 cf).le hu.le) uf]
    simp [leftOf, Spans, hb, ce, cf, hu.not_ge, hw.not_gt, (cf.trans hw).not_gt,
      (hu.trans ce).not_ge]

open Classical in
/-- **Neighbours have different parities**: where a strip between inner points of two segments is
free and the segments run in one sense along it. -/
theorem IsLevelCycles.sideParity_ne (h : IsLevelCycles a b) {m n : ℝ × ℝ}
    (hm : m ∈ openSegment ℝ (a e) (b e)) (hn : n ∈ openSegment ℝ (a f) (b f))
    (hfree : ∀ g, Disjoint (openSegment ℝ m n) (segment ℝ (a g) (b g)))
    (he : ((b e).1 - (a e).1) * (n.2 - m.2) - ((b e).2 - (a e).2) * (n.1 - m.1) < 0)
    (hf : 0 < ((b f).1 - (a f).1) * (m.2 - n.2) - ((b f).2 - (a f).2) * (m.1 - n.1)) :
    sideParity a b e ≠ sideParity a b f := by
  have : PreconnectedSpace (openSegment ℝ m n) :=
    Subtype.preconnectedSpace (convex_openSegment _ _).isPreconnected
  have hloc : IsLocallyConstant fun z : openSegment ℝ m n => crossParity a b ∅ z.1 :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => (continuous_subtype_val.tendsto z).eventually
      (eventually_crossParity h (by simp) fun g _ hg => (hfree g).notMem_of_mem_left z.2 hg)
  have ev : ∀ g (x y : ℝ × ℝ), x ∈ openSegment ℝ (a g) (b g) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, crossParity a b {g} (x + t • (y - x)) =
          sideParity a b g + (if (b g).2 < (a g).2 then 1 else 0) ∧
        Spans a b g (x + t • (y - x)).2 := fun g x y hx => by
    have hseg := openSegment_subset_segment ℝ _ _ hx
    have hev := eventually_crossParity h (q := x) (S := {g})
      (fun k hk => Finset.mem_singleton.1 hk ▸ hseg)
      fun k hk => h.notMem_of_openSegment hx (Finset.notMem_singleton.1 hk)
    have hsnd : ∀ᶠ z : ℝ × ℝ in 𝓝 x, Spans a b g z.2 := by
      obtain ⟨r, ⟨r₀, r₁⟩, hr⟩ := (openSegment_eq_image' ℝ (a g) (b g)).subset hx
      have hr2 : x.2 = (a g).2 + r * ((b g).2 - (a g).2) := by rw [← hr]; simp
      rcases lt_or_gt_of_ne (h.flat g) with hh | hh
      · filter_upwards [(continuous_snd.tendsto x).eventually
          (Ioo_mem_nhds (show (a g).2 < x.2 by rw [hr2]; nlinarith)
            (show x.2 < (b g).2 by rw [hr2]; nlinarith))] with z hz
        exact Or.inl ⟨hz.1.le, hz.2⟩
      · filter_upwards [(continuous_snd.tendsto x).eventually
          (Ioo_mem_nhds (show (b g).2 < x.2 by rw [hr2]; nlinarith)
            (show x.2 < (a g).2 by rw [hr2]; nlinarith))] with z hz
        exact Or.inr ⟨hz.1.le, hz.2⟩
    have hlim : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝[>] 0) (𝓝 x) := by
      refine (Continuous.tendsto' ?_ 0 x (by simp)).mono_left nhdsWithin_le_nhds
      fun_prop
    filter_upwards [hlim.eventually hev, hlim.eventually hsnd] with t h₁ h₂
    exact ⟨h₁.trans (h.crossParity_eq_sideParity hx), h₂⟩
  have side : ∀ g (x y : ℝ × ℝ) (t : ℝ), x ∈ openSegment ℝ (a g) (b g) → 0 < t →
      (abscissaAt a b g (x + t • (y - x)).2 < (x + t • (y - x)).1 ↔
        ((b g).1 - (a g).1) / ((b g).2 - (a g).2) * (y.2 - x.2) < y.1 - x.1) :=
    fun g x y t hx ht => by
      have e := (eq_abscissaAt_of_mem (h.flat g) (openSegment_subset_segment ℝ _ _ hx)).1
      simp only [abscissaAt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] at e ⊢
      constructor <;> intro hh <;> nlinarith
  obtain ⟨t, ⟨⟨k₁, k₂⟩, k₃, k₄⟩, ht₀, ht₁⟩ := (((ev e m n hm).and (ev f n m hn)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have memE : m + t • (n - m) ∈ openSegment ℝ m n :=
    (openSegment_eq_image' ℝ m n).superset ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  have memF : n + t • (m - n) ∈ openSegment ℝ m n := openSegment_symm ℝ n m ▸
    (openSegment_eq_image' ℝ n m).superset ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  have e₁ := crossParity_erase (a := a) (b := b) (q := m + t • (n - m))
    (Finset.mem_singleton_self e)
  have e₂ := crossParity_erase (a := a) (b := b) (q := n + t • (m - n))
    (Finset.mem_singleton_self f)
  rw [Finset.erase_singleton, k₁] at e₁
  rw [Finset.erase_singleton, k₃,
    hloc.apply_eq_of_preconnectedSpace ⟨_, memF⟩ ⟨_, memE⟩, e₁] at e₂
  have v₁ : leftOf a b e (m + t • (n - m)) = if (b e).2 < (a e).2 then 0 else 1 := by
    rcases lt_or_gt_of_ne (h.flat e) with hh | hh
    · have hs : ((b e).1 - (a e).1) / ((b e).2 - (a e).2) * (n.2 - m.2) < n.1 - m.1 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 hh)]
        nlinarith
      rw [leftOf, if_neg hh.not_gt, if_pos ⟨k₂, (side e m n t hm ht₀).2 hs⟩]
    · rw [leftOf, if_pos hh, if_neg fun q => ?_]
      have := (side e m n t hm ht₀).1 q.2
      rw [div_mul_eq_mul_div, div_lt_iff_of_neg (sub_neg.2 hh)] at this
      nlinarith
  have v₂ : leftOf a b f (n + t • (m - n)) = if (b f).2 < (a f).2 then 1 else 0 := by
    rcases lt_or_gt_of_ne (h.flat f) with hh | hh
    · rw [leftOf, if_neg hh.not_gt, if_neg fun q => ?_]
      have := (side f n m t hn ht₀).1 q.2
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 hh)] at this
      nlinarith
    · have hs : ((b f).1 - (a f).1) / ((b f).2 - (a f).2) * (m.2 - n.2) < m.1 - n.1 := by
        rw [div_mul_eq_mul_div, div_lt_iff_of_neg (sub_neg.2 hh)]
        nlinarith
      rw [leftOf, if_pos hh, if_pos ⟨k₄, (side f n m t hn ht₀).2 hs⟩]
  rw [v₁, v₂] at e₂
  intro heq
  rw [heq] at e₂
  split_ifs at e₂ <;> grind [CharTwo.add_self_eq_zero]

end FloerLinks.Sweep
