/-
The sectors between the ends at the puncture and the maps of matches on them.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Sectors at the puncture

The rays of the ends cut the chart at the puncture into sectors: one between any two consecutive
ends and the one of the basepoint between the last end and the first.  A match that carries the
arcs to the arcs keeps the rays near the puncture, so, there being at least three of them, it
carries each sector near the puncture into the one with the same ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsEndLift`: the angles of the ends, up to whole turns.
* `FloerTheory.BorderedUniqueness.endSector`: the sectors.
* `FloerTheory.BorderedUniqueness.IsGap`: the angles between consecutive rays.

## Main results

* `FloerTheory.BorderedUniqueness.exists_endSector`: the sectors cover the chart off the curves.
* `FloerTheory.BorderedUniqueness.exists_mapsTo_endSector`: matches keep the sectors.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The angle of some end, up to whole turns. -/
def IsEndLift (θ : ℝ) : Prop :=
  ∃ q, Circle.exp θ = Circle.exp (H.angle q)

/-- The sector of the chart at the puncture with the angles between `a` and `b`. -/
def endSector (a b : ℝ) : Set H.Surface :=
  (fun v : ℝ × ℝ => chartPolar H v.1 v.2) '' (Ioo 0 1 ×ˢ Ioo a b)

/-- The angles between two consecutive ends, or between the last end and the first one, whose
sector holds the direction of the basepoint. -/
def IsGap (p p' : Fin (4 * k)) (a b : ℝ) : Prop :=
  (p.val = p'.val + 1 ∧ a = H.angle p ∧ b = H.angle p') ∨
    (p.val = 0 ∧ p'.val + 1 = 4 * k ∧ a = H.angle p ∧ b = H.angle p' + 2 * π)

variable {H}

/-- Circle points with equal angles up to turns, read in the plane. -/
theorem circleExp_eq_iff {θ φ : ℝ} : Circle.exp θ = Circle.exp φ ↔
    Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj]

/-- A polar point of the chart is on the curves exactly when its angle is that of an end. -/
theorem chartPolar_mem_curves_iff {r θ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    chartPolar H r θ ∈ H.alphaSet ∪ H.betaSet ↔ IsEndLift H θ := by
  have hz : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := norm_polar hr.1.le
  have hb : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (hz.trans_lt hr.2)
  have hs : chartPolar H r θ ∈ H.endChart.source :=
    H.endChart.map_target (mem_endChart_target H (hz.trans_lt hr.2))
  have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
  have harc : ∀ i, chartPolar H r θ ∈ range (H.arc i) ↔
      ∃ q, Z.matching q = i ∧ Circle.exp θ = Circle.exp (H.angle q) := fun i => by
    rw [chartPolar, H.arc_rays i _ hb, or_iff_right hne]
    refine exists_congr fun q => and_congr_right fun _ => ?_
    rw [hz, circleExp_eq_iff]
    exact ⟨fun h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h, fun h => by rw [h]⟩
  constructor
  · rintro (((h | h) | h) | h)
    · refine absurd ?_ hne
      have := congrArg H.endChart (mem_singleton_iff.1 h)
      rwa [chartPolar, H.endChart.right_inv (mem_endChart_target H (hz.trans_lt hr.2)),
        H.endChart_spec.2.1] at this
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd hs (disjoint_left.1 (H.circle_spec.2.1 i).2 hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨q, -, hq⟩ := (harc i).1 hi
      exact ⟨q, hq⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact absurd hs (disjoint_left.1 (H.circle_spec.1 j).2 hj)
  · rintro ⟨q, hq⟩
    exact Or.inl (Or.inr (mem_iUnion.2 ⟨_, (harc _).2 ⟨q, rfl, hq⟩⟩))

/-- The ends of gaps are angles of ends. -/
theorem IsGap.exp_ends {p p' : Fin (4 * k)} {a b : ℝ} (h : IsGap H p p' a b) :
    Circle.exp a = Circle.exp (H.angle p) ∧ Circle.exp b = Circle.exp (H.angle p') := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩⟩

/-- Gaps are intervals. -/
theorem IsGap.lt [NeZero k] {p p' : Fin (4 * k)} {a b : ℝ} (h : IsGap H p p' a b) : a < b := by
  rcases h with ⟨hq, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
  · exact H.angle_spec.1 (Fin.lt_def.2 (by omega))
  · linarith [(H.angle_spec.2 p').1, (H.angle_spec.2 p).2]

/-- No end is inside a gap. -/
theorem IsGap.not_isEndLift {p p' : Fin (4 * k)} {a b θ : ℝ} (h : IsGap H p p' a b)
    (hθ : θ ∈ Ioo a b) : ¬IsEndLift H θ := by
  rintro ⟨q, hq⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hq
  obtain ⟨hq1, hq2⟩ := H.angle_spec.2 q
  have hp1 := (H.angle_spec.2 p).1
  have hp2 := (H.angle_spec.2 p').2
  rcases h with ⟨hpp, rfl, rfl⟩ | ⟨hp, hp', rfl, rfl⟩
  · have h1 : (m : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
    have h2 : (-1 : ℝ) < m := by nlinarith [hθ.1, Real.pi_pos]
    obtain rfl : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    subst hm
    rcases le_or_gt p.val q.val with hle | hlt
    · exact (H.angle_spec.1.antitone (Fin.le_def.2 hle)).not_gt hθ.1
    · exact (H.angle_spec.1.antitone (Fin.le_def.2 (show q.val ≤ p'.val by omega))).not_gt hθ.2
  · have hle := H.angle_spec.1.antitone (Fin.le_def.2 (show p.val ≤ q.val by omega))
    have hge := H.angle_spec.1.antitone (Fin.le_def.2 (show q.val ≤ p'.val by omega))
    have h1 : (m : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
    have h2 : (0 : ℝ) < m := by nlinarith [hθ.1, Real.pi_pos]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : 0 < m := by exact_mod_cast h2
    omega

/-- A number which is the angle of the second end of a gap up to turns, no end lying strictly
between it and the first one, closes the gap: there are at least three ends. -/
theorem IsGap.eq_of_no_lift [NeZero k] {p p' : Fin (4 * k)} {a b y : ℝ} (h : IsGap H p p' a b)
    (hy : Circle.exp y = Circle.exp (H.angle p'))
    (hno : ∀ θ ∈ Ioo (min a y) (max a y), ¬IsEndLift H θ) : y = b := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hy
  obtain ⟨he, heb⟩ := h.exp_ends
  have hab := h.lt
  have hlift : IsEndLift H b := ⟨p', heb⟩
  have hbet : ∀ q : Fin (4 * k), ∀ n : ℤ, IsEndLift H (H.angle q + n * (2 * π)) := fun q n =>
    ⟨q, Circle.exp_eq_exp.2 ⟨n, rfl⟩⟩
  obtain ⟨hq1, hq2⟩ := H.angle_spec.2 p'
  rcases lt_trichotomy y b with hlt | heq | hgt
  · exfalso
    obtain ⟨ha1, ha2⟩ := H.angle_spec.2 p
    rcases h with ⟨hpp, rfl, rfl⟩ | ⟨hp, hp', rfl, rfl⟩
    · have hm1 : (m : ℝ) < 0 := by nlinarith
      have hm1' : (m : ℝ) ≤ -1 := by
        have : m < 0 := by exact_mod_cast hm1
        exact_mod_cast (show m ≤ -1 by omega)
      have hya : y ≤ H.angle p' - 2 * π := by nlinarith
      obtain ⟨q, hqp, hqp'⟩ : ∃ q : Fin (4 * k), q ≠ p ∧ q ≠ p' := by
        by_contra! hall
        have h2 : Finset.univ ⊆ ({p, p'} : Finset (Fin (4 * k))) := fun q _ => by
          by_cases hq : q = p
          · simp [hq]
          · simp [hall q hq]
        have := (Finset.card_le_card h2).trans Finset.card_le_two
        simp at this
        omega
      obtain ⟨hA1, hA2⟩ := H.angle_spec.2 q
      rcases lt_or_gt_of_ne hqp' with hlt' | hgt'
      · have := H.angle_spec.1 hlt'
        refine hno (H.angle q + ((-1 : ℤ) : ℝ) * (2 * π)) ?_ (hbet q (-1))
        refine ⟨(min_le_right _ _).trans_lt ?_, lt_of_lt_of_le ?_ (le_max_left _ _)⟩ <;>
          push_cast <;> linarith
      · have hpq : p < q := by
          refine lt_of_le_of_ne (Fin.le_def.2 ?_) (Ne.symm hqp)
          have := Fin.lt_def.1 hgt'
          omega
        have := H.angle_spec.1 hpq
        refine hno (H.angle q + ((0 : ℤ) : ℝ) * (2 * π)) ?_ (hbet q 0)
        refine ⟨(min_le_right _ _).trans_lt ?_, lt_of_lt_of_le ?_ (le_max_left _ _)⟩ <;>
          push_cast <;> linarith
    · have hm1 : (m : ℝ) < 1 := by nlinarith
      have hm1' : (m : ℝ) ≤ 0 := by
        have : m < 1 := by exact_mod_cast hm1
        exact_mod_cast (show m ≤ 0 by omega)
      have hya : y ≤ H.angle p' := by nlinarith
      let q : Fin (4 * k) := ⟨1, by omega⟩
      have h1 := H.angle_spec.1 (show p < q from Fin.lt_def.2 (by simp only [q]; omega))
      have h2 := H.angle_spec.1 (show q < p' from Fin.lt_def.2 (by simp only [q]; omega))
      refine hno (H.angle q + ((0 : ℤ) : ℝ) * (2 * π)) ?_ (hbet q 0)
      refine ⟨(min_le_right _ _).trans_lt ?_, lt_of_lt_of_le ?_ (le_max_left _ _)⟩ <;>
        push_cast <;> linarith
  · exact heq
  · exact absurd hlift (hno b ⟨(min_le_left _ _).trans_lt hab,
      hgt.trans_le (le_max_right _ _)⟩)

/-- Every angle that is not that of an end lies in a gap, up to turns. -/
theorem exists_gap [NeZero k] {θ : ℝ} (hθ : ¬IsEndLift H θ) :
    ∃ p p' a b, IsGap H p p' a b ∧ ∃ φ ∈ Ioo a b, Circle.exp φ = Circle.exp θ := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  let first : Fin (4 * k) := ⟨0, by omega⟩
  let last : Fin (4 * k) := ⟨4 * k - 1, by omega⟩
  have hπ := Real.two_pi_pos
  set φ := toIocMod Real.two_pi_pos (-(2 * π)) θ with hφ
  have hmem : φ ∈ Ioc (-(2 * π)) 0 := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-(2 * π)) θ
    rwa [neg_add_cancel] at this
  have hexp : Circle.exp φ = Circle.exp θ := Circle.exp_eq_exp.2
    ⟨-toIocDiv Real.two_pi_pos (-(2 * π)) θ, by
      rw [hφ, toIocMod, zsmul_eq_mul]; push_cast; ring⟩
  have hne : ∀ q, φ ≠ H.angle q := fun q h => hθ ⟨q, hexp ▸ congrArg Circle.exp h⟩
  have hbase : IsGap H first last (H.angle first) (H.angle last + 2 * π) :=
    Or.inr ⟨rfl, by simp only [last]; omega, rfl, rfl⟩
  rcases lt_or_ge (H.angle first) φ with h0 | h0
  · exact ⟨_, _, _, _, hbase, φ, ⟨h0, by linarith [hmem.2, (H.angle_spec.2 last).1]⟩, hexp⟩
  rcases lt_or_ge φ (H.angle last) with hl | hl
  · refine ⟨_, _, _, _, hbase, φ + 2 * π, ⟨?_, by linarith⟩, ?_⟩
    · linarith [hmem.1, (H.angle_spec.2 first).2]
    · rw [Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩, hexp]
  classical
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun q => φ < H.angle q)
    (fun q : Fin (4 * k) => q) ⟨first, Finset.mem_filter.2
      ⟨Finset.mem_univ _, h0.lt_of_ne (hne first)⟩⟩
  rw [Finset.mem_filter] at hq
  have hql : q.val + 1 < 4 * k := by
    by_contra hql
    have : q = last := Fin.ext (by simp only [last]; omega)
    exact (this ▸ hq.2).not_ge hl
  refine ⟨⟨q.val + 1, hql⟩, q, _, _, Or.inl ⟨rfl, rfl, rfl⟩, φ, ⟨?_, hq.2⟩, hexp⟩
  refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne ⟨q.val + 1, hql⟩).symm
  have := Fin.le_def.1 (hmax ⟨q.val + 1, hql⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
  simp only at this
  omega

/-- The sectors cover the chart off the curves. -/
theorem exists_endSector [NeZero k] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hx : H.endChart.symm z ∉ H.alphaSet ∪ H.betaSet) :
    ∃ p p' a b, IsGap H p p' a b ∧ ∃ θ ∈ Ioo a b,
      ‖z‖ ∈ Ioo (0 : ℝ) 1 ∧ H.endChart.symm z = chartPolar H ‖z‖ θ := by
  obtain ⟨hp, hp0, -, -, -⟩ := H.endChart_spec
  have hz0 : z ≠ 0 := fun h => hx (Or.inl (Or.inl (Or.inl (by
    rw [h, mem_singleton_iff, ← hp0, H.endChart.left_inv hp]))))
  have hr : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩
  have he : H.endChart.symm z = chartPolar H ‖z‖ (Complex.arg z) := by
    rw [chartPolar, Complex.norm_mul_exp_arg_mul_I]
  rw [he, chartPolar_mem_curves_iff hr] at hx
  obtain ⟨p, p', a, b, hgap, φ, hφ, hexp⟩ := exists_gap hx
  refine ⟨p, p', a, b, hgap, φ, hφ, hr, he.trans ?_⟩
  rw [chartPolar, chartPolar, circleExp_eq_iff.1 hexp]

/-- The sectors avoid the curves. -/
theorem IsGap.endSector_subset {p p' : Fin (4 * k)} {a b : ℝ} (h : IsGap H p p' a b) :
    endSector H a b ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
  rintro _ ⟨v, ⟨hr, hθ⟩, rfl⟩ hmem
  exact h.not_isEndLift hθ ((chartPolar_mem_curves_iff hr).1 hmem)

/-- The sectors are connected. -/
theorem isPreconnected_endSector (a b : ℝ) : IsPreconnected (endSector H a b) := by
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ?_
  refine (H.endChart.continuousOn_symm).comp (f := fun v : ℝ × ℝ =>
    (v.1 : ℂ) * Complex.exp ((v.2 : ℂ) * Complex.I)) (by fun_prop) fun v hv => ?_
  exact mem_endChart_target H ((norm_polar hv.1.1.le).trans_lt hv.1.2)

/-- A gap is shorter than a turn. -/
theorem IsGap.exp_injOn {p p' : Fin (4 * k)} {a b : ℝ} (h : IsGap H p p' a b) :
    InjOn Circle.exp (Ioo a b) := by
  intro x hx y hy he
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hlen : b - a ≤ 2 * π := by
    rcases h with ⟨-, rfl, rfl⟩ | ⟨hp, -, rfl, rfl⟩
    · linarith [(H.angle_spec.2 p').2, (H.angle_spec.2 p).1]
    · linarith [H.angle_spec.1.antitone (Fin.le_def.2 (show p.val ≤ p'.val by omega))]
  have h1 : (m : ℝ) < 1 := by nlinarith [hx.2, hy.1, Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [hx.1, hy.2, Real.pi_pos]
  obtain rfl : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  simpa using hm

/-- Gaps with a common direction have the same ends. -/
theorem IsGap.unique {p p' q q' : Fin (4 * k)} {a b c d x y : ℝ} (h : IsGap H p p' a b)
    (h' : IsGap H q q' c d) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d)
    (he : Circle.exp x = Circle.exp y) : p = q ∧ p' = q' ∧ a = c ∧ b = d := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hshift : ∀ z w, Circle.exp z = Circle.exp w →
      Circle.exp (z + m * (2 * π)) = Circle.exp w := fun z w hzw =>
    (Circle.exp_eq_exp.2 ⟨m, rfl⟩).trans hzw
  have hac : c + m * (2 * π) = a := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact h.not_isEndLift ⟨hlt, by linarith [hy.1, hx.2]⟩
        ⟨q, hshift _ _ h'.exp_ends.1⟩
    · refine h'.not_isEndLift (θ := a - m * (2 * π)) ⟨by linarith, by linarith [hx.1, hy.2]⟩
        ⟨p, ?_⟩
      rw [Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩, h.exp_ends.1]
  have hpq : p = q := by
    have hexp : Circle.exp (H.angle p) = Circle.exp (H.angle q) := by
      rw [← h.exp_ends.1, ← hac]
      exact hshift _ _ h'.exp_ends.1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
    obtain ⟨h1, h2⟩ := H.angle_spec.2 p
    obtain ⟨h3, h4⟩ := H.angle_spec.2 q
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hn2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    obtain rfl : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast hn1
      have h2' : -1 < n := by exact_mod_cast hn2
      omega
    exact H.angle_spec.1.injective (by simpa using hn)
  subst hpq
  rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;>
    rcases h' with ⟨h3, rfl, rfl⟩ | ⟨h3, h4, rfl, rfl⟩ <;> try omega
  · obtain rfl : p' = q' := Fin.ext (by omega)
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain rfl : p' = q' := Fin.ext (by omega)
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A sector that meets a region lies in it. -/
theorem IsGap.endSector_subset_region {p p' : Fin (4 * k)} {a b : ℝ} (h : IsGap H p p' a b)
    {x y : H.Surface} (hy : y ∈ endSector H a b)
    (hyR : y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) :
    endSector H a b ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x :=
  connectedComponentIn_eq hyR ▸
    (isPreconnected_endSector a b).subset_connectedComponentIn hy h.endSector_subset

/-- The gap of another diagram with the same ends. -/
theorem IsGap.exists_same {p p' : Fin (4 * k)} {a b : ℝ} (h : IsGap H p p' a b)
    (T : AnalyticBorderedDiagram Z) : ∃ a' b', IsGap T p p' a' b' := by
  rcases h with ⟨h1, -, -⟩ | ⟨h1, h2, -, -⟩
  exacts [⟨_, _, Or.inl ⟨h1, rfl, rfl⟩⟩, ⟨_, _, Or.inr ⟨h1, h2, rfl, rfl⟩⟩]

variable {H' : AnalyticBorderedDiagram Z}

/-- **Matches keep the sectors near the puncture.** -/
theorem exists_mapsTo_endSector [NeZero k] (e : SurfaceMatch H H')
    (hcurves : ∀ x, e.map x ∈ H'.alphaSet ∪ H'.betaSet ↔ x ∈ H.alphaSet ∪ H.betaSet) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) δ, ∀ p p' a b a' b', IsGap H p p' a b →
      IsGap H' p p' a' b' → ∀ θ ∈ Ioo a b, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ φ ∈ Ioo a' b',
        e.map (chartPolar H u θ) = chartPolar H' r φ := by
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  obtain ⟨hp', hp0', ht', -, -⟩ := H'.endChart_spec
  obtain ⟨δ₀, hδ₀, g, hg⟩ := e.exists_endRadius
  have hnhds : (fun z => e.map (H.endChart.symm z)) ⁻¹' H'.endChart.source ∈ 𝓝 (0 : ℂ) := by
    refine (e.map.continuous.continuousAt.comp
      (H.endChart.continuousAt_symm (by simp [ht]))).preimage_mem_nhds ?_
    rw [comp_apply, ← hp0, H.endChart.left_inv hp, e.map_puncture]
    exact H'.endChart.open_source.mem_nhds hp'
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨min δ₀ ε, ⟨lt_min hδ₀.1 hε, (min_le_left _ _).trans_lt hδ₀.2⟩, ?_⟩
  intro u hu p p' a b a' b' hgap hgap' θ₀ hθ₀
  have hu1 : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1, hu.2.trans_le ((min_le_left _ _).trans hδ₀.2.le)⟩
  have hu0 : u ∈ Ioc (0 : ℝ) δ₀ := ⟨hu.1, (hu.2.trans_le (min_le_left _ _)).le⟩
  set pol : ℝ → ℂ := fun θ => (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hpol : ∀ θ, pol θ ∈ ball (0 : ℂ) ε := fun θ =>
    mem_ball_zero_iff.2 ((norm_polar hu.1.le).trans_lt (hu.2.trans_le (min_le_right _ _)))
  have hpolt : ∀ θ, pol θ ∈ H.endChart.target := fun θ =>
    mem_endChart_target H ((norm_polar hu.1.le).trans_lt hu1.2)
  have hsrc : ∀ θ, e.map (chartPolar H u θ) ∈ H'.endChart.source := fun θ => hsub (hpol θ)
  set w : ℝ → ℂ := fun θ => H'.endChart (e.map (chartPolar H u θ))
  have hw0 : ∀ θ, w θ ≠ 0 := fun θ h0 => by
    have h1 : e.map (chartPolar H u θ) = H'.puncture :=
      H'.endChart.injOn (hsrc θ) hp' (h0.trans hp0'.symm)
    have h2 := congrArg H.endChart (e.map.injective (h1.trans e.map_puncture.symm))
    rw [chartPolar, H.endChart.right_inv (hpolt θ), hp0] at h2
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hu.1.ne') (Complex.exp_ne_zero _) h2
  have hw1 : ∀ θ, ‖w θ‖ < 1 := fun θ => by
    have := H'.endChart.map_source (hsrc θ)
    rwa [ht', mem_ball_zero_iff] at this
  have hwc : Continuous w := H'.endChart.continuousOn.comp_continuous
    (e.map.continuous.comp (H.endChart.continuousOn_symm.comp_continuous
      (show Continuous pol by fun_prop) hpolt)) hsrc
  -- the direction along the circle of radius `u` and its lift
  have hab := hgap.lt
  let dir : C(unitInterval, Circle) :=
    ⟨fun t => ⟨w (a + t * (b - a)) / ‖w (a + t * (b - a))‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw0 _))])⟩,
      Continuous.subtype_mk (Continuous.div (hwc.comp (by fun_prop))
        (Complex.continuous_ofReal.comp (continuous_norm.comp (hwc.comp (by fun_prop))))
        fun t => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 _))) _⟩
  have hdir : ∀ (t : unitInterval) (φ : ℝ), Circle.exp φ = dir t →
      e.map (chartPolar H u (a + t * (b - a))) = chartPolar H' ‖w (a + t * (b - a))‖ φ := by
    intro t φ hφ
    show _ = H'.endChart.symm (_ * Complex.exp ((φ : ℂ) * Complex.I))
    rw [← Circle.coe_exp, hφ]
    show _ = H'.endChart.symm (_ * (w (a + t * (b - a)) / ‖w (a + t * (b - a))‖))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 _)))]
    exact (H'.endChart.left_inv (hsrc _)).symm
  have hend : ∀ (t : unitInterval) (q : Fin (4 * k)),
      Circle.exp (a + t * (b - a)) = Circle.exp (H.angle q) →
      Circle.exp (H'.angle q) = dir t := by
    intro t q hq
    obtain ⟨hgI, hge⟩ := (hg q).2.2 u hu0
    refine Subtype.ext ?_
    show (Circle.exp (H'.angle q) : ℂ) = w (a + t * (b - a)) / ‖w (a + t * (b - a))‖
    have h1 : w (a + t * (b - a)) =
        (g q u : ℂ) * Complex.exp ((H'.angle q : ℂ) * Complex.I) := by
      show H'.endChart (e.map (chartPolar H u _)) = _
      rw [show chartPolar H u (a + t * (b - a)) = chartPolar H u (H.angle q) by
        rw [chartPolar, chartPolar, circleExp_eq_iff.1 hq], hge, chartPolar,
        H'.endChart.right_inv (mem_endChart_target H' ((norm_polar hgI.1.le).trans_lt hgI.2))]
    rw [h1, norm_polar hgI.1.le, Circle.coe_exp,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hgI.1.ne')]
  obtain ⟨hea, heb⟩ := hgap.exp_ends
  obtain ⟨hea', -⟩ := hgap'.exp_ends
  obtain ⟨Γ, hΓ, hΓ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts dir a'
    ((hend 0 p (by simpa using hea)).symm.trans hea'.symm)
  have hΓe : ∀ t, Circle.exp (Γ t) = dir t := fun t => congrFun hΓ t
  have hin : ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → ¬IsEndLift H' (Γ t) := by
    intro t ht hlift
    have h := (chartPolar_mem_curves_iff (H := H')
      ⟨norm_pos_iff.2 (hw0 (a + t * (b - a))), hw1 _⟩).2 hlift
    rw [← hdir t (Γ t) (hΓe t), hcurves, chartPolar_mem_curves_iff hu1] at h
    exact hgap.not_isEndLift ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h
  set G : ℝ → ℝ := IccExtend zero_le_one Γ
  have hG : ContinuousOn G (Icc 0 1) := (Γ.continuous.Icc_extend').continuousOn
  have hGval : ∀ t : unitInterval, G t = Γ t := fun t => IccExtend_val _ _ _
  have hG0 : G 0 = a' := (IccExtend_left _ _).trans hΓ0
  have hno : ∀ t ∈ Ioo (0 : ℝ) 1, ¬IsEndLift H' (G t) := fun t ht => by
    rw [hGval ⟨t, Ioo_subset_Icc_self ht⟩]
    exact hin _ ht
  have hG1 : G 1 = b' := by
    refine hgap'.eq_of_no_lift ?_ fun φ hφ hlift => ?_
    · simp only [G, IccExtend_right]
      rw [hΓe]
      exact (hend 1 p' (by simpa using heb)).symm
    · have hivt : φ ∈ G '' Ioo 0 1 := by
        rcases le_total a' (G 1) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, ← hG0] at hφ
          exact intermediate_value_Ioo zero_le_one hG hφ
        · rw [min_eq_right hle, max_eq_left hle, ← hG0] at hφ
          exact intermediate_value_Ioo' zero_le_one hG hφ
      obtain ⟨t, ht, rfl⟩ := hivt
      exact hno t ht hlift
  have hlifts : IsEndLift H' a' ∧ IsEndLift H' b' :=
    ⟨⟨p, hgap'.exp_ends.1⟩, ⟨p', hgap'.exp_ends.2⟩⟩
  set t₀ := (θ₀ - a) / (b - a)
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith [hθ₀.1]) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith [hθ₀.2])⟩
  have hθ : a + t₀ * (b - a) = θ₀ := by
    simp only [t₀]
    rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
    ring
  refine ⟨‖w θ₀‖, ⟨norm_pos_iff.2 (hw0 _), hw1 _⟩, G t₀, ⟨?_, ?_⟩, ?_⟩
  · by_contra hle
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₀.2.le
      (hG.mono (Icc_subset_Icc_left ht₀.1.le)) ⟨not_lt.1 hle, hG1.symm ▸ hgap'.lt.le⟩
    exact hno t ⟨ht₀.1.trans_le ht.1, ht.2.lt_of_ne fun h => hgap'.lt.ne' (by
      rw [← hG1, ← h, hte])⟩ (hte.symm ▸ hlifts.1)
  · by_contra hge
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₀.1.le
      (hG.mono (Icc_subset_Icc_right ht₀.2.le)) ⟨hG0.symm ▸ hgap'.lt.le, not_lt.1 hge⟩
    exact hno t ⟨ht.1.lt_of_ne' fun h => hgap'.lt.ne' (by rw [← hG0, ← h, hte]),
      ht.2.trans_lt ht₀.2⟩ (hte.symm ▸ hlifts.2)
  · have := hdir ⟨t₀, Ioo_subset_Icc_self ht₀⟩ (G t₀)
      ((congrArg Circle.exp (hGval ⟨t₀, Ioo_subset_Icc_self ht₀⟩)).trans (hΓe _))
    rwa [hθ] at this

end FloerTheory.BorderedUniqueness

end
