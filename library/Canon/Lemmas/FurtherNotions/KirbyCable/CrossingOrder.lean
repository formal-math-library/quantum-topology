/-
The order of the arcs of a component between the coupons.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideArcs

/-!
# The order of the arcs

The parameter of the tube grows along the arcs, and every crossing lies between two consecutive
arcs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.crossing_mem`: the parallels
  of the core cross the spheres of the cut.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsArcs.eq_succ`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsArcs.eq_castSucc`: the arcs
  before and behind a crossing.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

/-- A property that holds near the middle planes of the boxes holds in thin boxes. -/
theorem eventually_thin {K : Set (ℝ × ℝ)} (hK : IsCompact K) {P : ℝ × ℝ × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ K), P q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, P (ε * (x - 1 / 2), w) := by
  rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton] at h
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.1 h
  obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 hp
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε x hx w hw
  refine h (h' ?_) (hq.self_of_nhdsSet w hw)
  rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hε.1]
  have h1 : |x - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (mul_le_of_le_one_right hε.1.le h1).trans_lt hε.2

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} (C : S.Crossings)
  {i j : Fin C.count} {y : ℝ}

/-- The distance from the centre of the foot grows along the tube. -/
theorem strictMonoOn_dist (i : Fin C.count) (hy : y ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun x => C.dist i (0, y, x)) (Icc (C.lower i) (C.upper i)) := by
  have h := C.isCrossing i
  have hd : ∀ x ∈ Icc (C.lower i) (C.upper i), HasDerivAt (fun x => C.dist i (0, y, x))
      (fderiv ℝ (C.dist i) (0, y, x) (0, 0, 1)) x := fun x hx => by
    have h1 := (h.mem_trace.self_of_nhdsSet (0, y, x) ⟨rfl, hy, hx⟩).1.differentiableAt (by simp)
    exact h1.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((0 : ℝ), y, x)) x
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hd x (interior_subset hx)).deriv]
  exact h.deriv_pos y hy x (interior_subset hx)

/-- The parallels of the core cross the spheres of the cut. -/
theorem crossing_mem (i : Fin C.count) (hy : y ∈ Icc (0 : ℝ) 1) :
    C.crossing i y ∈ Ioo (C.lower i) (C.upper i) ∧
      C.dist i (0, y, C.crossing i y) = cutRadius (fun _ => S.radius) (C.handle i) (C.foot i) := by
  have h := C.isCrossing i
  have hc : ContinuousOn (fun x => C.dist i (0, y, x)) (Icc (C.lower i) (C.upper i)) :=
    fun x hx => ((h.mem_trace.self_of_nhdsSet (0, y, x) ⟨rfl, hy, hx⟩).1.continuousAt.comp
      (f := fun x : ℝ => ((0 : ℝ), y, x)) (by fun_prop)).continuousWithinAt
  have h1 : cutRadius (fun _ => S.radius) (C.handle i) (C.foot i) ∈
      (fun x => C.dist i (0, y, x)) '' Ioo (C.lower i) (C.upper i) :=
    intermediate_value_Ioo h.lt.le hc ⟨h.lower_lt y hy, h.lt_upper y hy⟩
  exact ⟨invFunOn_mem h1, invFunOn_eq h1⟩

/-- The parameters of the crossings along a parallel are in the order of the crossings. -/
theorem crossing_strictMono (hy : y ∈ Icc (0 : ℝ) 1) : StrictMono fun i => C.crossing i y :=
  fun i j h => (C.crossing_mem i hy).1.2.trans ((C.upper_lt i j h).trans (C.crossing_mem j hy).1.1)

/-- Two crossings with a common parameter are equal. -/
theorem eq_of_mem_Ioo {x : ℝ} (hi : x ∈ Ioo (C.lower i) (C.upper i))
    (hj : x ∈ Ioo (C.lower j) (C.upper j)) : i = j := by
  by_contra h
  obtain h | h := lt_or_gt_of_ne h
  · exact ((hi.2.trans (C.upper_lt i j h)).trans hj.1).false
  · exact ((hj.2.trans (C.upper_lt j i h)).trans hi.1).false

namespace IsArcs

variable {C} {r a b : AttachingMap → Bool → ℝ} {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ}
  (h : C.IsArcs r a b L) {k : Fin (C.count + 1)} {x z : ℝ}
include h

/-- The parameter grows along the arcs. -/
theorem strictMonoOn (k : Fin (C.count + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun z => L k (0, y, z)) (Icc 0 1) := by
  have hd : ∀ z, HasDerivAt (fun z => L k (0, y, z)) (fderiv ℝ (L k) (0, y, z) (0, 0, 1)) z :=
    fun z => ((h.contDiff k).differentiable (by simp) (0, y, z)).hasFDerivAt.comp_hasDerivAt
      (f := fun z : ℝ => ((0 : ℝ), y, z)) z
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z hz => ?_
  rw [(hd z).deriv]
  exact h.deriv_pos k y hy z (interior_subset hz)

/-- The arcs before a crossing. -/
theorem lt_crossing (hk : k ≤ i.castSucc) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    L k (0, y, z) < C.crossing i y := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin C.count, j.castSucc = k :=
    Fin.exists_castSucc_eq.2 (hk.trans_lt i.castSucc_lt_last).ne
  have h1 : L j.castSucc (0, y, 1) ∈ C.range (j.castSucc, true) y :=
    h.mem_range (j.castSucc, true) y hy 1 (by simp [endHeights]; norm_num)
  simp only [range, Fin.lastCases_castSucc] at h1
  exact (((h.strictMonoOn _ hy).monotoneOn hz ⟨zero_le_one, le_rfl⟩ hz.2).trans_lt h1.2).trans_le
    ((C.crossing_strictMono hy).monotone (Fin.castSucc_le_castSucc_iff.1 hk))

/-- The arcs behind a crossing. -/
theorem crossing_lt (hk : i.succ ≤ k) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    C.crossing i y < L k (0, y, z) := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin C.count, j.succ = k :=
    Fin.exists_succ_eq.2 ((Fin.succ_pos i).trans_le hk).ne'
  have h1 : L j.succ (0, y, 0) ∈ C.range (j.succ, false) y :=
    h.mem_range (j.succ, false) y hy 0 (by simp [endHeights]; norm_num)
  simp only [range, Fin.cases_succ] at h1
  exact (((C.crossing_strictMono hy).monotone (Fin.succ_le_succ_iff.1 hk)).trans_lt h1.1).trans_le
    ((h.strictMonoOn _ hy).monotoneOn ⟨le_rfl, zero_le_one⟩ hz hz.1)

/-- The arc behind a crossing begins there. -/
theorem eq_succ (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hu : L k (0, y, z) < C.upper i) (hc : C.crossing i y < L k (0, y, z)) : k = i.succ := by
  by_contra hk
  obtain hk | hk := lt_or_gt_of_ne hk
  · exact (h.lt_crossing (Fin.le_castSucc_iff.2 hk) hy hz).not_gt hc
  · obtain ⟨j, rfl⟩ : ∃ j : Fin C.count, j.succ = k :=
      Fin.exists_succ_eq.2 ((Fin.succ_pos i).trans hk).ne'
    exact ((C.upper_lt i j (Fin.succ_lt_succ_iff.1 hk)).trans
      ((C.crossing_mem j hy).1.1.trans (h.crossing_lt le_rfl hy hz))).not_gt hu

/-- The arc before a crossing ends there. -/
theorem eq_castSucc (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hl : C.lower i < L k (0, y, z)) (hc : L k (0, y, z) < C.crossing i y) : k = i.castSucc := by
  by_contra hk
  obtain hk | hk := lt_or_gt_of_ne hk
  · obtain ⟨j, rfl⟩ : ∃ j : Fin C.count, j.castSucc = k :=
      Fin.exists_castSucc_eq.2 (hk.trans i.castSucc_lt_last).ne
    exact ((h.lt_crossing le_rfl hy hz).trans ((C.crossing_mem j hy).1.2.trans
      (C.upper_lt j i (Fin.castSucc_lt_castSucc_iff.1 hk)))).not_gt hl
  · exact (h.crossing_lt (Fin.castSucc_lt_iff_succ_le.1 hk) hy hz).not_gt hc

end IsArcs

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

end
