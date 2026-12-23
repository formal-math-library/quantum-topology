/-
The domains of the torus with a finger.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Table

/-!
# The domains of the torus with a finger

A domain that misses the basepoint is given by its values on the two triangles and the lens.  These
determine its corners, its values at the puncture and its index.

## Main definitions

* `BorderedFloer.FingerTorus.generator`: the three generators.
* `BorderedFloer.FingerTorus.domain`: the domain with given values.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open scoped Real

namespace BorderedFloer.FingerTorus

/-! ### Generators -/

/-- A small angle other than zero is not a whole turn. -/
theorem exp_ne_one {x : ℝ} (h0 : x ≠ 0) (h : |x| < 2 * π) : Circle.exp x ≠ 1 := fun e =>
  h0 (eq_of_exp_eq (e.trans Circle.exp_zero.symm) (by rwa [sub_zero]))

/-- The angles of the crossings are not zero. -/
theorem exp_crossing_ne_one :
    Circle.exp (π / 2) ≠ 1 ∧ Circle.exp (-1) ≠ 1 ∧ Circle.exp (3 * π / 2) ≠ 1 := by
  have hπ := Real.pi_gt_three
  exact ⟨exp_ne_one (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩),
    exp_ne_one (by norm_num) (abs_lt.2 ⟨by linarith, by linarith⟩),
    exp_ne_one (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

/-- The puncture is off the circle. -/
theorem puncture_notMem : fingerTorus.puncture ∉ fingerTorus.betaSet := fun h => by
  have h1 : (1 : Circle) = Circle.exp (-((1 : Circle) : ℂ).re) := (mem_curves _).2.1 h
  rw [Circle.coe_one, Complex.one_re] at h1
  exact exp_crossing_ne_one.2.1 h1.symm

/-- A crossing is a generator. -/
def generator (c : Fin 3) : fingerTorus.Generator :=
  ⟨{crossingPoint c}, by
    have h := (mem_inter_iff _).2 ⟨c, rfl⟩
    refine ⟨singleton_subset_iff.2 ⟨⟨h.1, fun h0 => ?_⟩, h.2⟩, fun j => ?_, fun i => i.elim0,
      fun i => subsingleton_singleton.anti inter_subset_left⟩
    · exact puncture_notMem ((show crossingPoint c = fingerTorus.puncture from h0) ▸ h.2)
    · obtain ⟨j', hj⟩ := mem_iUnion.1 h.2
      exact ⟨_, ⟨rfl, hj⟩, fun _ h => h.1⟩⟩

/-- These are the generators. -/
theorem generator_bijective : Function.Bijective generator := by
  refine ⟨fun c d h => crossingPoint_injective (singleton_injective (congrArg Subtype.val h)),
    fun x => ?_⟩
  obtain ⟨a, ⟨ha, -⟩, huniq⟩ := x.2.2.1 (0 : Fin 1)
  obtain ⟨c, hc⟩ := (mem_inter_iff a).1 ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩
  refine ⟨c, Subtype.ext (eq_singleton_iff_unique_mem.2 ⟨hc ▸ ha, fun b hb => ?_⟩).symm⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 hb).2
  exact (huniq b ⟨hb, hj⟩).trans hc.symm

/-- The arcs of the generators. -/
theorem occupied_generator (c : Fin 3) :
    fingerTorus.occupied (generator c) = (![{0}, {1}, {0}] : Fin 3 → Finset (Fin 2)) c := by
  classical
  obtain ⟨e0, e1, e2⟩ := exp_crossing_ne_one
  have h0 : ∀ i, i ∈ fingerTorus.occupied (generator c) ↔
      crossingPoint c ∈ range (coordinateCircle i) := fun i => by
    rw [AnalyticBorderedDiagram.occupied, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
    exact singleton_inter_nonempty
  have h1 : crossingPoint c ∈ range (coordinateCircle 0) ↔ (crossingPoint c).2 = 1 :=
    Set.ext_iff.1 (range_horizontal 1) _
  have h2 : crossingPoint c ∈ range (coordinateCircle 1) ↔ (crossingPoint c).1 = 1 :=
    Set.ext_iff.1 (range_vertical 1) _
  ext i
  rw [h0]
  fin_cases i <;> fin_cases c
  · exact iff_of_true (h1.2 rfl) (by decide)
  · exact iff_of_false (fun h => e1 (h1.1 h)) (by decide)
  · exact iff_of_true (h1.2 rfl) (by decide)
  · exact iff_of_false (fun h => e0 (h2.1 h)) (by decide)
  · exact iff_of_true (h2.2 rfl) (by decide)
  · exact iff_of_false (fun h => e2 (h2.1 h)) (by decide)

/-! ### Domains -/

/-- The domain with given values on the two triangles and the lens. -/
def domain (v : Fin 3 → ℤ) : fingerTorus.Surface → ℤ := table.spread v

variable {v : Fin 3 → ℤ}

/-- Its value in a region. -/
theorem domain_apply {o : Option (Fin 3)} {a : AngleTorus} (ha : a ∈ proj '' piece o) :
    domain v a = o.elim 0 v := by
  cases o with
  | some k => exact table.spread_apply v (n := k) ha
  | none => exact dif_neg fun ⟨k, hk⟩ => Option.some_ne_none k (eq_of_mem_image hk ha)

/-- It vanishes on the curves. -/
theorem domain_eq_zero {a : fingerTorus.Surface}
    (ha : a ∈ fingerTorus.alphaSet ∪ fingerTorus.betaSet) : domain v a = 0 :=
  dif_neg fun ⟨k, hk⟩ => compl_curves.ge (mem_iUnion.2 ⟨some k, hk⟩) ha

/-- It is constant on the regions. -/
theorem domain_eq_on_regions (a : fingerTorus.Surface)
    (ha : a ∉ fingerTorus.alphaSet ∪ fingerTorus.betaSet) (b : fingerTorus.Surface)
    (hb : b ∈ connectedComponentIn (fingerTorus.alphaSet ∪ fingerTorus.betaSet)ᶜ a) :
    domain v b = domain v a := by
  obtain ⟨o, ho⟩ := mem_iUnion.1 (compl_curves.subset ha)
  exact (domain_apply ((connectedComponentIn_eq ho).subset hb)).trans (domain_apply ho).symm

section Function

variable {n : fingerTorus.Surface → ℤ}
  (hn : ∀ a ∉ fingerTorus.alphaSet ∪ fingerTorus.betaSet,
    ∀ b ∈ connectedComponentIn (fingerTorus.alphaSet ∪ fingerTorus.betaSet)ᶜ a, n b = n a)
  (hb : ∀ a ∈ fingerTorus.baseRay, n a = 0)
include hn

/-- A function on the regions has one value in each. -/
theorem eq_of_mem_region {o : Option (Fin 3)} {a b : AngleTorus} (h : a ∈ proj '' piece o)
    (h' : b ∈ proj '' piece o) : n a = n b :=
  hn b (compl_curves.ge (mem_iUnion.2 ⟨o, h'⟩)) a ((connectedComponentIn_eq h').ge h)

include hb

/-- Every function on the regions that misses the basepoint and the curves is one of these. -/
theorem exists_eq_domain (h0 : ∀ a ∈ fingerTorus.alphaSet ∪ fingerTorus.betaSet, n a = 0) :
    ∃ v, n = domain v := by
  choose z hz using piece_nonempty
  refine ⟨fun k => n (proj (z (some k))), funext fun a => ?_⟩
  by_cases ha : a ∈ fingerTorus.alphaSet ∪ fingerTorus.betaSet
  · rw [h0 a ha, domain_eq_zero ha]
  · obtain ⟨o, ho⟩ := mem_iUnion.1 (compl_curves.subset ha)
    refine Eq.trans ?_ (domain_apply ho).symm
    cases o with
    | some k => exact eq_of_mem_region hn ho ⟨_, hz _, rfl⟩
    | none =>
      obtain ⟨w, hw⟩ := baseRay_nonempty
      exact (eq_of_mem_region hn ho (baseRay_subset hw)).trans (hb w hw)

end Function

/-- **The diagram is provincially admissible**: both triangles touch the puncture, and the lens
meets no other region but them. -/
theorem isProvinciallyAdmissible : fingerTorus.IsProvinciallyAdmissible := by
  intro n hn h0 _ a ha
  have hr := FloerAnalysis.DomainBoundary.eq_on_regions_of_isPeriodicDomain hn
  have hs : ∀ j, n (fingerTorus.sectorPoint j) = 0 := fun j => by
    refine h0 _ ⟨?_, fun h => fingerTorus.sectorPoint_notMem j (Or.inl h)⟩
    rw [sectorPoint_eq]
    refine fingerTorus.endChart.map_target ?_
    rw [fingerTorus.endChart_spec.2.2.1, mem_ball_zero_iff, (polar_spec (by norm_num) _).2.2]
    norm_num
  have h1 : ∀ j {b : AngleTorus}, b ∈ proj '' piece (sector j) → n b = 0 := fun j b hb =>
    (eq_of_mem_region hr hb (sectorPoint_mem j)).trans (hs j)
  obtain ⟨o, ho⟩ := mem_iUnion.1 (compl_curves.subset ha)
  match o, ho with
  | none, ho => exact h1 0 ho
  | some 0, ho => exact h1 1 ho
  | some 1, ho => exact h1 2 ho
  | some 2, ho =>
    have h := FloerAnalysis.DomainBoundary.alternatingSum_eq_zero hn ((mem_inter_iff _).2 ⟨0, rfl⟩)
      (FloerAnalysis.CornerChart.isCrossingChart_onUniv (isStraightening_crossingChart 0).target_eq
        (isStraightening_crossingChart 0).mem_source (isStraightening_crossingChart 0).map_self
        (crossingChart_axes 0))
    have h2 : ∀ j, (crossingChart 0).symm ((1 + Complex.I) / 2 * Complex.I ^ j.val) ∈
        proj '' piece (quarter 0 j) := crossingChart_quarter 0
    have h3 : n ((crossingChart 0).symm ((1 + Complex.I) / 2 * Complex.I ^ (0 : ZMod 4).val)) -
        n ((crossingChart 0).symm ((1 + Complex.I) / 2 * Complex.I ^ (1 : ZMod 4).val)) +
        n ((crossingChart 0).symm ((1 + Complex.I) / 2 * Complex.I ^ (2 : ZMod 4).val)) -
        n ((crossingChart 0).symm ((1 + Complex.I) / 2 * Complex.I ^ (3 : ZMod 4).val)) = 0 := h
    rw [h1 0 (h2 1), h1 1 (h2 2), h1 0 (h2 3), eq_of_mem_region hr (h2 0) ho] at h3
    simpa using h3

/-- The alternating sum of the values round a crossing. -/
def jump (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 2 + v 0, v 1 - v 0, -(v 2 + v 1)]

/-- The corners of a domain. -/
theorem hasCornerJumps_domain {c d : Fin 3} :
    IndexAdditivity.HasCornerJumps (domain v) (generator c) (generator d) ↔
      ∀ e, jump v e = (if e = c then 1 else 0) - if e = d then 1 else 0 := by
  classical
  have hsum : ∀ e, FloerAnalysis.CornerChart.alternatingSum (domain v)
      (FloerAnalysis.CornerChart.onUniv (crossingChart e)) = jump v e := fun e => by
    refine (table.alternatingSum_eq v e).trans ?_
    fin_cases e
    · show v 2 - 0 + v 0 - 0 = v 2 + v 0
      ring
    · show v 1 - 0 + 0 - v 0 = v 1 - v 0
      ring
    · show 0 - v 2 + 0 - v 1 = -(v 2 + v 1)
      ring
  have hind : ∀ c e, (generator c).1.indicator (1 : fingerTorus.Surface → ℤ) (crossingPoint e) =
      if e = c then 1 else 0 := fun c e =>
    (indicator_apply _ _ _).trans (if_congr crossingPoint_injective.eq_iff rfl rfl)
  constructor
  · intro h e
    obtain ⟨Ψ, hΨ, hax, he⟩ := h (crossingPoint e) ((mem_inter_iff _).2 ⟨e, rfl⟩)
    rw [hind, hind] at he
    rw [← he, ← hsum]
    exact FloerAnalysis.CornerChart.alternatingSum_eq_of_isStraightening domain_eq_on_regions
      one_ne_zero one_ne_zero (isStraightening_crossingChart e) hΨ (crossingChart_axes e) hax
  · intro h p hp
    obtain ⟨e, rfl⟩ := (mem_inter_iff p).1 hp
    exact ⟨crossingChart e, isStraightening_crossingChart e, crossingChart_axes e,
      (hsum e).trans ((h e).trans (congrArg₂ _ (hind c e).symm (hind d e).symm))⟩

/-- The Euler measure of a domain and its means round the crossings. -/
theorem measures_domain : fingerTorus.eulerMeasure (domain v) = (v 2 : ℚ) / 2 ∧
    ∀ c, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => fingerTorus.alphaSet)
      (fun _ : Fin 1 => fingerTorus.betaSet) (domain v) (crossingPoint c) =
        (![(v 2 + v 0 : ℚ) / 4, (v 0 + v 1 : ℚ) / 4, (v 1 + v 2 : ℚ) / 4] : Fin 3 → ℚ) c := by
  constructor
  · have hc : ∀ n, table.corners n = 2 := fun n => by
      show {e : Fin 3 × ZMod 4 | quarter e.1 e.2 = some n}.ncard = 2
      rw [ncard_eq_toFinset_card']
      revert n
      decide
    have hs : ∀ j : Fin (4 * 1 + 1), domain v (fingerTorus.sectorPoint j) = (sector j).elim 0 v :=
      fun j => domain_apply (sectorPoint_mem j)
    rw [AnalyticBorderedDiagram.eulerMeasure]
    simp only [hs]
    refine (congrArg (· - _) (table.eulerMeasure_eq v)).trans ?_
    simp only [hc, Fin.sum_univ_three]
    rw [show ∑ q : Fin (4 * 1), ((((sector q.castSucc).elim 0 v : ℤ) : ℚ) +
      ((sector q.succ).elim 0 v : ℤ)) = (0 + v 0) + (v 0 + v 1) + (v 1 + 0) + (0 + 0) from
        (Fin.sum_univ_four _).trans (by simp [sector])]
    push_cast
    ring
  · intro c
    refine (table.pointMeasureAt_eq v c).trans ?_
    rw [show ∑ j, table.quarterValue v c j = table.quarterValue v c 0 + table.quarterValue v c 1 +
      table.quarterValue v c 2 + table.quarterValue v c 3 from Fin.sum_univ_four _]
    fin_cases c
    · show (((v 2 + 0 + v 0 + 0 : ℤ)) : ℚ) / 4 = (v 2 + v 0 : ℚ) / 4
      push_cast
      ring
    · show (((v 1 + 0 + 0 + v 0 : ℤ)) : ℚ) / 4 = (v 0 + v 1 : ℚ) / 4
      push_cast
      ring
    · show (((0 + v 2 + 0 + v 1 : ℤ)) : ℚ) / 4 = (v 1 + v 2 : ℚ) / 4
      push_cast
      ring

end BorderedFloer.FingerTorus
