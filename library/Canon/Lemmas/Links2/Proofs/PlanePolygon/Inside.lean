import Canon.Lemmas.Jordan.Components
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Polygon

/-!
# The inside of a simple polygon

A point off a simple closed plane polygon lies in a bounded component of the complement exactly when
the polygon winds round it.

## Main statements

* `Published2.Links.PlanePolygon.mem_inside_iff`
-/

open Complex Set Canon.PlanePolygon

noncomputable section

namespace Published2.Links.PlanePolygon

variable {n : ℕ} {P : ℤ → ℂ} {a : ℂ}

/-- The logarithm of `(z - a) / (P 0 - a)` on the edge `j`, continued along the polygon. -/
def edgeLog (P : ℤ → ℂ) (a : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range j, log ((P ((i : ℤ) + 1) - a) / (P i - a)) + log ((z - a) / (P j - a))

/-- At the end of an edge the logarithms on it and on the next one agree. -/
theorem edgeLog_succ (j : ℕ) (h : P ((j : ℤ) + 1) ≠ a) :
    edgeLog P a (j + 1) (P ((j : ℤ) + 1)) = edgeLog P a j (P ((j : ℤ) + 1)) := by
  rw [edgeLog, Finset.sum_range_succ, edgeLog, Nat.cast_succ, div_self (sub_ne_zero.2 h), log_one,
    add_zero]

theorem ne_of_notMem (ha : a ∉ boundary n P) {i : ℕ} (hi : i < n) {z : ℂ} (hz : z ∈ edge P i) :
    z ≠ a := by
  rintro rfl
  exact ha (mem_boundary.2 ⟨i, ⟨by positivity, by exact_mod_cast hi⟩, hz⟩)

/-- The logarithms are those of `(z - a) / (P 0 - a)`. -/
theorem exp_edgeLog (ha : a ∉ boundary n P) {j : ℕ} (hj : j < n) {z : ℂ} (hz : z ≠ a) :
    exp (edgeLog P a j z) = (z - a) / (P 0 - a) := by
  induction j generalizing z with
  | zero =>
    have h0 : P 0 - a ≠ 0 := sub_ne_zero.2 (ne_of_notMem ha hj (left_mem_edge P _))
    simp [edgeLog, exp_log, sub_ne_zero.2 hz, h0]
  | succ j ih =>
    have h1 : P ((j : ℤ) + 1) ≠ a := ne_of_notMem ha (by omega : j < n) (right_mem_edge P _)
    have h2 := ih (by omega) h1
    have h3 := edgeLog_succ j h1
    rw [edgeLog, Nat.cast_succ, div_self (sub_ne_zero.2 h1), log_one, add_zero] at h3
    rw [edgeLog, exp_add, h3, h2, Nat.cast_succ,
      exp_log (div_ne_zero (sub_ne_zero.2 hz) (sub_ne_zero.2 h1)), div_mul_div_comm, mul_comm,
      mul_div_mul_right _ _ (sub_ne_zero.2 h1)]

/-- Once round the polygon the logarithm changes by the winding. -/
theorem edgeLog_last {m : ℕ} (hP : P (m + 1 : ℕ) = P 0) (ha : a ∉ boundary (m + 1) P) :
    edgeLog P a m (P ((m : ℤ) + 1)) = (winding (m + 1) P a : ℂ) * I := by
  have hne : ∀ i ∈ Finset.range (m + 1), P i - a ≠ 0 ∧ P ((i : ℤ) + 1) - a ≠ 0 := fun i hi =>
    ⟨sub_ne_zero.2 (ne_of_notMem ha (Finset.mem_range.1 hi) (left_mem_edge P _)),
      sub_ne_zero.2 (ne_of_notMem ha (Finset.mem_range.1 hi) (right_mem_edge P _))⟩
  have hre : ∑ i ∈ Finset.range (m + 1), Real.log ‖(P ((i : ℤ) + 1) - a) / (P i - a)‖ = 0 := by
    have h1 := Finset.sum_range_sub (fun i : ℕ => Real.log ‖P i - a‖) (m + 1)
    rw [hP, Nat.cast_zero, sub_self] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 (hne i hi).2) (norm_ne_zero_iff.2 (hne i hi).1),
      Nat.cast_succ]
  rw [edgeLog, ← Finset.sum_range_succ (fun i : ℕ => log ((P ((i : ℤ) + 1) - a) / (P i - a)))]
  refine Complex.ext ?_ ?_
  · simp only [re_sum, log_re, hre]
    simp
  · simp only [im_sum, log_im, winding, angle]
    simp

/-- A simple polygon that does not wind round `a` carries a continuous logarithm of `z - a`. -/
theorem hasLogOn_of_winding_eq_zero (h : IsSimple n P) (ha : a ∉ boundary n P)
    (h0 : winding n P a = 0) : ContinuousLog.HasLogOn (fun z => z - a) (boundary n P) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.three_le; omega⟩
  have hper : P ((m + 1 : ℕ) : ℤ) = P 0 := by simpa using h.periodic 0
  let φ : ℂ → ℂ := fun z =>
    if hz : ∃ j : ℕ, j < m + 1 ∧ ∃ s ∈ Ico (0 : ℝ) 1, pt P j s = z then edgeLog P a hz.choose z
    else 0
  have hφ' : ∀ j : ℕ, j < m + 1 → ∀ s ∈ Ico (0 : ℝ) 1, φ (pt P j s) = edgeLog P a j (pt P j s) := by
    intro j hj s hs
    have hz : ∃ i : ℕ, i < m + 1 ∧ ∃ t ∈ Ico (0 : ℝ) 1, pt P i t = pt P j s := ⟨j, hj, s, hs, rfl⟩
    obtain ⟨h1, t, ht, e⟩ := hz.choose_spec
    have h2 := (h.inj _ _ (by positivity) (by exact_mod_cast h1) (by positivity)
      (by exact_mod_cast hj) t ht s hs e).1
    have h3 : hz.choose = j := by exact_mod_cast h2
    show (if hz : _ then _ else _) = _
    rw [dif_pos hz, h3]
  have hφ : ∀ j : ℕ, j < m + 1 → ∀ z ∈ edge P j, φ z = edgeLog P a j z := by
    rintro j hj _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases hs1.lt_or_eq with hs | rfl
    · exact hφ' j hj s ⟨hs0, hs⟩
    have e1 : pt P j 1 = P ((j : ℤ) + 1) := by simp [pt]
    have hne : P ((j : ℤ) + 1) ≠ a := ne_of_notMem ha hj (right_mem_edge P _)
    rw [e1]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
    · have h1 := hφ' (j + 1) (by omega) 0 (by simp)
      have e2 : pt P ((j + 1 : ℕ) : ℤ) 0 = P ((j : ℤ) + 1) := by simp [pt]
      rw [e2] at h1
      rw [h1, edgeLog_succ j hne]
    · have h1 := hφ' 0 (by omega) 0 (by simp)
      have e2 : pt P ((0 : ℕ) : ℤ) 0 = P ((j : ℤ) + 1) := by simpa [pt] using hper.symm
      rw [e2] at h1
      rw [h1, edgeLog_last hper ha, h0, edgeLog]
      rw [Nat.cast_succ] at hper
      simp [hper, div_self (sub_ne_zero.2 (hper ▸ hne))]
  have hb : boundary (m + 1) P = ⋃ i : Fin (m + 1), edge P i := by
    ext q
    rw [mem_boundary, mem_iUnion]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, hi⟩
      lift i to ℕ using h0
      exact ⟨⟨i, by exact_mod_cast h1⟩, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, ⟨by positivity, by exact_mod_cast i.2⟩, hi⟩
  refine ⟨fun z => φ z + log (P 0 - a), ?_, fun z hz => ?_⟩
  · rw [hb]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (isCompact_edge P i).isClosed)
      fun i => ContinuousOn.add (ContinuousOn.congr ?_ (hφ i i.2)) continuousOn_const
    refine continuousOn_const.add fun z hz => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.clog (by fun_prop) (div_mem_slitPlane fun hs => ?_)
    refine ne_of_notMem ha i.2 ?_ rfl
    rw [edge_eq_segment] at hz ⊢
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hz hs
  · rw [hb, mem_iUnion] at hz
    obtain ⟨i, hi⟩ := hz
    have h1 : P 0 - a ≠ 0 :=
      sub_ne_zero.2 (ne_of_notMem ha (by omega : 0 < m + 1) (left_mem_edge P _))
    rw [exp_add, hφ i i.2 z hi, exp_edgeLog ha i.2 (ne_of_notMem ha i.2 hi), exp_log h1,
      div_mul_cancel₀ _ h1]

/-- **The inside of a simple polygon.** A point off a simple closed polygon is in a bounded
component of the complement exactly when the polygon winds round it. -/
theorem mem_inside_iff (h : IsSimple n P) (ha : a ∉ boundary n P) :
    a ∈ Jordan.inside (boundary n P) ↔ winding n P a ≠ 0 := by
  have hP : P n = P 0 := by simpa using h.periodic 0
  have hK : IsCompact (boundary n P) :=
    Finset.isCompact_biUnion _ fun i _ => isCompact_edge P i
  refine ⟨fun hi h0 => ?_, fun h0 => (Jordan.mem_inside_or_mem_outside ha).resolve_right
    fun ho => h0 ?_⟩
  · have h1 := Jordan.eq_zero_of_hasLogOn_zpow_mul hK ha hi.2 (h := fun _ => 1) continuousOn_const
      (fun _ _ => one_ne_zero) (d := 1) (by simpa using hasLogOn_of_winding_eq_zero h ha h0)
    exact one_ne_zero h1
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hray : ∀ t : ℝ, 0 ≤ t → ((|R| + 1 : ℝ) : ℂ) + t * 1 ∉ Metric.closedBall (0 : ℂ) R := by
      intro t ht hm
      rw [mem_closedBall_zero_iff, mul_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at hm
      linarith [le_abs_self R]
    have h2 : ((|R| + 1 : ℝ) : ℂ) ∈ Jordan.outside (boundary n P) :=
      Jordan.compl_closedBall_subset_outside hR (by simpa using hray 0 le_rfl)
    rw [winding_eq_of_isPreconnected hP (Jordan.isPreconnected_outside hK)
      (Jordan.disjoint_outside _) ho h2]
    exact winding_eq_zero_of_ray hP one_ne_zero fun t ht hm => hray t ht (hR hm)

end Published2.Links.PlanePolygon
