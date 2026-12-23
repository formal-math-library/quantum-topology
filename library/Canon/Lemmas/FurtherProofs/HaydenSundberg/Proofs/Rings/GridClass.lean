/-
The link of a grid diagram is in the class of its polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunsAlong
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Rings.GridCells
import Canon.Lemmas.Tangle.StrandLinking

/-!
# The class of the link of a grid diagram

The standard curves of a grid diagram run along the polygons of its components: at a marking they
cross the plane upwards or downwards, over a column or below a row they advance with the edge.

## Main results

* `FurtherProofs.HaydenSundberg.exists_runsAlong_strand`: the curves run along the polygons.
* `FurtherProofs.HaydenSundberg.exists_isRoundedWithin_link`: the link is in their class.
-/

open Real Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.HaydenSundberg

open Canon Knot.PolygonChain

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (G : GridDiagram n) (b : Fin n) {k : ℤ}

/-- The strand near a marking. -/
theorem strand_near {s : ℝ} (hs : s ∈ Ioo ((k : ℝ) / 2 - 1 / 2) (k / 2 + 1 / 2)) :
    G.strand b s = gridCorner G b k +
      smoothTransition (2 * s - k) • (gridCorner G b (k + 1) - gridCorner G b k) +
      (smoothTransition (2 * s - k + 1) - 1) • (gridCorner G b k - gridCorner G b (k - 1)) +
      sin (2 * π * s) • upward := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := even_two_mul m
    have ho : Odd (2 * m - 1) := he.sub_odd odd_one
    rw [G.strand_eventuallyEq_fst b m ⟨by push_cast at hs; linarith [hs.1],
      by push_cast at hs; linarith [hs.2]⟩]
    have e1 : (G.componentPerm ^ m) b = cornerColumn G b (2 * m) := by
      simp [cornerColumn]
    have e2 : (G.componentPerm ^ (m - 1)) b = cornerColumn G b (2 * m - 1) := by
      simp only [cornerColumn]
      congr 2
      omega
    have e3 : cornerRow G b (2 * m) = cornerRow G b (2 * m - 1) := by
      have := cornerRow_add_one_of_odd G b ho
      rwa [sub_add_cancel] at this
    rw [e1, e2]
    ext i
    fin_cases i
    · simp [gridCorner, upward, cornerColumn_of_even G b he, mul_sub]
      ring
    · simp [gridCorner, upward, cornerRow_of_odd G b he.add_one, cornerColumn_of_even G b he,
        ← e3, cornerRow_of_even G b he, mul_sub]
      ring
    · simp [gridCorner, upward]
  · have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
    have he : Even (2 * m) := even_two_mul m
    rw [G.strand_eventuallyEq_snd b m ⟨by push_cast at hs; linarith [hs.1],
      by push_cast at hs; linarith [hs.2]⟩]
    have e1 : (G.componentPerm ^ m) b = cornerColumn G b (2 * m + 1) := by
      simp only [cornerColumn]
      congr 2
      omega
    rw [e1]
    ext i
    fin_cases i
    · simp [gridCorner, upward, cornerColumn_of_odd G b ho, cornerColumn_of_even G b he, mul_sub]
      ring_nf
    · simp [gridCorner, upward, cornerRow_add_one_of_odd G b ho, cornerRow_of_odd G b ho,
        cornerRow_of_even G b he, cornerColumn_of_even G b he, mul_sub]
      ring_nf
    · simp [gridCorner, upward]


/-- The velocity of the strand near a marking. -/
theorem hasDerivAt_strand {s : ℝ} (hs : s ∈ Ioo ((k : ℝ) / 2 - 1 / 2) (k / 2 + 1 / 2)) :
    HasDerivAt (G.strand b)
      ((2 * deriv smoothTransition (2 * s - k)) • (gridCorner G b (k + 1) - gridCorner G b k) +
        (2 * deriv smoothTransition (2 * s - k + 1)) •
          (gridCorner G b k - gridCorner G b (k - 1)) +
        (2 * π * cos (2 * π * s)) • upward) s := by
  have hst : ∀ c : ℝ, HasDerivAt (fun s : ℝ => smoothTransition (2 * s - c))
      (2 * deriv smoothTransition (2 * s - c)) s := fun c => by
    have h1 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (2 * s - c)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 2 * s - c) 2 s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const c
    rw [mul_comm]
    exact h1.comp s h2
  have h1 := (hst k).smul_const (gridCorner G b (k + 1) - gridCorner G b k)
  have h2 := ((hst (k - 1)).sub_const 1).smul_const (gridCorner G b k - gridCorner G b (k - 1))
  have h3 : HasDerivAt (fun s => sin (2 * π * s) • upward)
      ((2 * π * cos (2 * π * s)) • upward) s := by
    have h := ((hasDerivAt_id' s).const_mul (2 * π)).sin.smul_const upward
    rwa [mul_one, mul_comm (cos _)] at h
  have h4 := ((h1.const_add (gridCorner G b k)).add h2).add h3
  simp only [show ∀ x : ℝ, x - ((k : ℝ) - 1) = x - k + 1 from fun x => by ring] at h4
  exact h4.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
    fun u hu => strand_near G b hu)


/-- The times at which the strand passes from one cell to the next. -/
def cornerTime (τ : ℝ) (j : ℤ) : ℝ := ((j / 2 : ℤ) : ℝ) / 2 + if Even j then -τ else τ

/-- The beginning of the passage at a marking. -/
theorem cornerTime_two_mul (τ : ℝ) (k : ℤ) : cornerTime τ (2 * k) = k / 2 - τ := by
  rw [cornerTime, if_pos (even_two_mul k), show 2 * k / 2 = k by omega, sub_eq_add_neg]

/-- The end of the passage at a marking. -/
theorem cornerTime_two_mul_add_one (τ : ℝ) (k : ℤ) : cornerTime τ (2 * k + 1) = k / 2 + τ := by
  rw [cornerTime, if_neg (by simp), show (2 * k + 1) / 2 = k by omega]

/-- The height of the strand as seen from a marking. -/
theorem sin_two_pi_mul_eq (k : ℤ) (s : ℝ) :
    sin (2 * π * s) = (if Even k then 1 else -1) * sin (2 * π * (s - k / 2)) ∧
      cos (2 * π * s) = (if Even k then 1 else -1) * cos (2 * π * (s - k / 2)) := by
  have h : 2 * π * s = 2 * π * (s - k / 2) + k * π := by ring
  rw [h]
  generalize 2 * π * (s - k / 2) = x
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), one_mul, one_mul]
    have : ((2 * m : ℤ) : ℝ) * π = m * (2 * π) := by push_cast; ring
    rw [this, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (by simp)]
    have : x + ((2 * m + 1 : ℤ) : ℝ) * π = x + π + m * (2 * π) := by push_cast; ring
    rw [this, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_add_pi, cos_add_pi]
    simp

/-- The strand is in the cells in turn. -/
theorem strand_mem_cornerCell {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 8)
    (hn : n * smoothTransition (2 * τ) ≤ 1 / 4)
    (hn' : n * (1 - smoothTransition (1 - 2 * τ)) ≤ 1 / 4) (j : ℤ) {s : ℝ}
    (hs : s ∈ Icc (cornerTime τ j) (cornerTime τ (j + 1))) :
    G.strand b s ∈ cornerCell G b (sin (2 * π * τ)) j := by
  have hfin : ∀ (i j : Fin n) {x : ℝ}, 0 ≤ x → n * x ≤ 1 / 4 → |x * ((i : ℝ) - j)| ≤ 1 / 4 :=
    fun i j x hx h => by
      have h1 : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      have h2 : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
      have h3 : (0 : ℝ) ≤ i := by positivity
      have h4 : (0 : ℝ) ≤ j := by positivity
      rw [abs_le]
      constructor <;> nlinarith
  have hπ := pi_pos
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [cornerTime_two_mul, cornerTime_two_mul_add_one] at hs
    have h : (2 * k) / 2 = k := by omega
    simp only [cornerCell, h, if_pos (even_two_mul k)]
    rw [strand_near G b (k := k) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have hz := sin_le_one (2 * π * s)
    have hz' := neg_one_le_sin (2 * π * s)
    rcases le_total s (k / 2) with h1 | h1
    · rw [smoothTransition.zero_of_nonpos (by linarith)]
      have hx : n * (1 - smoothTransition (2 * s - k + 1)) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (smoothTransition.monotone
          (by linarith [hs.1])) 1) (by positivity)).trans hn'
      have hx0 := sub_nonneg.2 (smoothTransition.le_one (2 * s - k + 1))
      have a0 := abs_le.1 (hfin (cornerColumn G b k) (cornerColumn G b (k - 1)) hx0 hx)
      have a1 := abs_le.1 (hfin (cornerRow G b k) (cornerRow G b (k - 1)) hx0 hx)
      intro i
      fin_cases i <;> simp [gridCorner, upward] <;> constructor <;>
        linarith [a0.1, a0.2, a1.1, a1.2]
    · rw [smoothTransition.one_of_one_le (x := 2 * s - k + 1) (by linarith)]
      have hx : n * smoothTransition (2 * s - k) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith [hs.2]))
          (by positivity)).trans hn
      have hx0 := smoothTransition.nonneg (2 * s - k)
      have a0 := abs_le.1 (hfin (cornerColumn G b (k + 1)) (cornerColumn G b k) hx0 hx)
      have a1 := abs_le.1 (hfin (cornerRow G b (k + 1)) (cornerRow G b k) hx0 hx)
      intro i
      fin_cases i <;> simp [gridCorner, upward] <;> constructor <;>
        linarith [a0.1, a0.2, a1.1, a1.2]
  · have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [cornerTime_two_mul_add_one, h2, cornerTime_two_mul] at hs
    push_cast at hs
    have h : (2 * k + 1) / 2 = k := by omega
    have h1 : ¬Even (2 * k + 1) := by simp
    simp only [cornerCell, h, if_neg h1]
    rw [strand_near G b (k := k) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      smoothTransition.one_of_one_le (x := 2 * s - k + 1) (by linarith [hs.1])]
    -- the height
    have hz : sin (2 * π * τ) ≤ sin (2 * π * (s - k / 2)) := by
      rcases le_total (2 * π * (s - k / 2)) (π / 2) with h3 | h3
      · exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) h3 (by nlinarith [hs.1])
      · rw [← sin_pi_sub (2 * π * (s - k / 2))]
        exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith [hs.2])
    have hz1 := sin_le_one (2 * π * (s - k / 2))
    -- between the ends
    have hmix : ∀ u v : ℝ, u + smoothTransition (2 * s - k) * (v - u) ∈ Icc (min u v) (max u v) :=
      fun u v => by
        have h0 := smoothTransition.nonneg (2 * s - k)
        have h1 := smoothTransition.le_one (2 * s - k)
        rcases le_total u v with h | h
        · rw [min_eq_left h, max_eq_right h]
          constructor <;> nlinarith
        · rw [min_eq_right h, max_eq_left h]
          constructor <;> nlinarith
    rw [(sin_two_pi_mul_eq k s).1]
    split_ifs <;> intro i <;> fin_cases i
    · simpa [upward] using hmix (gridCorner G b k 0) (gridCorner G b (k + 1) 0)
    · simpa [upward] using hmix (gridCorner G b k 1) (gridCorner G b (k + 1) 1)
    · simpa [upward, gridCorner] using ⟨hz, hz1⟩
    · simpa [upward] using hmix (gridCorner G b k 0) (gridCorner G b (k + 1) 0)
    · simpa [upward] using hmix (gridCorner G b k 1) (gridCorner G b (k + 1) 1)
    · simpa [upward, gridCorner] using ⟨hz1, hz⟩


/-- On two cells in a row the strand advances as both edges do. -/
theorem exists_strand_advances {τ c : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 8) (hc : 0 < c)
    (hst : ∀ x ∈ Icc (2 * τ) (1 - 2 * τ), c ≤ deriv smoothTransition x) (j : ℤ) :
    ∃ w : E3, 0 < ⟪cornerVertex G b (j + 1) - cornerVertex G b j, w⟫_ℝ ∧
      0 < ⟪cornerVertex G b (j + 2) - cornerVertex G b (j + 1), w⟫_ℝ ∧
      ∀ s ∈ Icc (cornerTime τ j) (cornerTime τ (j + 2)), 0 < ⟪deriv (G.strand b) s, w⟫_ℝ := by
  have hπ := pi_pos
  obtain ⟨hu, hcu⟩ := inner_upward G b
  have hd0 : ∀ x, 0 ≤ deriv smoothTransition x := fun x => smoothTransition.monotone.deriv_nonneg
  -- the height at a marking
  have hcos : ∀ (k : ℤ) (s : ℝ), |s - k / 2| ≤ τ → 0 < cos (2 * π * (s - k / 2)) := fun k s h => by
    rw [abs_le] at h
    exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  -- the velocity along an edge with a slope
  have hedge : ∀ (k : ℤ) (s σ : ℝ), |σ| ≤ 1 → s ∈ Icc (k / 2 + τ : ℝ) ((k + 1) / 2 - τ) →
      0 < ⟪deriv (G.strand b) s, gridCorner G b (k + 1) - gridCorner G b k +
        (σ * (c / (2 * π))) • upward⟫_ℝ := fun k s σ hσ hs => by
    rw [(hasDerivAt_strand G b (k := k) ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu,
      hcu, inner_gridCorner_sub]
    have h1 := hst (2 * s - k) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := one_le_inner_gridCorner_sub G b (k := k)
    have h3 : |cos (2 * π * s) * σ| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) hσ
    have h4 : 2 * π * cos (2 * π * s) * (σ * (c / (2 * π)) * 1) = c * (cos (2 * π * s) * σ) := by
      field_simp
    have h5 : c * 1 ≤ deriv smoothTransition (2 * s - k) *
        ⟪gridCorner G b (k + 1) - gridCorner G b k, gridCorner G b (k + 1) - gridCorner G b k⟫_ℝ :=
      mul_le_mul h1 h2 zero_le_one (hd0 _)
    have h6 := (abs_le.1 h3).1
    nlinarith
  have hpos : 0 < c / (2 * π) := by positivity
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · refine ⟨gridCorner G b (k + 1) - gridCorner G b k +
      ((if Even k then 1 else -1) * (c / (2 * π))) • upward, ?_, ?_, fun s hs => ?_⟩
    · rw [(cornerVertex_sub G b k).1]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, hcu]
      split_ifs <;> linarith
    · rw [(cornerVertex_sub G b k).2]
      simp only [inner_add_right, real_inner_smul_right, hcu]
      linarith [one_le_inner_gridCorner_sub G b (k := k)]
    · rw [show 2 * k + 2 = 2 * (k + 1) by ring, cornerTime_two_mul, cornerTime_two_mul] at hs
      push_cast at hs
      rcases le_total (k / 2 + τ : ℝ) s with h | h
      · exact hedge k s _ (by split_ifs <;> simp) ⟨h, hs.2⟩
      · rw [(hasDerivAt_strand G b (k := k) ⟨by linarith [hs.1], by linarith⟩).deriv,
          (sin_two_pi_mul_eq k s).2]
        have h1 := hcos k s (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)
        have h2 := one_le_inner_gridCorner_sub G b (k := k)
        have h3 := mul_nonneg (hd0 (2 * s - k)) (zero_le_one.trans h2)
        have h4 := mul_pos h1 hpos
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu,
          hcu, inner_gridCorner_sub]
        split_ifs <;> nlinarith
  · refine ⟨gridCorner G b (k + 1) - gridCorner G b k +
      ((if Even k then -1 else 1) * (c / (2 * π))) • upward, ?_, ?_, fun s hs => ?_⟩
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, (cornerVertex_sub G b k).2]
      simp only [inner_add_right, real_inner_smul_right, hcu]
      linarith [one_le_inner_gridCorner_sub G b (k := k)]
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
        (cornerVertex_sub G b (k + 1)).1]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, hcu,
        Int.even_add_one]
      split_ifs <;> first | contradiction | linarith
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, cornerTime_two_mul_add_one,
        cornerTime_two_mul_add_one] at hs
      push_cast at hs
      rcases le_total s ((k + 1) / 2 - τ : ℝ) with h | h
      · exact hedge k s _ (by split_ifs <;> simp) ⟨hs.1, h⟩
      · rw [(hasDerivAt_strand G b (k := k + 1) ⟨by push_cast; linarith,
          by push_cast; linarith [hs.2]⟩).deriv, (sin_two_pi_mul_eq (k + 1) s).2]
        have h1 := hcos (k + 1) s (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩)
        have h2 := one_le_inner_gridCorner_sub G b (k := k)
        have h3 := mul_nonneg (hd0 (2 * s - (k + 1 : ℤ) + 1)) (zero_le_one.trans h2)
        have h4 := mul_pos h1 hpos
        have h5 : ⟪gridCorner G b (k + 1 + 1) - gridCorner G b (k + 1),
            gridCorner G b (k + 1) - gridCorner G b k⟫_ℝ = 0 := by
          rw [real_inner_comm]
          have := inner_gridCorner_sub G b (k := k + 1)
          rwa [add_sub_cancel_right] at this
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu,
          hcu, add_sub_cancel_right, h5, Int.even_add_one]
        split_ifs <;> first | contradiction | nlinarith


open FarFloer.HaydenSundberg in
/-- **The strands run along their polygons**, in cells that only depend on the diagram. -/
theorem exists_runsAlong_strand : ∃ z ∈ Ioc (0 : ℝ) 1, ∀ (b : Fin n) (N : ℕ), 0 < N →
    (G.componentPerm ^ (N : ℤ)) b = b → ∀ s₀ : ℝ, ∃ e : ℤ → ℝ,
      RunsAlong (4 * N) (cornerVertex G b) (cornerCell G b z) e
        fun t => G.strand b (N * ((2 * π)⁻¹ * t) + s₀) := by
  have hπ := pi_pos
  have hcont : Continuous smoothTransition := smoothTransition.continuous
  obtain ⟨τ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ : ∃ τ : ℝ, (((n * smoothTransition (2 * τ) < 1 / 4 ∧
      n * (1 - smoothTransition (1 - 2 * τ)) < 1 / 4)) ∧ τ < 1 / 8) ∧ 0 < τ := by
    have a1 : ∀ᶠ τ : ℝ in nhds 0, n * smoothTransition (2 * τ) < 1 / 4 :=
      (Continuous.tendsto (by fun_prop) 0).eventually_lt_const
        (by simp [smoothTransition.zero])
    have a2 : ∀ᶠ τ : ℝ in nhds 0, n * (1 - smoothTransition (1 - 2 * τ)) < 1 / 4 :=
      (Continuous.tendsto (by fun_prop) 0).eventually_lt_const
        (by simp [smoothTransition.one])
    exact ((((a1.and a2).and (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨c, hc, hst⟩ : ∃ c > 0, ∀ x ∈ Icc (2 * τ) (1 - 2 * τ), c ≤ deriv smoothTransition x := by
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (2 * τ) (1 - 2 * τ))
      ⟨2 * τ, le_rfl, by linarith⟩
      ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
    obtain ⟨d, hd, hx'⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
      (show 0 < x by linarith [hx.1]) (by linarith [hx.2])
    exact ⟨d, hd, fun y hy => hx'.deriv ▸ isMinOn_iff.1 hmin y hy⟩
  refine ⟨sin (2 * π * τ), ⟨sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith),
    sin_le_one _⟩, fun b N hN hper s₀ => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- the time of the strand and the parameter
  have htime : ∀ {x t : ℝ}, (x - s₀) * (2 * π / N) ≤ t ↔ x ≤ N * ((2 * π)⁻¹ * t) + s₀ :=
    fun {x t} => by
      rw [← le_div_iff₀ (by positivity), sub_le_iff_le_add]
      refine iff_of_eq (congrArg (x ≤ · + s₀) ?_)
      field_simp
  have htime' : ∀ {x t : ℝ}, t ≤ (x - s₀) * (2 * π / N) ↔ N * ((2 * π)⁻¹ * t) + s₀ ≤ x :=
    fun {x t} => by
      rw [← div_le_iff₀ (by positivity), le_sub_iff_add_le]
      refine iff_of_eq (congrArg (· + s₀ ≤ x) ?_)
      field_simp
  refine ⟨fun j => (cornerTime τ j - s₀) * (2 * π / N), fun j => ?_, fun j => ?_, fun j t ht => ?_,
    fun j => ?_⟩
  · refine mul_lt_mul_of_pos_right (sub_lt_sub_right ?_ _) (by positivity)
    rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rw [cornerTime_two_mul, cornerTime_two_mul_add_one]
      linarith
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, cornerTime_two_mul, cornerTime_two_mul_add_one]
      push_cast
      linarith
  · have h : cornerTime τ (j + (4 * N : ℕ)) = cornerTime τ j + N := by
      have e : (j + (4 * N : ℕ)) / 2 = j / 2 + 2 * N := by omega
      have e1 : Even (j + (4 * N : ℕ)) ↔ Even j := by
        rw [Int.even_add]
        simp [show Even (4 * (N : ℤ)) from ⟨2 * N, by ring⟩]
      simp only [cornerTime, e, e1]
      push_cast
      ring
    rw [h]
    field_simp
    ring
  · exact strand_mem_cornerCell G b h4 h3 h1.le h2.le j ⟨htime.1 ht.1, htime'.1 ht.2⟩
  · obtain ⟨w, hw1, hw2, hw⟩ := exists_strand_advances G b h4 h3 hc hst j
    refine ⟨w, hw1, hw2, fun t ht => ?_⟩
    have hd : HasDerivAt (fun t => G.strand b (N * ((2 * π)⁻¹ * t) + s₀))
        ((N * (2 * π)⁻¹) • deriv (G.strand b) (N * ((2 * π)⁻¹ * t) + s₀)) t := by
      have h := (((G.strand_contDiff b).differentiable (by simp)) _).hasDerivAt.scomp t
        ((((hasDerivAt_id' t).const_mul (2 * π)⁻¹).const_mul (N : ℝ)).add_const s₀)
      rwa [mul_one] at h
    rw [hd.deriv, real_inner_smul_left]
    exact mul_pos (by positivity) (hw _ ⟨htime.1 ht.1, htime'.1 ht.2⟩)


open FarFloer.HaydenSundberg in
/-- **The link of a grid diagram is in the class of its polygons**, one for each component. -/
theorem exists_isRoundedWithin_link {r : ℕ} {b : Fin r → Fin n} {N : Fin r → ℕ}
    (hN : ∀ i, (G.componentPerm ^ (N i : ℤ)) (b i) = b i)
    (hb : ∀ a, ∃ i, ∃ m : ℤ, (G.componentPerm ^ m) (b i) = a) {M : ℕ} (hM : 0 < M)
    (hE : (polyLink r (M : ℝ)⁻¹ (List.ofFn fun i => gridPolygon G (b i) M (N i))).Embedded) :
    ∃ e : Fin r ≃ Fin G.link.numComponents, IsRoundedWithin univ
      (polyLink r (M : ℝ)⁻¹ (List.ofFn fun i => gridPolygon G (b i) M (N i)))
      (Knot.Link.ofPeriodOne G.link e) := by
  set S := List.ofFn fun i => gridPolygon G (b i) M (N i) with hS
  have hget : ∀ i : Fin r, S.getD i [] = gridPolygon G (b i) M (N i) := fun i => by
    simp [hS, List.getD_eq_getElem?_getD]
  have hlen : ∀ i, (gridPolygon G (b i) M (N i)).length = 4 * N i := fun i => by
    simp [gridPolygon]
  have hP : ∀ i, polyLink r (M : ℝ)⁻¹ S i = (gridPolygon G (b i) M (N i)).map (point (M : ℝ)⁻¹) :=
    fun i => by rw [polyLink, hget]
  have hN0 : ∀ i, 0 < N i := fun i => by
    have := hE.three_le i
    rw [hP, List.length_map, hlen] at this
    omega
  have hinj : Function.Injective (point (M : ℝ)⁻¹) :=
    point_injective (inv_pos.2 (by exact_mod_cast hM))
  -- the polygons of different columns are those of different components
  have hij : ∀ {i j : Fin r} {m : ℤ}, (G.componentPerm ^ m) (b i) = b j → i = j := by
    intro i j m h
    by_contra hne
    refine hE.disjoint i j hne (point (M : ℝ)⁻¹ (cornerPoint G (b j) M 0)) ?_ ?_ <;> rw [hP]
    · rw [cornerPoint_of_eq G (b i) h]
      exact List.mem_map_of_mem (cornerPoint_mem_gridPolygon G _ (hN0 i) (hN i) M _)
    · exact List.mem_map_of_mem (cornerPoint_mem_gridPolygon G _ (hN0 j) (hN j) M _)
  -- the period of a column
  have hdvd : ∀ i (m : ℤ), (G.componentPerm ^ m) (b i) = b i → (N i : ℤ) ∣ m := fun i m h => by
    have hpos : (0 : ℤ) < N i := by exact_mod_cast hN0 i
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m hpos.ne')
    have hqN : q < N i := by
      have := Int.emod_lt_of_pos m hpos
      omega
    have hz : ∀ z : ℤ, (G.componentPerm ^ (N i * z)) (b i) = b i := fun z => by
      rw [zpow_mul]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (hN i) z
    have hq' : (G.componentPerm ^ (q : ℤ)) (b i) = b i := by
      rw [← hq, Int.emod_def, sub_eq_add_neg, ← mul_neg, zpow_add, Equiv.Perm.mul_apply, hz, h]
    have hnd := hE.nodup i
    rw [hP, gridPolygon, List.map_map] at hnd
    have h0 := List.inj_on_of_nodup_map hnd (x := 0) (y := 4 * q)
      (List.mem_range.2 (by omega)) (List.mem_range.2 (by omega)) (congrArg (point (M : ℝ)⁻¹) (by
        simpa using cornerPoint_of_eq G (b i) hq' M 0))
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  have hbij : Function.Bijective fun i => G.component (b i) := by
    refine ⟨fun i j h => ?_, fun c => ?_⟩
    · obtain ⟨m, hm⟩ := G.component_eq_iff.1 h
      exact hij hm
    · obtain ⟨a, rfl⟩ := G.component_surjective c
      obtain ⟨i, m, h⟩ := hb a
      exact ⟨i, G.component_eq_iff.2 ⟨m, h⟩⟩
  obtain ⟨z, hz, hrun⟩ := exists_runsAlong_strand G
  refine ⟨(Equiv.ofBijective _ hbij).trans (Fintype.equivFin G.Component), ?_⟩
  have hcurve : ∀ i, ∃ e : ℤ → ℝ, RunsAlong (4 * N i) (cornerVertex G (b i))
      (cornerCell G (b i) z) e (Knot.Link.ofPeriodOne G.link
        ((Equiv.ofBijective _ hbij).trans (Fintype.equivFin G.Component)) i) := fun i => by
    set a := Quotient.out (G.component (b i)) with ha
    obtain ⟨m, hm⟩ := G.component_eq_iff.1 (Quotient.out_eq (G.component (b i))).symm
    have hcomm : ∀ q : ℤ, (G.componentPerm ^ q) a = a ↔ (G.componentPerm ^ q) (b i) = b i :=
      fun q => by
        rw [ha, ← hm, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply,
          EmbeddingLike.apply_eq_iff_eq]
    have hper : Function.minimalPeriod G.componentPerm a = N i := by
      refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ?_
      · have := (hcomm (N i)).2 (hN i)
        rwa [zpow_natCast, ← Equiv.Perm.iterate_eq_pow] at this
      · exact_mod_cast hdvd i _ ((hcomm _).1 (G.componentPerm_zpow_minimalPeriod a))
    obtain ⟨e, he⟩ := hrun (b i) (N i) (hN0 i) (hN i) m
    refine ⟨e, ?_⟩
    convert he using 1
    funext t
    rw [G.strand_add_int, hm, ← hper]
    simp only [Knot.Link.ofPeriodOne_apply, GridDiagram.link, GridDiagram.componentCurve,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
    rfl
  choose e he using hcurve
  have hvert : ∀ i : Fin r, cyclicPoint (M : ℝ)⁻¹ (S.getD i []) = cornerVertex G (b i) := by
    intro i
    funext k
    have hpos : (0 : ℤ) < 4 * N i := by have := hN0 i; omega
    have hk : ((k % (4 * N i : ℕ)).toNat : ℤ) = k % (4 * N i) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast; omega))]
      push_cast
      rfl
    have hlt : (k % (4 * N i : ℕ)).toNat < 4 * N i := by
      have := Int.emod_lt_of_pos k hpos
      omega
    rw [cyclicPoint, hget, hlen, List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
    simp only [gridPolygon, List.getElem_map, List.getElem_range, hk]
    rw [point_cornerPoint G _ hM]
    have hp : Function.Periodic (cornerVertex G (b i)) (4 * N i) := cornerVertex_add G _ (hN i)
    rw [Int.emod_def, mul_comm, sub_eq_add_neg, ← neg_mul]
    exact hp.int_mul _ k
  have h2 : ∀ i, 2 ≤ N i := fun i => by
    by_contra hlt
    have h1 : N i = 1 := by have := hN0 i; omega
    have := hN i
    rw [h1, Nat.cast_one, zpow_one] at this
    exact G.componentPerm_ne _ this
  refine isRoundedWithin_polyLink_of_runsAlong hE (fun i => ?_)
    (C := fun i => cornerCell G (b i) z) (fun i k => ?_) (fun i k => ?_) (fun i j k l hc => ?_)
    isOpen_univ (fun i k => subset_univ _) _ (e := e) (fun i => ?_)
  · rw [hget, hlen]
    have := h2 i
    omega
  · rw [hget, hlen]
    push_cast
    exact cornerCell_add G _ (hN i) z k
  · rw [hvert]
    exact ⟨(isCompact_convex_cornerCell G _ z k).1, (isCompact_convex_cornerCell G _ z k).2,
      cornerVertex_mem_cornerCell G _ hz.2 k⟩
  · rw [hget, hlen] at hc
    refine disjoint_left.2 fun p hp hq => ?_
    obtain ⟨m, hm, h⟩ := exists_of_mem_cornerCell G hz.1 hp hq
    obtain rfl := hij hm
    obtain ⟨q, rfl⟩ := hdvd i m hm
    have := hc.resolve_left (fun h => h rfl) (-q)
    rw [abs_le] at h
    rw [le_abs] at this
    push_cast at this
    have e : l - k - -q * (4 * N i) = -(k - l - 4 * (N i * q)) := by ring
    rw [e] at this
    omega
  · rw [hget, hlen, ← hget, hvert]
    exact he i

end FurtherProofs.HaydenSundberg

end
