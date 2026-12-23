/-
Two flows with thin boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.DiscPair

/-!
# Thin boxes

A line from disc to disc keeps a distance from the other discs.  So it does not meet the part where
the field is changed, when the tubes about the rims are thin, and a pair of flows with discs gives
two flows with the same boxes for every small thickness.

## Main results

* `RimField.FlowDiscs.eventually_exists_line`: a line from disc to disc gives one from box to box;
* `RimField.FlowBoxes.HasLineIn.isLineIn`: a line from box to box gives one from disc to disc;
* `RimField.DiscPair.exists_twoFlows`: the two flows.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section Discs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  {D : FlowDiscs M N} {B : FlowBoxes M N} {U : Set M} {i j : Fin N} {z : ℂ}

theorem FlowDiscs.planePoint_mem_disc (hz : ‖z‖ ≤ 1) : D.planePoint i z ∈ D.disc i := by
  have h2 : ‖z‖ ≤ 2 := by linarith
  have h1 := pow_le_one₀ (norm_nonneg z) hz (n := 2)
  rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at h1
  exact ⟨D.planePoint_mem_source h2, by simpa [D.chart_planePoint h2],
    by simp [D.chart_planePoint h2]⟩

/-- The points inside a disc are those of its plane with small coordinate. -/
theorem FlowDiscs.mem_openDisc_iff {x : M} :
    x ∈ D.openDisc i ↔ ∃ z, ‖z‖ < 1 ∧ D.planePoint i z = x := by
  constructor
  · refine fun hx => ⟨⟨D.chart i x 0, D.chart i x 1⟩, ?_, ?_⟩
    · rw [← sq_lt_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq]
      exact hx.2.1
    · refine (congrArg (D.chart i).symm ?_).trans ((D.chart i).left_inv hx.1)
      ext l
      fin_cases l
      · rfl
      · rfl
      · exact hx.2.2.symm
  · rintro ⟨z, hz, rfl⟩
    have h2 : ‖z‖ ≤ 2 := by linarith
    have h1 := pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
    rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at h1
    exact ⟨D.planePoint_mem_source h2, by simpa [D.chart_planePoint h2],
      by simp [D.chart_planePoint h2]⟩

variable [T2Space M]

/-- Over and under a disc. -/
theorem FlowBoxes.flow_planePoint (hz : ‖z‖ ≤ 1) :
    B.flow B.halfHeight (B.planePoint i z) = B.point i (B.radius * z, 2) ∧
      B.flow (-B.halfHeight) (B.planePoint i z) = B.point i (B.radius * z, -2) := by
  have hδ := B.halfHeight_pos
  have hr := B.radius_pos
  have hr2 := B.isThreshold.sq_lt
  have hpoint : B.point i (B.radius * z, 0) = B.planePoint i z := by
    refine congrArg (B.chart i).symm ?_
    ext l
    fin_cases l <;> simp [ofModel, hr.ne']
  have hnorm : normSq (B.radius * z) ≤ 1 + 2 * B.thickness := by
    rw [normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [norm_nonneg z, pow_le_one₀ (norm_nonneg z) hz (n := 2)]
  have hT : (2 - 0) / (2 / B.halfHeight) = B.halfHeight := by field_simp; ring
  have hT' : (0 - -2) / (2 / B.halfHeight) = B.halfHeight := by field_simp; ring
  have h1 := B.flow_vertical i hnorm (a := 0) (b := 2) (by norm_num) two_pos.le le_rfl
  have h2 := B.flow_vertical i hnorm (a := -2) (b := 0) le_rfl (by norm_num) two_pos.le
  rw [hT, hpoint] at h1
  rw [hT', hpoint] at h2
  refine ⟨h1, ?_⟩
  rw [← h2, B.isFlow.neg_apply]

/-- An orbit that meets no disc stays off the discs thickened a little more than to lenses. -/
theorem FlowDiscs.eventually_lt_of_notMem_disc (D : FlowDiscs M N) {x : M} {t : ℝ}
    (h : ∀ u ∈ Ioo 0 t, ∀ k, D.flow u x ∉ D.disc k) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ σ ∈ Icc D.halfHeight (t - D.halfHeight), ∀ k, D.flow σ x ∈ (D.chart k).source → 1 + 2 * e <
        D.chart k (D.flow σ x) 0 ^ 2 + D.chart k (D.flow σ x) 1 ^ 2 +
          (2 / D.halfHeight * D.chart k (D.flow σ x) 2) ^ 2 := by
  have hδ := D.halfHeight_pos
  suffices hk : ∀ k, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ σ ∈ Icc D.halfHeight (t - D.halfHeight),
      D.flow σ x ∈ (D.chart k).source → 1 + 2 * e <
        D.chart k (D.flow σ x) 0 ^ 2 + D.chart k (D.flow σ x) 1 ^ 2 +
          (2 / D.halfHeight * D.chart k (D.flow σ x) 2) ^ 2 from
    (eventually_all.2 hk).mono fun e he σ hσ k => he k σ hσ
  intro k
  set q : Space → ℝ := fun y => y 0 ^ 2 + y 1 ^ 2 + (2 / D.halfHeight * y 2) ^ 2
  have hq : Continuous q := by fun_prop
  -- the thickened disc is compact
  have hK0 {y : Space} (hy : q y ≤ 2) : y 0 ^ 2 + y 1 ^ 2 ≤ 4 ∧ |y 2| ≤ D.halfHeight := by
    have h1 : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
    have h2 : (2 / D.halfHeight * y 2) ^ 2 ≤ 2 ^ 2 := by
      have h3 : y 0 ^ 2 + y 1 ^ 2 + (2 / D.halfHeight * y 2) ^ 2 ≤ 2 := hy
      linarith
    have h4 := abs_le_of_sq_le_sq h2 zero_le_two
    refine ⟨by nlinarith [sq_nonneg (2 / D.halfHeight * y 2), show q y = _ from rfl], ?_⟩
    rwa [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hδ,
      mul_le_mul_iff_right₀ two_pos] at h4
  have hK : IsCompact {y | q y ≤ 2} := by
    have hb := Metric.isBounded_closedBall (x := (0 : Space)) (r := 2 + D.halfHeight)
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hq continuous_const)
      (hb.subset fun y hy => ?_)
    obtain ⟨h1, h2⟩ := hK0 hy
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    have h3 := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
    nlinarith
  have hsub : {y | q y ≤ 2} ⊆ (D.chart k).target := fun y hy => D.disc_subset k (hK0 hy)
  have hcont : Continuous fun σ => D.flow σ x :=
    D.isFlow.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  set A : Set ℝ := Icc D.halfHeight (t - D.halfHeight) ∩
    (fun σ => D.flow σ x) ⁻¹' ((D.chart k).symm '' {y | q y ≤ 2})
  have hA : IsCompact A := isCompact_Icc.inter_right
    ((hK.image_of_continuousOn ((D.chart k).continuousOn_symm.mono hsub)).isClosed.preimage hcont)
  have hAs : ∀ σ ∈ A, D.flow σ x ∈ (D.chart k).source ∧ q (D.chart k (D.flow σ x)) ≤ 2 := by
    rintro σ ⟨-, y, hy, he⟩
    simp only at he
    rw [← he, (D.chart k).right_inv (hsub hy)]
    exact ⟨(D.chart k).map_target (hsub hy), hy⟩
  obtain ⟨a, ha, hmin⟩ := hA.exists_forall_le' (f := fun σ => q (D.chart k (D.flow σ x))) (a := 1)
    (hq.comp_continuousOn ((D.chart k).continuousOn.comp hcont.continuousOn fun σ hσ =>
      (hAs σ hσ).1)) fun σ hσ => by
    by_contra! hle
    obtain ⟨h1, h2⟩ := hAs σ hσ
    obtain ⟨h3, h4⟩ := hK0 h2
    set y := D.chart k (D.flow σ x)
    have h5 : y 0 ^ 2 + y 1 ^ 2 + (2 / D.halfHeight * y 2) ^ 2 ≤ 1 := hle
    have h6 : |y 2| < D.halfHeight := by
      have h7 : (2 / D.halfHeight * y 2) ^ 2 ≤ 1 ^ 2 := by
        linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have h8 := abs_le_of_sq_le_sq h7 zero_le_one
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hδ] at h8
      linarith [abs_nonneg (y 2)]
    obtain ⟨h7, h8⟩ := D.chart_flow h1 h3 h4 (u := -y 2) (by simp [y, hδ.le])
    rw [← D.isFlow.map_add] at h7 h8
    obtain ⟨h9, h10⟩ := abs_lt.1 h6
    refine h (-y 2 + σ) ⟨by linarith [hσ.1.1], by linarith [hσ.1.2]⟩ k ⟨h7, ?_, by simp [h8, y]⟩
    rw [h8]
    simpa using by linarith [sq_nonneg (2 / D.halfHeight * y 2)]
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min ((a - 1) / 2) (1 / 2) from
    lt_min (by linarith) (by norm_num))] with e he σ hσ hs
  by_contra! hlt
  have h1 := he.2.trans_le (min_le_left _ _)
  have h2 := he.2.trans_le (min_le_right _ _)
  have h3 : q (D.chart k (D.flow σ x)) ≤ 1 + 2 * e := hlt
  have h4 : q (D.chart k (D.flow σ x)) ≤ 2 := by linarith
  linarith [hmin σ ⟨hσ, _, h4, (D.chart k).left_inv hs⟩]

/-- **A line from disc to disc gives one from box to box**, if the tubes about the rims are thin. -/
theorem FlowDiscs.eventually_exists_line {t : ℝ} (hz : ‖z‖ ≤ 1) (ht : 0 < t)
    (hj : D.flow t (D.planePoint i z) ∈ D.openDisc j)
    (hno : ∀ u ∈ Ioo 0 t, ∀ k, D.flow u (D.planePoint i z) ∉ D.disc k)
    (hU : ∀ u ∈ Icc 0 t, D.flow u (D.planePoint i z) ∈ U) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ B : FlowBoxes M N, B.toFlowDiscs = D → B.thickness ≤ e →
      ∃ p s, p.2 = -2 ∧ ‖p.1‖ < B.radius ∧ 0 ≤ s ∧
        B.flow s (B.point i (B.radius * z, 2)) = B.point j p ∧
          ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (B.radius * z, 2)) ∈ U \ closure B.core := by
  filter_upwards [D.eventually_lt_of_notMem_disc hno] with e he B hB hBe
  subst hB
  have hδ := B.halfHeight_pos
  have hr := B.radius_pos
  set x := B.planePoint i z
  have hxi : x ∈ B.disc i := planePoint_mem_disc hz
  have htδ : 2 * B.halfHeight ≤ t := by
    by_contra! hlt
    have h1 : B.halfHeight < t := not_le.1 fun h1 => flow_notMem_disc hxi ht.ne'
      (by rwa [abs_of_pos ht]) j (openDisc_subset hj)
    obtain ⟨h2, h3⟩ := B.chart_flow hxi.1 (by linarith [hxi.2.1]) (by simp [hxi.2.2, hδ.le])
      (u := t - B.halfHeight) (by rw [hxi.2.2, zero_add, abs_of_pos] <;> linarith)
    obtain ⟨h4, h5⟩ := B.chart_flow hj.1 (by linarith [hj.2.1]) (by simp [hj.2.2, hδ.le])
      (u := -B.halfHeight) (by simp [hj.2.2, abs_of_pos hδ])
    rw [← B.isFlow.map_add, neg_add_eq_sub] at h4 h5
    obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (B.disjoint hne) h4 h2
    have h6 := congrArg (fun y : Space => y 2) (h3.symm.trans h5)
    simp [hxi.2.2, hj.2.2] at h6
    linarith
  obtain ⟨v, hv, hvx⟩ := mem_openDisc_iff.1 hj
  have hflow (σ : ℝ) : B.flow σ (B.point i (B.radius * z, 2)) = B.flow (σ + B.halfHeight) x := by
    rw [← (B.flow_planePoint hz).1, ← B.isFlow.map_add]
  refine ⟨(B.radius * v, -2), t - 2 * B.halfHeight, rfl, ?_, by linarith, ?_,
    fun σ hσ => hflow σ ▸ ⟨hU _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, fun hcore => ?_⟩⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hv
  · rw [hflow, ← (B.flow_planePoint hv.le).2, hvx, ← B.isFlow.map_add]
    congr 1
    ring
  · obtain ⟨k, p, hp, hpx⟩ := B.exists_of_mem_closure_core hcore
    have hpb := B.mem_box_of_level_le hp
    have hk := hpx ▸ B.point_mem_source k hpb
    have hlev : level (toPlane (B.coord k (B.flow (σ + B.halfHeight) x))) ≤
        1 + 2 * B.thickness := by rwa [← hpx, B.coord_point k hpb]
    have h1 := he (σ + B.halfHeight) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ k hk
    set y := B.chart k (B.flow (σ + B.halfHeight) x)
    have h2 : (B.radius * y 0) * (B.radius * y 0) + (B.radius * y 1) * (B.radius * y 1) +
      (2 / B.halfHeight * y 2) ^ 2 ≤ 1 + 2 * B.thickness := hlev
    have h3 : y 0 ^ 2 + y 1 ^ 2 ≤ B.radius ^ 2 * (y 0 ^ 2 + y 1 ^ 2) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ B.isThreshold.one_lt.le)
    linarith

/-- A line from box to box gives one from disc to disc. -/
theorem FlowBoxes.HasLineIn.isLineIn (hU : ∀ k, (B.chart k).source ⊆ U) (h : B.HasLineIn U i j) :
    B.IsLineIn U i j := by
  obtain ⟨v, p, s, hv, hp2, hp, hs, hsp, hσ⟩ := h
  have hδ := B.halfHeight_pos
  have hr := B.radius_pos
  have hdiv {v : ℂ} (hv : ‖v‖ < B.radius) : ∃ z : ℂ, ‖z‖ < 1 ∧ B.radius * z = v := by
    refine ⟨v / B.radius, ?_, mul_div_cancel₀ _ (ofReal_ne_zero.2 hr.ne')⟩
    rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
  obtain ⟨z, hz, rfl⟩ := hdiv hv
  obtain ⟨w, hw, hwp⟩ := hdiv hp
  set x := B.planePoint i z
  have hflow (σ : ℝ) : B.flow σ (B.point i (B.radius * z, 2)) = B.flow (σ + B.halfHeight) x := by
    rw [← (B.flow_planePoint hz.le).1, ← B.isFlow.map_add]
  have hx : x ∈ B.openDisc i := FlowDiscs.mem_openDisc_iff.2 ⟨z, hz, rfl⟩
  have hy : B.flow (s + 2 * B.halfHeight) x ∈ B.openDisc j := by
    refine FlowDiscs.mem_openDisc_iff.2 ⟨w, hw, ?_⟩
    have h1 := (B.flow_planePoint hw.le (i := j)).2
    rw [hwp, ← hp2, Prod.mk.eta, ← hsp, hflow] at h1
    rw [two_mul, add_left_comm, B.isFlow.map_add, ← h1, ← B.isFlow.map_add, add_neg_cancel,
      B.isFlow.map_zero]
  -- the parts over and under the discs
  have hnear {k l} {y : M} (hy : y ∈ B.openDisc k) {u : ℝ} (hu : |u| ≤ B.halfHeight) :
      B.flow u y ∈ U ∧ (u ≠ 0 → B.flow u y ∉ B.disc l) := by
    refine ⟨hU k (FlowDiscs.chart_flow hy.1 (by linarith [hy.2.1]) (by simp [hy.2.2, hδ.le])
      (by simpa [hy.2.2])).1, fun h0 => ?_⟩
    exact FlowDiscs.flow_notMem_disc (FlowDiscs.openDisc_subset hy) h0 hu l
  have hcore {k} : B.disc k ⊆ B.core := fun y hy => by
    refine mem_iUnion.2 ⟨k, hy.1, ?_⟩
    show (B.radius * B.chart k y 0) * (B.radius * B.chart k y 0) +
      (B.radius * B.chart k y 1) * (B.radius * B.chart k y 1) +
        (2 / B.halfHeight * B.chart k y 2) ^ 2 < 1 + 2 * B.thickness
    rw [hy.2.2]
    nlinarith [B.isThreshold.sq_lt, hy.2.1, sq_nonneg B.radius]
  have key {u : ℝ} (hu : u ∈ Icc 0 (s + 2 * B.halfHeight)) {k} : B.flow u x ∈ U ∧
      (u ∈ Ioo 0 (s + 2 * B.halfHeight) → B.flow u x ∉ B.disc k) := by
    rcases le_or_gt u B.halfHeight with h1 | h1
    · have h2 := hnear (l := k) hx (u := u) (by rwa [abs_of_nonneg hu.1])
      exact ⟨h2.1, fun h => h2.2 h.1.ne'⟩
    rcases le_or_gt (s + B.halfHeight) u with h2 | h2
    · have h3 := hnear (l := k) hy (u := u - (s + 2 * B.halfHeight)) (by
        rw [abs_of_nonpos] <;> linarith [hu.2])
      rw [← B.isFlow.map_add, sub_add_cancel] at h3
      exact ⟨h3.1, fun h => h3.2 (by linarith [h.2])⟩
    · have h3 := hσ (u - B.halfHeight) ⟨by linarith, by linarith⟩
      rw [hflow, sub_add_cancel] at h3
      exact ⟨h3.1, fun _ h => h3.2 (subset_closure (hcore h))⟩
  exact ⟨x, _, ⟨hx, by linarith, hy, fun u hu k => (key (Ioo_subset_Icc_self hu)).2 hu⟩,
    fun u hu => (key hu (k := i)).1⟩

/-- The orbits over the saddles come to discs, if the tubes about the rims are thin. -/
theorem FlowDiscs.eventually_hasLinesIn {c : Fin N → ℂ → ℝ} (hc : ∀ i, IsTurning (c i))
    (h : ∀ i, ∀ w ∈ rimZeros (c i) (-1), ∃ τ, D.HasRimLine τ i w ∧
      ∀ s ∈ Icc 0 τ, D.flow s (D.planePoint i w) ∈ U) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ B : FlowBoxes M N, B.toFlowDiscs = D → B.turning = c →
      B.thickness ≤ e → B.HasLinesIn U := by
  have hfin (i) : (rimZeros (c i) (-1)).Finite := (hc i).finite.subset fun w hw =>
    ⟨hw.1, eq_zero_of_mem_rimZeros hw⟩
  have h1 (i) : ∀ w ∈ rimZeros (c i) (-1), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ B : FlowBoxes M N,
      B.toFlowDiscs = D → B.thickness ≤ e → ∃ j p, p.2 = -2 ∧ ‖p.1‖ < B.radius ∧ ∃ s, 0 ≤ s ∧
        B.flow s (B.point i (B.radius * w, 2)) = B.point j p ∧
          ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (B.radius * w, 2)) ∈ U \ closure B.core := by
    intro w hw
    obtain ⟨τ, ⟨t, ht, j, hj, hno⟩, hU⟩ := h i w hw
    filter_upwards [eventually_exists_line hw.1.le ht.1 hj hno fun u hu =>
      hU u ⟨hu.1, hu.2.trans ht.2⟩] with e he B hB hBe
    obtain ⟨p, s, hp2, hp, hs⟩ := he B hB hBe
    exact ⟨j, p, hp2, hp, s, hs⟩
  filter_upwards [eventually_all.2 fun i => (eventually_all_finite (hfin i)).2 (h1 i)]
    with e he B hB hBc hBe i w hw
  exact he i w (hBc ▸ hw) B hB hBe

end Discs

/-- **A pair of flows with discs gives two flows with the same boxes** for every small thickness. -/
theorem DiscPair.exists_twoFlows {M : ClosedOrientedManifold 3} {N : ℕ} (P : DiscPair M.carrier N) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ T : TwoFlows M N, T.boxes.toFlowDiscs = P.discs ∧
      T.boxes.turning = P.turning ∧ T.boxes.thickness = ε ∧
        T.partner.toFlowDiscs = P.partner.toFlowDiscs ∧ T.common = P.common := by
  have hline (k l) : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ B : FlowBoxes M.carrier N,
      B.toFlowDiscs = P.discs → B.thickness ≤ e → P.discs.IsLineIn P.common k l →
        B.HasLineIn P.common k l := by
    by_cases h : P.discs.IsLineIn P.common k l
    · obtain ⟨x, t, ⟨hx, ht, hl, hno⟩, hU⟩ := h
      obtain ⟨z, hz, rfl⟩ := FlowDiscs.mem_openDisc_iff.1 hx
      filter_upwards [FlowDiscs.eventually_exists_line hz.le ht hl hno hU] with e he B hB hBe _
      obtain ⟨p, s, h⟩ := he B hB hBe
      refine ⟨B.radius * z, p, s, ?_, h⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos B.radius_pos]
      exact mul_lt_of_lt_one_right B.radius_pos hz
    · exact .of_forall fun e B _ _ h' => absurd h' h
  have hrev := FlowDiscs.eventually_hasLinesIn (D := P.discs.reverse) (U := P.common)
    (fun i => (P.isTurning i).neg) fun i w hw => by
      rw [rimZeros_neg, neg_neg] at hw
      simpa only [FlowDiscs.planePoint_reverse] using P.hasRimLine_reverse i w hw
  obtain ⟨ε₀, ⟨h1, h2, h3⟩, hε₀⟩ := (((eventually_all.2 fun k => eventually_all.2 (hline k)).and
    ((FlowDiscs.eventually_hasLinesIn P.isTurning P.hasRimLine).and hrev)).and
      self_mem_nhdsWithin).exists
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε => ?_⟩
  have hε1 := hε.2.le.trans (min_le_left _ _)
  obtain ⟨r, hr⟩ := exists_isThreshold hε.1 (hε.2.le.trans (min_le_right _ _))
    (div_pos two_pos P.discs.halfHeight_pos)
  set B : FlowBoxes M.carrier N :=
    { P.discs with
      turning := P.turning
      thickness := ε
      radius := r
      isTurning := P.isTurning
      thickness_pos := hε.1
      thickness_le_one := hε.2.le.trans (min_le_right _ _)
      isThreshold := hr }
  exact ⟨{
    boxes := B
    partner := P.partner
    common := P.common
    isOpen_common := P.isOpen_common
    source_subset := P.source_subset
    eqOn := P.eqOn
    hasLines := h2 B rfl rfl hε1
    hasLines_reverse := h3 B.reverse rfl rfl hε1
    reflTransGen := fun i j h => Relation.ReflTransGen.mono (fun k l => h1 k l B rfl hε1) _ _
      (P.reflTransGen i j (h.isLineIn P.source_subset))
    settles := (P.settles B rfl rfl).1
    settles_reverse := (P.settles B rfl rfl).2
    settles_partner := (P.settles_partner (B.withPartner P.partner) rfl rfl).1
    settles_partner_reverse := (P.settles_partner (B.withPartner P.partner) rfl rfl).2 },
    rfl, rfl, rfl, rfl, rfl⟩

end FurtherProofs.TautFoliation.RimField

end
