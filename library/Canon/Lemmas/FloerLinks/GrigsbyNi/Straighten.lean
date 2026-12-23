/-
Tangles are isotopic relative to the boundary to tangles with vertical ends.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Push
import Canon.Lemmas.Knot.TangleClosure.LinearEnds

/-!
# Straight ends

An upward oriented tangle is pushed, near each of its ends, along the horizontal displacement that
returns the end piece to the end point; the displacement is small, so the push is an isotopy of
`D × I` fixing the boundary.

## Main results

* `FloerLinks.GrigsbyNi.exists_end_path`: an arc is a graph over the height near an end.
* `FloerLinks.GrigsbyNi.exists_straight_ends`: the tangle with vertical ends.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot

/-- An upward oriented tangle as a constant family of arcs. -/
def constFamily {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) : ArcFamily n where
  arc _ i := T.arc i
  isArcMotion := BalancedTangle.isArcMotion_family (fun _ => T)
    fun i => (T.arc_contDiff i).comp contDiff_snd
  height_zero _ i := (hT i).1
  height_one _ i := (hT i).2

/-- The height of an upward oriented arc rises at both ends. -/
theorem deriv_height_end_pos {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented)
    (i : Fin n) : 0 < (deriv (T.arc i) 0).2 ∧ 0 < (deriv (T.arc i) 1).2 := by
  have h0 := (constFamily T hT).height_deriv_zero_pos 0 i
  have h1 := (constFamily T hT).height_deriv_one_pos 0 i
  change 0 < (derivWithin (T.arc i) (Icc 0 1) 0).2 at h0
  change 0 < (derivWithin (T.arc i) (Icc 0 1) 1).2 at h1
  rw [T.derivWithin_arc i (left_mem_Icc.2 zero_le_one)] at h0
  rw [T.derivWithin_arc i (right_mem_Icc.2 zero_le_one)] at h1
  exact ⟨h0, h1⟩

/-- Near a point where the height rises a curve is the graph of a smooth path over the height. -/
theorem exists_end_path {γ : ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s₀ : ℝ}
    (hpos : 0 < (deriv γ s₀).2) :
    ∃ (Z : ℝ → ℂ) (lo hi : ℝ), (γ s₀).2 ∈ Ioo lo hi ∧ ContDiffOn ℝ ∞ Z (Icc lo hi) ∧
      Z (γ s₀).2 = (γ s₀).1 ∧ ∀ᶠ s in 𝓝 s₀, Z (γ s).2 = (γ s).1 := by
  set h : ℝ → ℝ := fun s => (γ s).2 with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_snd.comp hγ
  have hd : ∀ s, deriv h s = (deriv γ s).2 := fun s => (HasFDerivAt.comp_hasDerivAt (f := γ) s
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt (hγ.differentiable (by simp) s).hasDerivAt).deriv
  have hopen : IsOpen {s | 0 < deriv h s} :=
    isOpen_lt continuous_const (hhs.continuous_deriv (by simp))
  obtain ⟨a, ha, hsub⟩ := nhds_basis_Ioo_pos s₀ |>.mem_iff.1
    (hopen.mem_nhds (show 0 < deriv h s₀ by rw [hd]; exact hpos))
  have hab : s₀ - a / 2 < s₀ + a / 2 := by linarith
  have hI : Icc (s₀ - a / 2) (s₀ + a / 2) ⊆ {s | 0 < deriv h s} := fun s hs =>
    hsub ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpos' : ∀ x ∈ Icc (s₀ - a / 2) (s₀ + a / 2),
      0 < derivWithin h (Icc (s₀ - a / 2) (s₀ + a / 2)) x := fun x hx => by
    rw [(hhs.differentiable (by simp) x).derivWithin (uniqueDiffOn_Icc hab x hx)]
    exact hI hx
  obtain ⟨ψ, hψ, -, -, hψh, -, -⟩ :=
    exists_inverse_of_derivWithin_pos hab hhs.contDiffOn hpos'
  have hmono := strictMonoOn_of_derivWithin_pos_Icc
    (hhs.differentiable (by simp)).differentiableOn hpos'
  have hs₀ : s₀ ∈ Ioo (s₀ - a / 2) (s₀ + a / 2) := ⟨by linarith, by linarith⟩
  refine ⟨fun t => (γ (ψ t)).1, h (s₀ - a / 2), h (s₀ + a / 2),
    ⟨hmono (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self hs₀) hs₀.1,
      hmono (Ioo_subset_Icc_self hs₀) (right_mem_Icc.2 hab.le) hs₀.2⟩,
    (contDiff_fst.comp hγ).comp_contDiffOn hψ,
    congrArg (fun s => (γ s).1) (hψh s₀ (Ioo_subset_Icc_self hs₀)), ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
  exact congrArg (fun s => (γ s).1) (hψh s (Ioo_subset_Icc_self hs))

/-- The cut-off in the height around a level. -/
def levelCutoff (δ ℓ t : ℝ) : ℝ := cutoff δ (2 * δ) (t - ℓ) * cutoff δ (2 * δ) (ℓ - t)

/-- The cut-off around a level is smooth. -/
theorem contDiff_levelCutoff (δ ℓ : ℝ) : ContDiff ℝ ∞ (levelCutoff δ ℓ) :=
  ((contDiff_cutoff _ _).comp (contDiff_id.sub contDiff_const)).mul
    ((contDiff_cutoff _ _).comp (contDiff_const.sub contDiff_id))

/-- The cut-off around a level is one close to the level. -/
theorem levelCutoff_eq_one {δ ℓ t : ℝ} (hδ : 0 < δ) (h : |t - ℓ| ≤ δ) :
    levelCutoff δ ℓ t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [levelCutoff, cutoff_of_le (show δ < 2 * δ by linarith) h2,
    cutoff_of_le (show δ < 2 * δ by linarith) (show ℓ - t ≤ δ by linarith)]

/-- The cut-off around a level vanishes away from the level. -/
theorem levelCutoff_eq_zero {δ ℓ t : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ |t - ℓ|) :
    levelCutoff δ ℓ t = 0 := by
  rcases le_abs.1 h with h | h
  · simp [levelCutoff, cutoff_of_ge (show δ < 2 * δ by linarith) h]
  · simp [levelCutoff, cutoff_of_ge (show δ < 2 * δ by linarith)
      (show 2 * δ ≤ ℓ - t by linarith)]

/-- The cut-off around a point of the plane. -/
def pointBump (r : ℝ) (p z : ℂ) : ℝ := cutoff (r ^ 2 / 4) (r ^ 2) (‖z - p‖ ^ 2)

/-- The cut-off around a point is smooth. -/
theorem contDiff_pointBump (r : ℝ) (p : ℂ) : ContDiff ℝ ∞ (pointBump r p) :=
  (contDiff_cutoff _ _).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

/-- The cut-off around a point is one close to the point. -/
theorem pointBump_eq_one {r : ℝ} {p z : ℂ} (hr : 0 < r) (h : ‖z - p‖ ≤ r / 2) :
    pointBump r p z = 1 :=
  cutoff_of_le (by nlinarith) (by nlinarith [norm_nonneg (z - p)])

/-- The cut-off around a point vanishes away from the point. -/
theorem pointBump_eq_zero {r : ℝ} {p z : ℂ} (hr : 0 < r) (h : r ≤ ‖z - p‖) :
    pointBump r p z = 0 :=
  cutoff_of_ge (by nlinarith) (by nlinarith)

/-- The cut-off around a point is Lipschitz. -/
theorem exists_lipschitz_pointBump {r : ℝ} (hr : 0 < r) (p : ℂ) :
    ∃ C, LipschitzWith C (pointBump r p) := by
  refine ContDiff.lipschitzWith_of_hasCompactSupport ?_ (contDiff_pointBump r p) (by simp)
  refine HasCompactSupport.intro (isCompact_closedBall p r) fun z hz => pointBump_eq_zero hr ?_
  rw [mem_closedBall, dist_eq_norm] at hz
  exact (not_le.1 hz).le

/-- A sum of displacements, one for each end, is a push when it is small. -/
theorem exists_push {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) :
    ∃ (g : ℂ × ℝ → ℂ) (K : NNReal), IsPush g K ∧ ∀ (i : Fin n) (b : Bool),
      ∀ᶠ s in 𝓝 (bif b then (1 : ℝ) else 0),
        (pushMap g 1 (T.arc i s)).1 = (T.arc i (bif b then 1 else 0)).1 := by
  set s₀ : Fin n × Bool → ℝ := fun e => bif e.2 then 1 else 0 with hs₀
  set p : Fin n × Bool → ℂ := fun e => (T.arc e.1 (s₀ e)).1 with hp
  have hlev : ∀ e, (T.arc e.1 (s₀ e)).2 = s₀ e := fun ⟨i, b⟩ => by
    cases b
    exacts [(hT i).1, (hT i).2]
  have hpos : ∀ e, 0 < (deriv (T.arc e.1) (s₀ e)).2 := fun ⟨i, b⟩ => by
    cases b
    exacts [(deriv_height_end_pos T hT i).1, (deriv_height_end_pos T hT i).2]
  have hball : ∀ e, ‖p e‖ < 1 := fun ⟨i, b⟩ => by
    cases b
    exacts [T.norm_arc_lt i (left_mem_Icc.2 zero_le_one),
      T.norm_arc_lt i (right_mem_Icc.2 zero_le_one)]
  have hsep : ∀ e e', s₀ e = s₀ e' → e ≠ e' → p e ≠ p e' := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ hl hne h
    obtain rfl : b = b' := by cases b <;> cases b' <;> simp_all
    have hs : (bif b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
    exact hne (Prod.ext (T.arc_injective i i' _ hs _ hs
      (Prod.ext h ((hlev (i, b)).trans (hlev (i', b)).symm))).1 rfl)
  choose Z lo hi hmem hZ hZ0 hZev using fun e => exists_end_path (T.arc_contDiff e.1) (hpos e)
  simp only [hlev] at hmem hZ0
  -- the radius around the end points
  obtain ⟨r, hr, hrball, hrsep⟩ : ∃ r : ℝ, 0 < r ∧ (∀ e, r ≤ 1 - ‖p e‖) ∧
      ∀ e e', p e ≠ p e' → 2 * r ≤ ‖p e - p e'‖ := by
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ (∀ e, r ≤ 1 - ‖p e‖) ∧
        ∀ e e', p e ≠ p e' → 2 * r ≤ ‖p e - p e'‖ := by
      refine (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and ((eventually_all.2 fun e => ?_).and
        (eventually_all.2 fun e => eventually_all.2 fun e' => ?_))
      · exact eventually_nhdsWithin_of_eventually_nhds
          (eventually_le_nhds (sub_pos.2 (hball e)))
      · by_cases h : p e = p e'
        · exact Eventually.of_forall fun _ h' => absurd h h'
        exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
          (show (0 : ℝ) < ‖p e - p e'‖ / 2 by
            have := norm_pos_iff.2 (sub_ne_zero.2 h); linarith))).mono fun x hx _ => by linarith
    exact hev.exists
  choose C hC using fun e => exists_lipschitz_pointBump hr (p e)
  set ε : ℝ := 1 / (2 * ((∑ e, (C e : ℝ)) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  -- the width of the end zones
  obtain ⟨δ, ⟨hδ, hδ4⟩, hδI, hδε⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1 / 4) ∧
      (∀ e, lo e < s₀ e - 2 * δ ∧ s₀ e + 2 * δ < hi e) ∧
      ∀ e t, |t - s₀ e| ≤ 2 * δ → ‖p e - Z e t‖ ≤ ε := by
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, (0 < δ ∧ δ < 1 / 4) ∧
        (∀ e, lo e < s₀ e - 2 * δ ∧ s₀ e + 2 * δ < hi e) ∧
        ∀ e t, |t - s₀ e| ≤ 2 * δ → ‖p e - Z e t‖ ≤ ε := by
      refine ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num)))).and
        ((eventually_all.2 fun e => eventually_nhdsWithin_of_eventually_nhds
          ((ContinuousAt.eventually_lt continuousAt_const ?_ ?_).and
            (ContinuousAt.eventually_lt ?_ continuousAt_const ?_))).and
        (eventually_all.2 fun e => ?_))
      · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      · simpa using (hmem e).1
      · exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      · simpa using (hmem e).2
      · have hc : ContinuousAt (Z e) (s₀ e) :=
          (hZ e).continuousOn.continuousAt (Icc_mem_nhds (hmem e).1 (hmem e).2)
        obtain ⟨a, ha, ha'⟩ := Metric.continuousAt_iff.1 hc ε hεpos
        refine (eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (show (0 : ℝ) < a / 2 by linarith))).mono fun x hx t ht => ?_
        have h := ha' (show dist t (s₀ e) < a by rw [Real.dist_eq]; linarith)
        rw [hZ0, dist_eq_norm, norm_sub_rev] at h
        exact h.le
    exact hev.exists
  -- the displacement
  set w : Fin n × Bool → ℝ → ℂ := fun e t => levelCutoff δ (s₀ e) t • (p e - Z e t) with hw
  have hws : ∀ e, ContDiff ℝ ∞ (w e) := fun e => contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt |t - s₀ e| (2 * δ) with h | h
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      refine (contDiff_levelCutoff δ (s₀ e)).contDiffAt.smul (contDiffAt_const.sub
        ((hZ e).contDiffAt (Icc_mem_nhds ?_ ?_)))
      · linarith [(hδI e).1]
      · linarith [(hδI e).2]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(show Continuous fun x => |x - s₀ e| from
        (continuous_id.sub continuous_const).abs).continuousAt.eventually
          (eventually_gt_nhds h)] with x hx
      simp [hw, levelCutoff_eq_zero hδ (le_of_lt hx)]
  have hwle : ∀ e t, ‖w e t‖ ≤ ε := fun e t => by
    rcases le_or_gt |t - s₀ e| (2 * δ) with h | h
    · rw [hw, norm_smul, Real.norm_eq_abs]
      have h1 : |levelCutoff δ (s₀ e) t| ≤ 1 := by
        have a := cutoff_mem_Icc δ (2 * δ) (t - s₀ e)
        have b := cutoff_mem_Icc δ (2 * δ) (s₀ e - t)
        rw [levelCutoff, abs_of_nonneg (mul_nonneg a.1 b.1)]
        exact mul_le_one₀ a.2 b.1 b.2
      calc |levelCutoff δ (s₀ e) t| * ‖p e - Z e t‖ ≤ 1 * ε :=
            mul_le_mul h1 (hδε e t h) (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · simp [hw, levelCutoff_eq_zero hδ h.le, hεpos.le]
  set g : ℂ × ℝ → ℂ := fun q => ∑ e, pointBump r (p e) q.1 • w e q.2 with hg
  have hwend : ∀ e, ∀ t ∈ ({0, 1} : Set ℝ), w e t = 0 := by
    intro e t ht
    by_cases h : t = s₀ e
    · simp [hw, h, hZ0, hp]
    have hfar : 2 * δ ≤ |t - s₀ e| := by
      obtain ⟨i, b⟩ := e
      rcases ht with rfl | rfl <;> cases b <;> simp_all <;> linarith
    simp [hw, levelCutoff_eq_zero hδ hfar]
  have hlip : ∀ t, LipschitzWith ((∑ e, C e) * ε.toNNReal) fun z => g (z, t) := by
    refine fun t => LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_sum,
      Real.coe_toNNReal _ hεpos.le, Finset.sum_mul, Finset.sum_mul]
    simp only [hg, ← Finset.sum_sub_distrib, ← sub_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [norm_smul, mul_right_comm]
    exact mul_le_mul ((hC e).norm_sub_le a b) (hwle e t) (norm_nonneg _) (by positivity)
  refine ⟨g, _, ⟨ContDiff.sum fun e _ => ((contDiff_pointBump r (p e)).comp contDiff_fst).smul
    ((hws e).comp contDiff_snd), ?_, hlip, fun z t hz => ?_, fun z => ?_, fun z => ?_⟩,
    fun i b => ?_⟩
  · refine NNReal.coe_lt_coe.1 ?_
    have h0 : 0 ≤ ∑ e, (C e : ℝ) := by positivity
    rw [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ hεpos.le, NNReal.coe_one, hε,
      mul_one_div, div_lt_one (by positivity)]
    linarith
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [pointBump_eq_zero hr, zero_smul]
    linarith [norm_sub_norm_le z (p e), hrball e]
  · exact Finset.sum_eq_zero fun e _ => by rw [hwend e 0 (by simp), smul_zero]
  · exact Finset.sum_eq_zero fun e _ => by rw [hwend e 1 (by simp), smul_zero]
  · have hc : Continuous (T.arc i) := (T.arc_contDiff i).continuous
    have h1 : ∀ᶠ s in 𝓝 (s₀ (i, b)), |(T.arc i s).2 - s₀ (i, b)| < δ := by
      refine ((continuous_snd.comp hc).sub continuous_const).abs.continuousAt.eventually
        (eventually_lt_nhds ?_)
      show |(T.arc i (s₀ (i, b))).2 - s₀ (i, b)| < δ
      rw [hlev (i, b), sub_self, abs_zero]
      exact hδ
    have h2 : ∀ᶠ s in 𝓝 (s₀ (i, b)), ‖(T.arc i s).1 - p (i, b)‖ < r / 2 := by
      refine ((continuous_fst.comp hc).sub continuous_const).norm.continuousAt.eventually
        (eventually_lt_nhds ?_)
      simp [hr]
    filter_upwards [h1, h2, hZev (i, b)] with s hs1 hs2 hs3
    have hsum : g (T.arc i s) = w (i, b) (T.arc i s).2 := by
      simp only [hg]
      rw [Finset.sum_eq_single (i, b) (fun e _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h),
        pointBump_eq_one hr hs2.le, one_smul]
      by_cases hl : s₀ e = s₀ (i, b)
      · rw [pointBump_eq_zero hr, zero_smul]
        have := hrsep _ _ (hsep e (i, b) hl hne)
        have := norm_sub_le_norm_sub_add_norm_sub (p e) (T.arc i s).1 (p (i, b))
        rw [norm_sub_rev (p e) (T.arc i s).1] at this
        linarith
      · have hfar : 2 * δ ≤ |(T.arc i s).2 - s₀ e| := by
          have h01 : |s₀ (i, b) - s₀ e| = 1 := by
            obtain ⟨i', b'⟩ := e
            cases b <;> cases b' <;>
              first | exact absurd rfl hl | norm_num [hs₀]
          have := abs_sub_le (s₀ (i, b)) (T.arc i s).2 (s₀ e)
          rw [abs_sub_comm (s₀ (i, b)) (T.arc i s).2, h01] at this
          linarith
        simp [hw, levelCutoff_eq_zero hδ hfar]
    show (T.arc i s).1 + (1 : ℝ) • g (T.arc i s) = p (i, b)
    rw [hsum, one_smul, hw]
    simp only
    rw [levelCutoff_eq_one hδ hs1.le, one_smul, hs3, add_sub_cancel]

/-- **Vertical ends.**  An upward oriented tangle is isotopic relative to the boundary to an
upward oriented tangle with the same end points whose arcs are vertical near their ends. -/
theorem exists_straight_ends {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) :
    ∃ T' : BalancedTangle n c, T.IsotopicRelBoundary T' ∧ T'.IsUpwardOriented ∧
      (∀ i, T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1) ∧
      ∀ i, (∀ᶠ s in 𝓝 (0 : ℝ), (T'.arc i s).1 = (T'.arc i 0).1) ∧
        ∀ᶠ s in 𝓝 (1 : ℝ), (T'.arc i s).1 = (T'.arc i 1).1 := by
  obtain ⟨g, K, hg, hev⟩ := exists_push T hT
  obtain ⟨T', hrel, harc, -⟩ := hg.exists_pushed T
  have hfix : ∀ i, T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1 := fun i => by
    refine ⟨(harc i 0).trans (Prod.ext ?_ rfl), (harc i 1).trans (Prod.ext ?_ rfl)⟩
    · exact (hev i false).self_of_nhds
    · exact (hev i true).self_of_nhds
  refine ⟨T', hrel, fun i => ⟨by rw [(hfix i).1]; exact (hT i).1, by rw [(hfix i).2]; exact (hT i).2⟩,
    hfix, fun i => ⟨?_, ?_⟩⟩
  · filter_upwards [hev i false] with s hs
    rw [harc, hs, (hfix i).1]
    rfl
  · filter_upwards [hev i true] with s hs
    rw [harc, hs, (hfix i).2]
    rfl

end GrigsbyNi

end FloerLinks
