/-
Every balanced tangle is isotopic relative to the boundary to one that is vertical near its ends.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.SlideUnique
import Canon.Lemmas.FloerLinks.GrigsbyNi.Straighten

/-!
# Vertical ends

Near an end an arc of a tangle is the graph of a path over the height, whether it begins or ends
there.  A small push along the displacements from the end points makes all these pieces vertical.

## Main results

* `FurtherTheorems.BraidDetection.exists_push_of_paths`: a push with given values near some points.
* `FurtherTheorems.BraidDetection.exists_vertical_ends`: the tangle with vertical ends.
-/

open Set Metric Topology Filter Function Knot FurtherTheory.TangleClosure FloerLinks.GrigsbyNi
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c : ℕ}

/-- Where the height of a curve is not stationary, the curve is the graph of a smooth path over the
height. -/
theorem exists_path_of_ne_zero {γ : ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s₀ : ℝ}
    (hne : (deriv γ s₀).2 ≠ 0) :
    ∃ (Z : ℝ → ℂ) (lo hi : ℝ), (γ s₀).2 ∈ Ioo lo hi ∧ ContDiffOn ℝ ∞ Z (Icc lo hi) ∧
      Z (γ s₀).2 = (γ s₀).1 ∧ ∀ᶠ s in 𝓝 s₀, Z (γ s).2 = (γ s).1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : s₀ + s₀ - s₀ = s₀ := add_sub_cancel_right s₀ s₀
    obtain ⟨Z, lo, hi, h1, h2, h3, h4⟩ := exists_end_path (γ := fun s => γ (s₀ + s₀ - s))
      (hγ.comp (contDiff_const.sub contDiff_id)) (s₀ := s₀) (by
        rw [deriv_comp_const_sub, hs, Prod.snd_neg]
        exact neg_pos.2 h)
    rw [hs] at h1 h3
    refine ⟨Z, lo, hi, h1, h2, h3, ?_⟩
    have hc : Tendsto (fun s => s₀ + s₀ - s) (𝓝 s₀) (𝓝 s₀) := by
      conv_rhs => rw [← hs]
      exact tendsto_const_nhds.sub tendsto_id
    filter_upwards [hc.eventually h4] with s h5
    rwa [sub_sub_cancel] at h5
  · exact exists_end_path hγ h

/-- **A push with given values.**  Over finitely many points of the end discs there is a push that
carries given paths over the height to vertical ones. -/
theorem exists_push_of_paths {ι : Type*} [Fintype ι] {p : ι → ℂ} {ℓ : ι → ℝ}
    (hp : ∀ e, ‖p e‖ < 1) (hℓ : ∀ e, ℓ e = 0 ∨ ℓ e = 1)
    (hinj : ∀ e e', p e = p e' → ℓ e = ℓ e' → e = e') {Z : ι → ℝ → ℂ} {lo hi : ι → ℝ}
    (hmem : ∀ e, ℓ e ∈ Ioo (lo e) (hi e)) (hZ : ∀ e, ContDiffOn ℝ ∞ (Z e) (Icc (lo e) (hi e)))
    (hZp : ∀ e, Z e (ℓ e) = p e) :
    ∃ (g : ℂ × ℝ → ℂ) (K : NNReal), IsPush g K ∧
      ∀ e, ∀ᶠ q in 𝓝 (p e, ℓ e), g q = p e - Z e q.2 := by
  -- the radius around the points
  obtain ⟨r, hr, hrball, hrsep⟩ : ∃ r : ℝ, 0 < r ∧ (∀ e, r ≤ 1 - ‖p e‖) ∧
      ∀ e e', p e ≠ p e' → 2 * r ≤ ‖p e - p e'‖ := by
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ (∀ e, r ≤ 1 - ‖p e‖) ∧
        ∀ e e', p e ≠ p e' → 2 * r ≤ ‖p e - p e'‖ := by
      refine (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and ((eventually_all.2 fun e => ?_).and
        (eventually_all.2 fun e => eventually_all.2 fun e' => ?_))
      · exact eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (sub_pos.2 (hp e)))
      · by_cases h : p e = p e'
        · exact Eventually.of_forall fun _ h' => absurd h h'
        exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
          (half_pos (norm_pos_iff.2 (sub_ne_zero.2 h))))).mono fun x hx _ => by linarith
    exact hev.exists
  choose C hC using fun e => exists_lipschitz_pointBump hr (p e)
  set ε : ℝ := 1 / (2 * ((∑ e, (C e : ℝ)) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  -- the width of the end zones
  obtain ⟨δ, ⟨hδ, hδ4⟩, hδI, hδε⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1 / 4) ∧
      (∀ e, Icc (ℓ e - 2 * δ) (ℓ e + 2 * δ) ⊆ Ioo (lo e) (hi e)) ∧
      ∀ e t, |t - ℓ e| ≤ 2 * δ → ‖p e - Z e t‖ ≤ ε := by
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, (0 < δ ∧ δ < 1 / 4) ∧
        (∀ e, Icc (ℓ e - 2 * δ) (ℓ e + 2 * δ) ⊆ Ioo (lo e) (hi e)) ∧
        ∀ e t, |t - ℓ e| ≤ 2 * δ → ‖p e - Z e t‖ ≤ ε := by
      have hball : ∀ {e : ι} {U : Set ℝ}, U ∈ 𝓝 (ℓ e) →
          ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t, |t - ℓ e| ≤ 2 * δ → t ∈ U := fun {e U} hU => by
        obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.1 hU
        refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
          (half_pos ha))).mono fun δ hδ t ht => hsub ?_
        rw [mem_ball, Real.dist_eq]
        linarith
      refine ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num)))).and
        ((eventually_all.2 fun e => ?_).and (eventually_all.2 fun e => ?_))
      · refine (hball (isOpen_Ioo.mem_nhds (hmem e))).mono fun δ h t ht => h t ?_
        exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · have hc : ContinuousAt (fun t => ‖p e - Z e t‖) (ℓ e) :=
          (continuousAt_const.sub ((hZ e).continuousOn.continuousAt
            (Icc_mem_nhds (hmem e).1 (hmem e).2))).norm
        exact hball (hc.eventually (eventually_le_nhds (by simpa [hZp] using hεpos)))
    exact hev.exists
  -- the displacements
  set w : ι → ℝ → ℂ := fun e t => levelCutoff δ (ℓ e) t • (p e - Z e t) with hw
  have hw0 : ∀ e t, 2 * δ ≤ |t - ℓ e| → w e t = 0 := fun e t h => by
    simp [hw, levelCutoff_eq_zero hδ h]
  have hws : ∀ e, ContDiff ℝ ∞ (w e) := fun e => contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt |t - ℓ e| (2 * δ) with h | h
    · have ht := hδI e (show t ∈ Icc (ℓ e - 2 * δ) (ℓ e + 2 * δ) from
        ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩)
      exact (contDiff_levelCutoff δ (ℓ e)).contDiffAt.smul
        (contDiffAt_const.sub ((hZ e).contDiffAt (Icc_mem_nhds ht.1 ht.2)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually
        (eventually_gt_nhds h)] with x hx
      exact hw0 e x (le_of_lt hx)
  have hwle : ∀ e t, ‖w e t‖ ≤ ε := fun e t => by
    rcases le_or_gt |t - ℓ e| (2 * δ) with h | h
    · have a := cutoff_mem_Icc δ (2 * δ) (t - ℓ e)
      have b := cutoff_mem_Icc δ (2 * δ) (ℓ e - t)
      rw [hw, norm_smul, Real.norm_eq_abs, levelCutoff, abs_of_nonneg (mul_nonneg a.1 b.1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ a.2 b.1 b.2)).trans (hδε e t h)
    · rw [hw0 e t h.le, norm_zero]
      exact hεpos.le
  have hfar : ∀ {e e' : ι} {t : ℝ}, ℓ e ≠ ℓ e' → |t - ℓ e| < δ → 2 * δ ≤ |t - ℓ e'| :=
    fun {e e' t} hne ht => by
    have h1 : |ℓ e - ℓ e'| = 1 := by
      rcases hℓ e with h | h <;> rcases hℓ e' with h' | h' <;> rw [h, h'] at hne ⊢ <;> simp at hne ⊢
    have := abs_sub_le (ℓ e) t (ℓ e')
    rw [h1, abs_sub_comm (ℓ e)] at this
    linarith
  have hwend : ∀ e t, t = 0 ∨ t = 1 → w e t = 0 := fun e t ht => by
    by_cases h : t = ℓ e
    · simp [hw, h, hZp]
    · refine hw0 e t ?_
      rcases ht with rfl | rfl <;> rcases hℓ e with h' | h' <;> rw [h'] at h ⊢ <;> simp at h ⊢ <;>
        linarith
  have hlip : ∀ t, LipschitzWith ((∑ e, C e) * ε.toNNReal)
      fun z => ∑ e, pointBump r (p e) z • w e t := fun t => by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ hεpos.le,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [← sub_smul, norm_smul, mul_right_comm]
    exact mul_le_mul ((hC e).norm_sub_le a b) (hwle e t) (norm_nonneg _) (by positivity)
  refine ⟨fun q => ∑ e, pointBump r (p e) q.1 • w e q.2, _,
    ⟨ContDiff.sum fun e _ => ((contDiff_pointBump r (p e)).comp contDiff_fst).smul
      ((hws e).comp contDiff_snd), ?_, hlip, fun z t hz => ?_,
      fun z => Finset.sum_eq_zero fun e _ => by rw [hwend e 0 (Or.inl rfl), smul_zero],
      fun z => Finset.sum_eq_zero fun e _ => by rw [hwend e 1 (Or.inr rfl), smul_zero]⟩,
    fun e => ?_⟩
  · refine NNReal.coe_lt_coe.1 ?_
    have h0 : 0 ≤ ∑ e, (C e : ℝ) := by positivity
    rw [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ hεpos.le, NNReal.coe_one, hε,
      mul_one_div, div_lt_one (by positivity)]
    linarith
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [pointBump_eq_zero hr, zero_smul]
    linarith [norm_sub_norm_le z (p e), hrball e]
  · have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 (p e, ℓ e), |q.2 - ℓ e| < δ :=
      (continuous_snd.sub continuous_const).abs.continuousAt.eventually
        (eventually_lt_nhds (by simpa using hδ))
    have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 (p e, ℓ e), ‖q.1 - p e‖ < r / 2 :=
      (continuous_fst.sub continuous_const).norm.continuousAt.eventually
        (eventually_lt_nhds (by simpa using hr))
    filter_upwards [h1, h2] with q hq1 hq2
    rw [Finset.sum_eq_single e (fun e' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h),
      pointBump_eq_one hr hq2.le, one_smul]
    · simp only [hw, levelCutoff_eq_one hδ hq1.le, one_smul]
    · by_cases hl : ℓ e = ℓ e'
      · have h3 := hrsep e e' fun h => hne (hinj e e' h hl).symm
        have h4 := norm_sub_le_norm_sub_add_norm_sub (p e) q.1 (p e')
        rw [norm_sub_rev (p e) q.1] at h4
        rw [pointBump_eq_zero hr (by linarith), zero_smul]
      · rw [hw0 e' _ (hfar hl hq1), smul_zero]

/-- **Every balanced tangle is isotopic relative to the boundary to one with vertical ends.** -/
theorem exists_vertical_ends (T : BalancedTangle n c) :
    ∃ S : BalancedTangle n c, T.IsotopicRelBoundary S ∧ (∀ p, endPoint S p = endPoint T p) ∧
      ∀ i b, ∀ᶠ s in 𝓝 (bif b then (1 : ℝ) else 0), (S.arc i s).1 = (endPoint S (i, b)).1 := by
  have hne : ∀ q : Fin n × Bool, (deriv (T.arc q.1) (bif q.2 then 1 else 0)).2 ≠ 0 := by
    rintro ⟨i, b⟩
    cases b
    exacts [T.arc_zero_transverse i, T.arc_one_transverse i]
  choose Z lo hi hmem hZ hZp hev using fun q : Fin n × Bool =>
    exists_path_of_ne_zero (T.arc_contDiff q.1) (hne q)
  obtain ⟨g, K, hg, hgp⟩ := exists_push_of_paths (p := fun q => (endPoint T q).1)
    (ℓ := fun q => (endPoint T q).2) (fun q => mem_ball_zero_iff.1 (endPoint_mem T q).1)
    (fun q => (endPoint_mem T q).2) (fun q q' h h' => endPoint_injective T (Prod.ext h h'))
    hmem hZ hZp
  obtain ⟨S, hS, hSa, -⟩ := hg.exists_pushed T
  have hend : ∀ p, endPoint S p = endPoint T p := fun p =>
    (hSa p.1 _).trans (hg.pushMap_eq_self ⟨endDiscs_subset_cylinder (endPoint_mem T p),
      fun h => notMem_endDiscs_of_mem_openCylinder h (endPoint_mem T p)⟩ 1)
  refine ⟨S, hS, hend, fun i b => ?_⟩
  have hc := (T.arc_contDiff i).continuous.continuousAt (x := bif b then (1 : ℝ) else 0)
  filter_upwards [hc.eventually (hgp (i, b)), hev (i, b)] with s h1 h2
  rw [hSa, hend]
  show (T.arc i s).1 + (1 : ℝ) • g (T.arc i s) = _
  rw [h1, h2, one_smul, add_sub_cancel]

end FurtherTheorems.BraidDetection

end
