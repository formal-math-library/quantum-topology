/-
The number of monopoles in a region for nearby metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits

/-!
# Monopoles in a region persist

A family with one parameter changes the metric and the perturbation of a four-manifold with ends.
The monopoles are counted in a region only.  If for one value of the parameter those of dimension
zero in the region are regular and do not lie on its border, then for nearby values their number is
the same.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.eventually_number_eq_of_condition`
-/

open scoped ContDiff Topology
open Set Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M]

-- The flow of trajectories which are lost at the end `k` is at most `B k`.
variable {B : κ → ℕ} (hB : ∀ k, (N k).IsFlowBound (B k)) (hE : finrank ℝ E = 4)
  {R : S.Family (Unit × ℝ)} (hR : R.HasRegularEnds W fun _ _ => ()) {P : S.Family Unit}
  (hP : P.HasRegularEnds W fun _ _ => ()) {t : ℝ} (hRP : R.AgreesAt ((), t) P ())
include hB hE hR hP hRP

/-- **The number of monopoles in a region for nearby values** of a parameter is the same, if for the
value `t` those of dimension zero in the region `b ≤ 0` are regular and do not lie on its border,
and if there are none of slightly smaller dimensions there. -/
theorem eventually_number_eq_of_condition {b : (M → PairSpace) → ℝ}
    (hb : S.theory.IsCondition fun _ : Unit => b)
    (h0 : ∀ x d, -2 * ∑ k, (B k : ℤ) ≤ d → d ≤ 0 → ∀ z ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x d), b z.2 ≤ 0 →
        d = 0 ∧ b z.2 < 0 ∧ (P.problem fun _ _ => ()).IsRegular z) :
    ∀ᶠ t' in 𝓝 t, ∀ {P' : S.Family Unit} (hP' : P'.IsCylindrical W), R.AgreesAt ((), t') P' () →
      ∀ {r d o₀} (σ : W.SignSystem r d o₀) x, (P'.problem fun _ _ => ()).number
        {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0} (σ.signs hP' x).sgn =
          (P.problem fun _ _ => ()).number {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0}
            (σ.signs hP.toIsCylindrical x).sgn := by
  have hκ (k : κ) := (hR.isRegular k).finite_criticalClass
  have hb' : S.theory.IsCondition fun _ : Unit × ℝ => b :=
    hb.precomp (f := fun _ => ()) contDiff_const
  have h3 : (0 : ℤ) ≤ ∑ k, (B k : ℤ) := Finset.sum_nonneg fun k _ => (B k).cast_nonneg
  -- monopoles for nearby values in the region
  have h1 : ∀ᶠ l in 𝓝 ((), t), ∀ x, ∀ d ∈ Icc (1 - ∑ k, (B k : ℤ)) 1, ∀ v, (l, v) ∈
      (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) x d) → b v ≤ 0 →
        d = 1 ∧ b v < 0 ∧ (R.problem fun _ _ => ()).IsRegularAt (l, v) := by
    refine eventually_all.2 fun x => (eventually_all_finite (finite_Icc _ _)).2 fun d hd => ?_
    by_contra h1
    obtain ⟨l, hl, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h1)
    push Not at h1
    choose v hv hvb hv' using h1
    obtain ⟨φ, hφ, ⟨l', v'⟩, s, d', hl', hz, h4, h5, h6, -, h7⟩ :=
      hR.exists_limit_of_reaches hl.isCompact_insert_range hB (z := fun n => (l n, v n))
        fun n => ⟨hv n, .inr ⟨n, rfl⟩⟩
    obtain rfl : l' = ((), t) := tendsto_nhds_unique hl' (hl.comp hφ.tendsto_atTop)
    obtain ⟨h8, h9, h10⟩ := h0 s (d' - 1) (by linarith [hd.1]) (by linarith [hd.2]) ((), v')
      (mem_solutions_of_agreesAt hR.toHasRegularSlices hP.toHasRegularSlices hRP hz
        (by simp [finrank_zero_of_subsingleton (M := Unit)]))
      (le_of_tendsto' (h7 hb') fun n => hvb _)
    obtain rfl : d' = d := h5.antisymm (by linarith [hd.2])
    obtain ⟨rfl, h11⟩ := h6 rfl
    rw [← comp_problem hRP] at h10
    obtain ⟨n, h12, h13⟩ := (((h7 hb').eventually_lt_const h9).and (hR.eventually_isRegularAt hE
      (fun n => hv (φ n)) hz ⟨hl', h11⟩ h10)).exists
    exact hv' _ (by linarith) h12 h13
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1
    (((Continuous.prodMk_right ()).tendsto t).eventually h1)
  have h6 {l : Unit × ℝ} (hl : l.2 ∈ Metric.ball t δ) {x v}
      (hv : (l, v) ∈ (R.problem fun _ _ => ()).solutions
        (W.ofDimension (R.problem fun _ _ => ()) x 1)) (hvb : b v ≤ 0) :
      b v < 0 ∧ (R.problem fun _ _ => ()).IsRegularAt (l, v) :=
    (h5 _ hl x 1 ⟨by linarith, le_rfl⟩ v hv hvb).2
  filter_upwards [Metric.ball_mem_nhds t hδ] with t' ht' P' hP' hRP' r d o₀ σ x
  -- a path between the two values
  let g (s : ℝ) : ℝ := t + (t' - t) * Real.smoothTransition (s + 1 / 2)
  have hg : ContDiff ℝ ∞ fun p : Unit × ℝ => ((), g p.2) := contDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))))
  have hgδ (s) : g s ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq] at ht' ⊢
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht'
  have hRg : (R.comp hg).HasRegularEnds W fun _ _ => () :=
    hR.comp hg (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  have h7 {s d z} (hz : z ∈ ((R.comp hg).problem fun _ _ => ()).solutions
      (W.ofDimension ((R.comp hg).problem fun _ _ => ()) s d)) : (((), g z.1.2), z.2) ∈
        (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) s d) :=
    mem_solutions_of_agreesAt hRg.toHasRegularSlices hR.toHasRegularSlices (R.agreesAt_comp hg z.1)
      hz rfl
  have h8 {z} (hz : z ∈ ((R.comp hg).problem fun _ _ => ()).solutions
      (W.ofDimension ((R.comp hg).problem fun _ _ => ()) x 1)) (hzb : b z.2 < 0) :
      ((R.comp hg).problem fun _ _ => ()).IsRegularAt z := (h6 (hgδ z.1.2) (h7 hz) hzb.le).2
  let F (i : ℤˣ) : S.Family Unit := if i = 1 then P' else P
  have hF (i : ℤˣ) : (F i).IsCylindrical W := by
    change (if i = 1 then P' else P).IsCylindrical W
    split_ifs
    exacts [hP', hP.toIsCylindrical]
  refine σ.number_eq_of_isCompact_of_condition hE hRg.toHasRegularSlices hb' (F := F)
    (c := fun _ _ => ()) (b' := fun _ => b) hF (fun i => ?_) (fun z hz => ?_)
    (fun z hz _ hzb y => ?_) fun z hz _ hzb => h8 hz hzb
  · refine Eventually.mono ?_ fun l hl => ⟨hl, rfl, rfl⟩
    rcases Int.units_eq_one_or i with rfl | rfl
    · filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < (((1 : ℤˣ) : ℤ) : ℝ) by norm_num)] with m hm
      have h9 : g m = t' := by
        simp only [g]
        rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]
      exact (R.agreesAt_comp hg ((), m)).trans (h9 ▸ hRP')
    · filter_upwards [gt_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -1 / 2 by norm_num)] with m hm
      have h9 : g m = t := by
        simp only [g]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
      exact (R.agreesAt_comp hg ((), m)).trans (h9 ▸ hRP)
  · obtain ⟨φ, hφ, z', s, d, h9, hz', h10, h11, h12, -, h13⟩ := hRg.exists_limit_of_reaches
      (isCompact_univ.prod isCompact_Icc) hB fun n => ⟨(hz n).1, mem_univ _, (hz n).2.1⟩
    obtain ⟨rfl, h14, -⟩ := h5 _ (hgδ z'.1.2) s d ⟨h10, h11⟩ z'.2 (h7 hz')
      (le_of_tendsto' (h13 hb') fun n => (hz (φ n)).2.2.le)
    obtain ⟨rfl, h15⟩ := h12 rfl
    exact ⟨z', hz', h14, φ, hφ, h9, h15⟩
  · obtain ⟨L, hL, -⟩ := hz.2.2
    obtain ⟨e, he⟩ := (Problem.isRegularAt_iff hL).1 (h8 hz hzb)
    rw [hL.linearization_eq]
    exact ⟨_, (DFunLike.congr_fun he _).symm.trans (e.apply_symm_apply y)⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
