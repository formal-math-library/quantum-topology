/-
A smooth curve through marked surfaces with converging complex structures.
-/
import Canon.Lemmas.Analysis.SpecialCurve
import Canon.Lemmas.FurtherNotions.NearbyChoices.BeltramiFamily
import Canon.Lemmas.FurtherNotions.NearbyChoices.BeltramiLimit

/-!
# A smooth curve of marked surfaces

Marked surfaces of a compact surface `S` whose complex structures converge to that of `S` have a
subsequence on a smooth curve of marked surfaces that starts at `S`.

## Main result

* `FurtherNotions.exists_curve`: the curve.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Beltrami
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {X : ℕ → MarkedSurface S} {j : ℕ → EndomorphismField 𝓘(ℝ, ℂ) S}

/-- Every value between zero and one is taken by the smooth transition, the value one at one. -/
theorem exists_smoothTransition_eq {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    ∃ σ, Real.smoothTransition σ = w ∧ (w = 1 → σ = 1) := by
  by_cases h1 : w = 1
  · exact ⟨1, (Real.smoothTransition.one_of_one_le le_rfl).trans h1.symm, fun _ => rfl⟩
  · obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
      Real.smoothTransition.continuous.continuousOn (by
        rwa [Real.smoothTransition.zero_of_nonpos le_rfl,
          Real.smoothTransition.one_of_one_le le_rfl] :
        w ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1))
    exact ⟨σ, hσ, fun h => absurd h h1⟩

/-- **The special curve of marked surfaces.**  Marked surfaces whose complex structures tend to that
of the surface have a subsequence that lies on a smooth curve of marked surfaces. -/
theorem exists_curve (hj : ∀ n, IsStructure (X n) (j n))
    (hlim : Tendsto j atTop (𝓝 fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ)) :
    ∃ (φ : ℕ → ℕ) (c : ℝ → MarkedSurface S), StrictMono φ ∧
      IsSurfaceFamily univ (fun t => (c t).map) ∧ c 0 = .refl S ∧
      ∀ i : ℕ, c (2⁻¹ ^ i) = X (φ i) := by
  classical
  have hr : ∀ p : S, ∃ r > 0, closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target :=
    fun p => by
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero]⟩
  choose r hr0 hrt using hr
  choose u hus hub hul using fun p => exists_coefficients hj hlim p (hr0 p) (hrt p)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S => (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' ball (chartAt ℂ p p) (r p))
    (fun p => (chartAt ℂ p).isOpen_inter_preimage isOpen_ball)
    (fun q _ => mem_iUnion.2 ⟨q, mem_chart_source ℂ q, mem_ball_self (hr0 q)⟩)
  obtain ⟨φ, hφ, hφb⟩ := extraction_forall_of_eventually
    (P := fun i n => ∀ p ∈ t, ∀ k ∈ Finset.range (i + 1), ∀ z,
      ‖iteratedFDeriv ℝ k (u p n) z‖ ≤ SpecialCurve.size i)
    fun i => (Finset.eventually_all t).2 fun p _ => (Finset.eventually_all _).2 fun k _ =>
      hul p k _ (SpecialCurve.size_pos i)
  choose σ hσ hσ1 using fun (i : ℕ) (s : ℝ) => exists_smoothTransition_eq
    (w := SpecialCurve.weight i s) ⟨SpecialCurve.weight_nonneg i s, SpecialCurve.weight_le_one i s⟩
  let c : ℝ → MarkedSurface S := fun s =>
    if h : ∃ i, SpecialCurve.weight i s ≠ 0 then (X (φ h.choose)).cone (σ h.choose s) else .refl S
  have hc : ∀ i s, SpecialCurve.weight i s ≠ 0 → c s = (X (φ i)).cone (σ i s) := fun i s h => by
    have h' : ∃ i, SpecialCurve.weight i s ≠ 0 := ⟨i, h⟩
    rw [show c s = (X (φ h'.choose)).cone (σ h'.choose s) from dif_pos h',
      SpecialCurve.eq_of_weight_ne_zero h'.choose_spec h]
  have hc0 : ∀ s, (∀ i, SpecialCurve.weight i s = 0) → c s = .refl S := fun s h =>
    dif_neg fun ⟨i, hi⟩ => hi (h i)
  refine ⟨φ, c, hφ, ?_, hc0 0 SpecialCurve.weight_zero, fun i => ?_⟩
  · refine isSurfaceFamily_of_local_coefficient
      (fun s _ p => (c s).isOrientationPreservingOn p (mem_univ p)) fun q => ?_
    obtain ⟨p, hp, hq, hqb⟩ := mem_iUnion₂.1 (ht (mem_univ q))
    refine ⟨p, ball (chartAt ℂ p p) (r p),
      fun x => ∑' i, SpecialCurve.weight i x.1 • u p (φ i) x.2, hq, isOpen_ball.mem_nhds hqb,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr0 p]))).trans
        (hrt p), ?_, fun s _ z hz => ?_⟩
    · exact (SpecialCurve.contDiff_tsum_weight (fun i => hus p (φ i)) fun i k hk z =>
        hφb i p hp k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) z).contDiffOn
    · have hzt : z ∈ (chartAt ℂ p).target :=
        hrt p (closedBall_subset_closedBall (by linarith [hr0 p]) (ball_subset_closedBall hz))
      beta_reduce
      by_cases h : ∃ i, SpecialCurve.weight i s ≠ 0
      · obtain ⟨i, hi⟩ := h
        obtain ⟨h1, h2⟩ := hub p (φ i) z (ball_subset_closedBall hz)
        have hne := norm_pos_iff.1 ((norm_nonneg _).trans_lt (norm_dbarMap_lt
          (IsSurfaceFamily.det_mfderiv_comp_symm_pos (h := fun _ : Unit => (X (φ i)).map) (b := ())
            (fun p => (X (φ i)).isOrientationPreservingOn p (mem_univ p)) p hzt).2))
        rw [hc i s hi, SpecialCurve.tsum_weight_of_ne_zero hi fun i => u p (φ i) z,
          MarkedSurface.dbarMap_mfderiv_cone _ _ _ hzt, h2, mul_div_cancel_right₀ _ hne, hσ i s]
        refine ⟨?_, by rw [Complex.real_smul]⟩
        rw [norm_smul, Real.norm_of_nonneg (SpecialCurve.weight_nonneg i s)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (SpecialCurve.weight_le_one i s)).trans_lt h1
      · have h' : ∀ i, SpecialCurve.weight i s = 0 := fun i => not_not.1 fun hi => h ⟨i, hi⟩
        have h0 := (X 0).dbarMap_mfderiv_cone 0 p hzt
        rw [(X 0).cone_zero, Real.smoothTransition.zero_of_nonpos le_rfl, Complex.ofReal_zero,
          zero_mul] at h0
        rw [hc0 s h']
        simp only [h', zero_smul, tsum_zero, norm_zero]
        exact ⟨zero_lt_one, h0⟩
  · have h1 := SpecialCurve.weight_self i
    rw [hc i _ (by rw [h1]; exact one_ne_zero), hσ1 i _ h1, MarkedSurface.cone_one]

end FurtherNotions
