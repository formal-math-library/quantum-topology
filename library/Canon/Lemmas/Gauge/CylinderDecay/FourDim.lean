/-
Uniform bounds on the curvature of a flow of finite energy, from the system on four-space.
-/
import Canon.Lemmas.Gauge.CylinderDecay.FourDimSystem
import Canon.Lemmas.Gauge.CurvatureEstimates.EpsilonRegularity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bounds on the curvature of a flow of finite energy

The energy of the time translates of a flow on a fixed bounded part of four-space tends to zero, so
by epsilon-regularity the curvature tends to zero uniformly on compact parts of the coordinate
systems, and by Bernstein's estimate all its covariant derivatives in four-space stay bounded.

## Main results

* `Gauge.CylinderDecay.Model.IsFlow.eventually_norm_curv_le`: the curvature tends to zero.
* `Gauge.CylinderDecay.Model.IsFlow.exists_covNormSq_le`: its covariant derivatives are bounded.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace Gauge.CylinderDecay

/-- The point given by time and place depends continuously on them. -/
theorem continuous_join : Continuous fun q : ℝ × Coord => join q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp
    (Continuous.finCons (A := fun _ : Fin 4 => ℝ) continuous_fst continuous_snd)

/-- Reading four-space as time and place preserves the volume. -/
theorem measurePreserving_timePlace :
    MeasurePreserving (fun p : Space 4 => (timeOf p, placeOf p)) volume (volume.prod volume) := by
  have h : MeasurePreserving (fun p : Space 4 =>
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 (WithLp.ofLp p)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 4))
  refine (congrArg (fun f => MeasurePreserving f volume (volume.prod volume))
    (funext fun p => ?_)).mpr h
  ext i <;> simp [timeOf, placeOf, MeasurableEquiv.piFinSuccAbove, Fin.tail]

/-- Reading four-space as time and place is a measurable embedding. -/
theorem measurableEmbedding_timePlace :
    MeasurableEmbedding fun p : Space 4 => (timeOf p, placeOf p) :=
  (timeOf.prod placeOf).continuous.measurableEmbedding fun p q h => by
    rw [← join_timeOf_placeOf p, ← join_timeOf_placeOf q]
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at h
    rw [h.1, h.2]

/-- The time and the place of two points are at most as far apart as the points. -/
theorem dist_timeOf_le (p q : Space 4) : dist (timeOf p) (timeOf q) ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact PiLp.norm_apply_le (p - q) 0

/-- The places of two points are at most as far apart as the points. -/
theorem dist_placeOf_le (p q : Space 4) : dist (placeOf p) (placeOf q) ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => PiLp.norm_apply_le (p - q) i.succ

/-- Adding a time to a point given by time and place. -/
theorem join_add_join (s c : ℝ) (x : Coord) : join s x + join c 0 = join (s + c) x := by
  rw [← join_timeOf_placeOf (join s x + join c 0)]
  simp

namespace Model.IsFlow

variable {ι : Type*} [Fintype ι] {Y : Model ι} {a : ℝ → ι → Fin 3 → Coord → Fib}
  (ha : Y.IsFlow a) {γ : ι}
include ha

/-- The flow equation bounds the curvature on four-space by the curvature of the slices. -/
theorem exists_covNormSq_zero_le {L : Set Coord} (hL : IsCompact L) (hLQ : L ⊆ Y.Q γ) :
    ∃ C, 0 ≤ C ∧ ∀ p : Space 4, 0 < timeOf p → placeOf p ∈ L →
      covNormSq fibBracket (flowForm a γ) 0 p ≤
        C * ∑ i, ‖Gauge.CylinderDecay.curv (a (timeOf p) γ) i (placeOf p)‖ ^ 2 := by
  obtain ⟨μ, hμ, hμL⟩ := Y.exists_ellipticity hL hLQ
  refine ⟨16 * ((μ ^ 2)⁻¹ + 1), by positivity, fun p ht hx => ?_⟩
  have hp : p ∈ cylinder (Y.Q γ) := ⟨ht, hLQ hx⟩
  set F := CurvatureEstimates.curv fibBracket (flowForm a γ)
  set S := ∑ i, ‖Gauge.CylinderDecay.curv (a (timeOf p) γ) i (placeOf p)‖ ^ 2 with hS
  set E := ∑ i : Fin 3, ‖F 0 i.succ p‖ ^ 2 with hE
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hE' : μ * E ≤ ∑ i : Fin 3, ‖F 0 i.succ p‖ *
      ‖Gauge.CylinderDecay.curv (a (timeOf p) γ) i (placeOf p)‖ := by
    refine (mul_sum_norm_sq_le (H := Y.N γ (placeOf p)) (hμL _ hx).2 _).trans
      (Finset.sum_le_sum fun i _ => ?_)
    simp only [← real_inner_smul_right, ← inner_sum]
    rw [ha.sum_smul_curv_zero hp i, ha.curv_flowForm_succ hp i, inner_neg_right]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hES : E ≤ (μ ^ 2)⁻¹ * S := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin 3 => ‖F 0 i.succ p‖)
      fun i => ‖Gauge.CylinderDecay.curv (a (timeOf p) γ) i (placeOf p)‖
    rw [← hE, ← hS] at h
    rcases (show 0 ≤ E from Finset.sum_nonneg fun i _ => by positivity).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    have h' : μ * √E ≤ √S := by
      refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
      rw [mul_assoc, Real.mul_self_sqrt h0.le, mul_comm (√S)]
      exact hE'.trans h
    rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv,
      Real.sqrt_sq hμ.le, inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]
    exact h'
  have h0 : ∀ j, ‖F 0 j p‖ ^ 2 ≤ ((μ ^ 2)⁻¹ + 1) * S := by
    refine Fin.cases ?_ fun i => ?_
    · rw [show F 0 0 p = 0 by simp [F, CurvatureEstimates.curv, fibBracket]]
      rw [norm_zero, zero_pow two_ne_zero]
      positivity
    · exact ((Finset.single_le_sum (f := fun i : Fin 3 => ‖F 0 i.succ p‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i)).trans hES).trans (by nlinarith)
  have h1 : ∀ i j, ‖F i j p‖ ^ 2 ≤ ((μ ^ 2)⁻¹ + 1) * S := by
    intro i j
    refine Fin.cases (h0 j) (fun i => ?_) i
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [show F i.succ 0 p = -F 0 i.succ p from curv_swap _ _ p, norm_neg]
      exact h0 _
    · have hB : ∀ l : Fin 3, ‖F (l + 1).succ (l + 2).succ p‖ ^ 2 ≤ ((μ ^ 2)⁻¹ + 1) * S :=
          fun l => by
        simp only [F, ha.curv_flowForm_succ hp l]
        refine (Finset.single_le_sum (f := fun i =>
          ‖Gauge.CylinderDecay.curv (a (timeOf p) γ) i (placeOf p)‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ l)).trans ?_
        nlinarith [inv_nonneg.2 (sq_nonneg μ)]
      obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by
        revert i j
        decide
      · rw [show F j.succ j.succ p = 0 by simp [F, CurvatureEstimates.curv, fibBracket]]
        rw [norm_zero, zero_pow two_ne_zero]
        positivity
      · have := hB (i + 2)
        rwa [show i + 2 + 1 = i by rw [add_assoc]; exact add_zero i,
          show i + 2 + 2 = i + 1 by rw [add_assoc]; rfl] at this
      · have := hB (i + 1)
        rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl,
          show i + 1 + 2 = i by rw [add_assoc]; exact add_zero i] at this
        rwa [show F i.succ (i + 2).succ p = -F (i + 2).succ i.succ p from curv_swap _ _ p,
          norm_neg]
  calc covNormSq fibBracket (flowForm a γ) 0 p
      ≤ ∑ _I : Fin (0 + 2) → Fin 4, ((μ ^ 2)⁻¹ + 1) * S :=
        Finset.sum_le_sum fun I _ => h1 (I 0) (I 1)
    _ = 16 * ((μ ^ 2)⁻¹ + 1) * S := by simp; ring

/-- The energy beyond a time tends to zero over every compact part of a coordinate system. -/
theorem tendsto_energy_tail {L : Set Coord} (hL : IsCompact L) (hLQ : L ⊆ Y.Q γ) :
    Tendsto (fun T : ℝ => ∫ q in Ici T ×ˢ L,
      ∑ i, ‖Gauge.CylinderDecay.curv (a q.1 γ) i q.2‖ ^ 2 ∂volume.prod volume) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume.prod volume)
    (f := fun q : ℝ × Coord => ∑ i, ‖Gauge.CylinderDecay.curv (a q.1 γ) i q.2‖ ^ 2)
    (s := fun T : ℝ => Ici T ×ˢ L) (fun T => measurableSet_Ici.prod hL.measurableSet)
    (fun S T hST => prod_mono (Ici_subset_Ici.2 hST) Subset.rfl) ⟨1, ha.finite γ L hLQ hL⟩
  have h0 : (⋂ T : ℝ, Ici T ×ˢ L) = ∅ := eq_empty_iff_forall_notMem.2 fun q hq => by
    have := (mem_iInter.1 hq (q.1 + 1)).1
    simp only [mem_Ici] at this
    linarith
  simpa [h0] using h

/-- Balls around the places of a compact set on which, at late times, the curvature is small, and
on which Bernstein's estimate holds uniformly. -/
theorem exists_radius {K : Set Coord} (hK : IsCompact K) (hKQ : K ⊆ Y.Q γ) :
    ∃ r > 0,
      (∀ δ > 0, ∀ᶠ c in atTop, ∀ x ∈ K, ∀ p ∈ closedBall (join 2 x) r,
        (r - dist p (join 2 x)) ^ 2 * √(covNormSq fibBracket (flowForm a γ) 0 (p + join c 0)) ≤ δ) ∧
      ∀ k M, ∃ C, ∀ c ≥ 0, ∀ x ∈ K,
        (∀ p ∈ closedBall (join 2 x) (r / 2),
          covNormSq fibBracket (flowForm a γ) 0 (p + join c 0) ≤ M) →
        covNormSq fibBracket (flowForm a γ) k (join 2 x + join c 0) ≤ C := by
  obtain ⟨ρ, hρ, hρQ⟩ := hK.exists_cthickening_subset_open (Y.isOpen_Q γ) hKQ
  set L := cthickening ρ K with hLdef
  set r := min 1 (ρ / 2)
  have hr : 0 < r := lt_min one_pos (half_pos hρ)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hL : IsCompact L := hK.cthickening
  set U : Set (Space 4) := {p | timeOf p ∈ Ioo (1 / 2 : ℝ) 4 ∧ placeOf p ∈ thickening ρ K}
  set L' : Set (Space 4) := (fun q : ℝ × Coord => join q.1 q.2) '' (Icc (1 / 2 : ℝ) 4 ×ˢ L)
  have hU : IsOpen U := (isOpen_Ioo.preimage timeOf.continuous).inter
    (isOpen_thickening.preimage placeOf.continuous)
  have hUL : U ⊆ L' := fun p hp =>
    ⟨(timeOf p, placeOf p), ⟨Ioo_subset_Icc_self hp.1, thickening_subset_cthickening _ _ hp.2⟩,
      join_timeOf_placeOf p⟩
  have hL'Q : L' ⊆ cylinder (Y.Q γ) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨by rw [timeOf_join]; linarith [hq.1.1], by rw [placeOf_join]; exact hρQ hq.2⟩
  obtain ⟨μ, hsys⟩ := ha.exists_isSystem hU
    ((isCompact_Icc.prod hL).image continuous_join) hUL hL'Q
  have hball : ∀ x ∈ K, closedBall (join 2 x) r ⊆ U := by
    intro x hx p hp
    rw [mem_closedBall] at hp
    have ht := abs_le.1 ((Real.dist_eq _ _).symm.le.trans ((dist_timeOf_le p _).trans hp))
    rw [timeOf_join] at ht
    refine ⟨⟨by linarith, by linarith⟩, mem_thickening_iff.2 ⟨x, hx, ?_⟩⟩
    have := (dist_placeOf_le p (join 2 x)).trans hp
    rw [placeOf_join] at this
    linarith [min_le_right 1 (ρ / 2)]
  refine ⟨r, hr, fun δ hδ => ?_, fun k M => ?_⟩
  · obtain ⟨ε, hε, hreg⟩ := hsys.exists_energy_threshold hδ
    obtain ⟨C, hC0, hC⟩ := ha.exists_covNormSq_zero_le hL hρQ
    have hsmall : ∀ᶠ c in atTop, C * (∫ q in Ici c ×ˢ L,
        ∑ i, ‖Gauge.CylinderDecay.curv (a q.1 γ) i q.2‖ ^ 2 ∂volume.prod volume) ≤ ε := by
      have := (ha.tendsto_energy_tail hL hρQ).const_mul C
      rw [mul_zero] at this
      exact this.eventually (eventually_le_nhds hε)
    filter_upwards [hsmall, eventually_ge_atTop 1] with c hc hc1 x hx p hp
    have hc0 : (0 : ℝ) ≤ c := by linarith
    rw [← covNormSq_comp_add]
    refine hreg ⟨c, hc0⟩ (join 2 x) r hr hr1 (hball x hx) ?_ p hp
    -- the energy of the translate on the ball
    set ψ : Space 4 → ℝ × Coord := fun q => (timeOf (q + join c 0), placeOf (q + join c 0))
    have hψ : MeasurePreserving ψ volume (volume.prod volume) :=
      measurePreserving_timePlace.comp (measurePreserving_add_right volume (join c 0))
    have hψe : MeasurableEmbedding ψ :=
      measurableEmbedding_timePlace.comp (measurableEmbedding_addRight _)
    have hsub : ball (join 2 x) r ⊆ ψ ⁻¹' (Ici c ×ˢ L) := fun q hq => by
      have hqU := hball x hx (ball_subset_closedBall hq)
      simp only [ψ, mem_preimage, mem_prod, mem_Ici, map_add, timeOf_join, placeOf_join, add_zero]
      exact ⟨by linarith [hqU.1.1], thickening_subset_cthickening _ _ hqU.2⟩
    set g : ℝ × Coord → ℝ := fun q => C * ∑ i, ‖Gauge.CylinderDecay.curv (a q.1 γ) i q.2‖ ^ 2
    have hg : IntegrableOn g (Ici c ×ˢ L) (volume.prod volume) :=
      ((ha.finite γ L hρQ hL).mono_set (prod_mono (Ici_subset_Ici.2 hc1) Subset.rfl)).const_mul C
    have hgψ : IntegrableOn (g ∘ ψ) (ψ ⁻¹' (Ici c ×ˢ L)) :=
      (hψ.integrableOn_comp_preimage hψe).2 hg
    calc ∫ q in ball (join 2 x) r,
          covNormSq fibBracket (fun i y => flowForm a γ i (y + join c 0)) 0 q
        ≤ ∫ q in ball (join 2 x) r, g (ψ q) := by
          refine setIntegral_mono_on ?_ (hgψ.mono_set hsub) measurableSet_ball fun q hq => ?_
          · exact (((contDiffOn_covNormSq hU (hsys.smooth ⟨c, hc0⟩) 0).continuousOn.mono
              (hball x hx)).integrableOn_compact (isCompact_closedBall _ _)).mono_set
              ball_subset_closedBall
          · obtain ⟨h1, h2⟩ := hsub hq
            rw [covNormSq_comp_add]
            exact hC _ (by simp only [ψ, mem_Ici] at h1; linarith) h2
      _ ≤ ∫ q in ψ ⁻¹' (Ici c ×ˢ L), g (ψ q) := setIntegral_mono_set hgψ
          (Eventually.of_forall fun q => mul_nonneg hC0
            (Finset.sum_nonneg fun i _ => by positivity))
          hsub.eventuallyLE
      _ = ∫ q in Ici c ×ˢ L, g q ∂volume.prod volume := hψ.setIntegral_preimage_emb hψe g _
      _ ≤ ε := by simpa only [g, integral_const_mul] using hc
  · obtain ⟨C, hC⟩ := hsys.exists_covNormSq_le k (half_pos hr) M
    refine ⟨C, fun c hc x hx hM => ?_⟩
    rw [← covNormSq_comp_add]
    exact hC ⟨c, hc⟩ (join 2 x)
      ((closedBall_subset_closedBall (half_le_self hr.le)).trans (hball x hx))
      (fun p hp => (covNormSq_comp_add _ _ _ _ _).trans_le (hM p hp)) k le_rfl

/-- The curvature of a flow of finite energy tends to zero uniformly on compact parts of every
coordinate system. -/
theorem eventually_norm_curv_le (γ : ι) {K : Set Coord} (hK : IsCompact K) (hKQ : K ⊆ Y.Q γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i, ∀ x ∈ K, ‖Gauge.CylinderDecay.curv (a t γ) i x‖ ≤ ε := by
  obtain ⟨r, hr, hsmall, -⟩ := ha.exists_radius hK hKQ
  have h := hsmall (r ^ 2 * ε) (by positivity)
  filter_upwards [(tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id).eventually h,
    eventually_gt_atTop 0] with t ht ht0 i x hx
  have h1 := ht x hx (join 2 x) (mem_closedBall_self hr.le)
  rw [dist_self, sub_zero, join_add_join, show (2 : ℝ) + (id t + -2) = t by simp] at h1
  refine le_trans ?_ (le_of_mul_le_mul_left h1 (by positivity))
  have hp : join t x ∈ cylinder (Y.Q γ) := ⟨by simpa using ht0, by simpa using hKQ hx⟩
  have h2 := norm_covTensor_le (β := fibBracket) (a := flowForm a γ) 0
    ![(i + 1).succ, (i + 2).succ] (join t x)
  rw [covTensor_pair, ha.curv_flowForm_succ hp, timeOf_join, placeOf_join] at h2
  exact h2

/-- All covariant derivatives of the curvature of a flow of finite energy on four-space are bounded
over compact parts of every coordinate system. -/
theorem exists_covNormSq_le (γ : ι) {K : Set Coord} (hK : IsCompact K) (hKQ : K ⊆ Y.Q γ) (k : ℕ) :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ x ∈ K,
      covNormSq fibBracket (cylinderForm fun s => a s γ) k (join t x) ≤ C := by
  obtain ⟨r, hr, hsmall, hbern⟩ := ha.exists_radius hK hKQ
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hsmall 1 one_pos)
  obtain ⟨C, hC⟩ := hbern k ((4 / r ^ 2) ^ 2)
  -- early times: a compact set
  have hcont : ContinuousOn (fun q : ℝ × Coord =>
      covNormSq fibBracket (flowForm a γ) k (join q.1 q.2)) (Icc 1 (max T 0 + 2) ×ˢ K) := by
    refine (CurvatureEstimates.contDiffOn_covNormSq (isOpen_cylinder (Y.isOpen_Q γ))
      (ha.contDiffOn_flowForm γ) k).continuousOn.comp continuous_join.continuousOn fun q hq => ?_
    exact ⟨by rw [timeOf_join]; linarith [hq.1.1], by rw [placeOf_join]; exact hKQ hq.2⟩
  obtain ⟨C', hC'⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hcont
  refine ⟨max C C', fun t ht x hx => ?_⟩
  rcases le_or_gt t (max T 0 + 2) with h | h
  · exact ((le_abs_self _).trans (hC' (t, x) ⟨⟨ht, h⟩, hx⟩)).trans (le_max_right _ _)
  -- late times: Bernstein's estimate
  refine le_trans ?_ (le_max_left _ _)
  have hc : t - 2 ≥ 0 := by linarith [le_max_right T 0]
  rw [show join t x = join 2 x + join (t - 2) 0 by rw [join_add_join]; ring_nf]
  refine hC _ hc x hx fun p hp => ?_
  have h1 := hT (t - 2) (by linarith [le_max_left T 0]) x hx p
    (closedBall_subset_closedBall (half_le_self hr.le) hp)
  have hge : (r / 2) ^ 2 ≤ (r - dist p (join 2 x)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [mem_closedBall.1 hp]) 2
  have h2 : √(covNormSq fibBracket (flowForm a γ) 0 (p + join (t - 2) 0)) ≤ 4 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hge
      (Real.sqrt_nonneg (covNormSq fibBracket (flowForm a γ) 0 (p + join (t - 2) 0)))]
  exact (Real.sqrt_le_left (by positivity)).1 h2

end Model.IsFlow

end Gauge.CylinderDecay

end
