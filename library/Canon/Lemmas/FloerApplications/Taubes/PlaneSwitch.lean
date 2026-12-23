/-
The switch of the end of the hyperboloid plane read in its coordinate.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneEnd
import Canon.Lemmas.FloerApplications.Taubes.PlaneTransport
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The switch of the end in the coordinate of the plane

The coordinate of the end is `log ‖w‖ / (2π) + b` up to a term that decays like `1 / ‖w‖`.  So
the switch at time `T` on the end is, in the coordinate `w`, a switch far out of a width that does
not depend on `T`, exponentially near the radial switch with the logarithm in its place.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.PlaneChart.exists_endSwitch`: the switch of the end.
-/

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- The transition function is Lipschitz. -/
theorem exists_lipschitz_smoothTransition :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |Real.smoothTransition x - Real.smoothTransition y| ≤ L * |x - y| := by
  obtain ⟨L, hL⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨L, L.2, fun x y => ?_⟩
  have h := hL.dist_le_mul _ (projIcc 0 1 zero_le_one x).2 _ (projIcc 0 1 zero_le_one y).2
  rw [Real.smoothTransition.projIcc, Real.smoothTransition.projIcc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
  have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at this
  exact this

variable {v : Parametrisation Space3} {p : v.Domain}

theorem re_endCoordinate (z : v.Domain) :
    (endCoordinate v p 1 z).re =
      -(Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖) / (2 * Real.pi) := by
  rw [endCoordinate, Units.val_one, Int.cast_one,
    show (-((1 : ℂ) / (2 * Real.pi))) = ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.log_re]
  ring

open Classical in
/-- The switch at time `T` on the positive end at `p`, read in the coordinate. -/
def PlaneChart.endSwitch (P : PlaneChart v) (p : v.Domain) (T : ℝ) (w : ℂ) : ℝ :=
  if P.point w ∈ (chartAt ℂ p).source then
    Real.smoothTransition (T - (endCoordinate v p 1 (P.point w)).re)
  else 1

variable [T2Space v.Domain] (P : PlaneChart v)

/-- Over a compact part of the plane the coordinate of the end is bounded above. -/
theorem exists_endCoordinate_le (hp : v.punctures = {p}) (R : ℝ) :
    ∃ m : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → P.point w ∈ (chartAt ℂ p).source →
      (endCoordinate v p 1 (P.point w)).re ≤ m := by
  set φ := chartAt ℂ p
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hmiss : p ∉ P.point '' Metric.closedBall 0 R := by
    rintro ⟨w, -, e⟩
    exact ((interior_eq_compl hp).subset (P.point_mem w)) e
  have hN : φ.symm ⁻¹' (P.point '' Metric.closedBall 0 R)ᶜ ∈ 𝓝 (φ p) := by
    refine (φ.continuousAt_symm (φ.map_source hps)).preimage_mem_nhds ?_
    rw [φ.left_inv hps]
    exact (((isCompact_closedBall (0 : ℂ) R).image
      P.contMDiff_point.continuous).isClosed.isOpen_compl).mem_nhds hmiss
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨-Real.log δ / (2 * Real.pi), fun w hw hsrc => ?_⟩
  have hle : δ ≤ ‖φ (P.point w) - φ p‖ := by
    by_contra h
    exact hball (show φ (P.point w) ∈ Metric.ball (φ p) δ by simpa [dist_eq_norm] using not_le.1 h)
      ⟨w, by simpa using hw, (φ.left_inv hsrc).symm⟩
  rw [re_endCoordinate]
  have := Real.log_le_log hδ hle
  gcongr

/-- **The switch of the end is a switch far out**, exponentially near a radial one, and the point
of the end at the time `T` lies in its band. -/
theorem PlaneChart.exists_endSwitch [CompactSpace v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hp : v.punctures = {p}) :
    ∃ d ℓ K T₀ : ℝ, 0 < ℓ ∧ ∀ T ≥ T₀,
      IsFarSwitch (P.endSwitch p T) (T + d) ℓ ∧
      (∃ β' : ℂ → ℝ, IsFarSwitch β' (T + d) ℓ ∧
        (∀ s t, β' (phase (-s) (-t)) = β' (phase (-s) 0)) ∧
        ∀ w, |P.endSwitch p T w - β' w| ≤ K * Real.exp (-(2 * Real.pi * T))) ∧
      ∀ t, v.endPoint p 1 (Real.exp (-(2 * Real.pi) * T), t) ∈ v.interior ∧
        ∃ s t', phase (-s) (-t') = P.coord (v.endPoint p 1 (Real.exp (-(2 * Real.pi) * T), t)) ∧
          T + d - ℓ ≤ s ∧ s ≤ T + d := by
  obtain ⟨b, C, R, hR, hbound⟩ := exists_endCoordinate_bound P hp
  obtain ⟨m, hm⟩ := exists_endCoordinate_le P hp (R + 1)
  obtain ⟨S₀, hend⟩ := exists_coord_endPoint hp
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_smoothTransition
  set C' := max C 0
  set E := C' / R
  have hE : 0 ≤ E := div_nonneg (le_max_right _ _) hR.le
  set ℓ := 2 * E + 1 with hℓ
  set d := -b + E with hd
  set a := Real.log (R + 1) / (2 * Real.pi) with ha
  have ha0 : 0 ≤ a := div_nonneg (Real.log_nonneg (by linarith)) Real.two_pi_pos.le
  refine ⟨d, ℓ, L * C' * Real.exp (-(2 * Real.pi * (d - ℓ))), |S₀| + |m| + |b| + |d| + a + ℓ + 1,
    by linarith, fun T hT => ?_⟩
  have l₁ := le_abs_self S₀
  have l₂ := le_abs_self m
  have l₃ := le_abs_self b
  have l₄ := neg_abs_le d
  have n₁ := abs_nonneg S₀
  have n₂ := abs_nonneg m
  have n₃ := abs_nonneg b
  have n₄ := abs_nonneg d
  -- large coordinates: the end coordinate is near the logarithm
  have hnear : ∀ w : ℂ, R ≤ ‖w‖ →
      |(endCoordinate v p 1 (P.point w)).re - (Real.log ‖w‖ / (2 * Real.pi) + b)| ≤ C' / ‖w‖ :=
    fun w hw => (hbound w hw).2.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
  have hnear' : ∀ w : ℂ, R ≤ ‖w‖ →
      |(endCoordinate v p 1 (P.point w)).re - (Real.log ‖w‖ / (2 * Real.pi) + b)| ≤ E :=
    fun w hw => (hnear w hw).trans (div_le_div_of_nonneg_left (le_max_right _ _) hR hw)
  have hlog : ∀ s t, Real.log ‖phase (-s) (-t)‖ / (2 * Real.pi) = s := fun s t => by
    rw [norm_cylinderPoint, Real.log_exp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hbig : ∀ s t, a ≤ s → R + 1 ≤ ‖phase (-s) (-t)‖ := fun s t hs => by
    rw [norm_cylinderPoint, ← Real.exp_log (show 0 < R + 1 by linarith)]
    rw [ha, div_le_iff₀ Real.two_pi_pos] at hs
    exact Real.exp_le_exp.2 (by linarith)
  -- the switch is complete on the middle
  have hone : ∀ w : ℂ, ‖w‖ ≤ R + 1 → P.endSwitch p T w = 1 := fun w hw => by
    rw [PlaneChart.endSwitch]
    split_ifs with h
    · exact Real.smoothTransition.one_of_one_le (by linarith [hm w hw h])
    · rfl
  have heq : ∀ w : ℂ, R ≤ ‖w‖ → P.endSwitch p T w =
      Real.smoothTransition (T - (endCoordinate v p 1 (P.point w)).re) := fun w hw =>
    if_pos (hbound w hw).1
  set β' : ℂ → ℝ := fun w =>
    Real.smoothTransition (T - (Real.log ‖w‖ / (2 * Real.pi) + b))
  have hone' : ∀ w : ℂ, ‖w‖ ≤ R + 1 → β' w = 1 := fun w hw => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : Real.log ‖w‖ / (2 * Real.pi) ≤ a := by
      rcases eq_or_ne w 0 with rfl | hw0
      · simpa using ha0
      · exact div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.2 hw0) hw)
          Real.two_pi_pos.le
    linarith
  have hsmooth : ContDiff ℝ ∞ (P.endSwitch p T) := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ (R + 1) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((continuous_norm.continuousAt.eventually_lt continuousAt_const h).mono
          fun x hx => hone x hx.le)
    · have hw : R < ‖w‖ := lt_of_lt_of_le (lt_add_one R) h
      have hsrc := (hbound w hw.le).1
      have hne : chartAt ℂ p (P.point w) - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun e =>
        ((interior_eq_compl hp).subset (P.point_mem w))
          ((chartAt ℂ p).injOn hsrc (mem_chart_source ℂ p) e)
      have : IsManifold 𝓘(ℂ) 1 v.Domain := IsManifold.of_le (n := ω) le_top
      have hV : IsOpen (P.point ⁻¹' (chartAt ℂ p).source) :=
        (chartAt ℂ p).open_source.preimage P.contMDiff_point.continuous
      have hdiff : DifferentiableOn ℂ (fun x => chartAt ℂ p (P.point x))
          (P.point ⁻¹' (chartAt ℂ p).source) := fun x hx =>
        (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (I := 𝓘(ℂ))
          (chart_mem_atlas ℂ p) hx).comp x
            (mdifferentiable_point P x))).differentiableWithinAt
      have hc : ContDiffAt ℝ ∞ (fun x => chartAt ℂ p (P.point x)) w :=
        ((hdiff.contDiffOn (n := ∞) hV).restrict_scalars ℝ).contDiffAt (hV.mem_nhds hsrc)
      refine ContDiffAt.congr_of_eventuallyEq (f := fun x => Real.smoothTransition
        (T - -(Real.log ‖chartAt ℂ p (P.point x) - chartAt ℂ p p‖) / (2 * Real.pi))) ?_ ?_
      · exact Real.smoothTransition.contDiffAt.comp w (contDiffAt_const.sub
          ((((hc.sub contDiffAt_const).norm ℝ hne).log (norm_ne_zero_iff.2 hne)).neg.div_const _))
      · filter_upwards [continuous_norm.continuousAt.eventually_const_lt hw] with x hx
        rw [heq x hx.le, re_endCoordinate]
  have hfar : IsFarSwitch (P.endSwitch p T) (T + d) ℓ := by
    refine ⟨⟨hsmooth, fun w => ?_, by linarith, fun s t hs => ?_⟩, by linarith, by linarith,
      fun s t hs => ?_⟩
    · rw [PlaneChart.endSwitch]
      split_ifs
      · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · have hR' : R ≤ ‖phase (-s) (-t)‖ := (lt_add_one R).le.trans (hbig s t (by linarith))
      have h := abs_le.1 (hnear' _ hR')
      rw [hlog] at h
      rw [heq _ hR']
      exact Real.smoothTransition.zero_of_nonpos (by linarith [h.1])
    · rcases le_or_gt ‖phase (-s) (-t)‖ (R + 1) with h | h
      · exact hone _ h
      · have h' := abs_le.1 (hnear' _ ((lt_add_one R).le.trans h.le))
        rw [hlog] at h'
        rw [heq _ ((lt_add_one R).le.trans h.le)]
        exact Real.smoothTransition.one_of_one_le (by linarith [h'.2])
  have hfar' : IsFarSwitch β' (T + d) ℓ := by
    refine ⟨⟨contDiff_iff_contDiffAt.2 fun w => ?_,
      fun w => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, by linarith,
      fun s t hs => ?_⟩, by linarith, by linarith, fun s t hs => ?_⟩
    · rcases eq_or_ne w 0 with rfl | hw
      · exact contDiffAt_const.congr_of_eventuallyEq
          ((continuous_norm.continuousAt.eventually_lt continuousAt_const
            (show ‖(0 : ℂ)‖ < R + 1 by simp; linarith)).mono fun x hx => hone' x hx.le)
      · exact Real.smoothTransition.contDiffAt.comp w (contDiffAt_const.sub
          (((((contDiffAt_id (𝕜 := ℝ)).norm ℝ hw).log (norm_ne_zero_iff.2 hw)).div_const _).add
            contDiffAt_const))
    · refine Real.smoothTransition.zero_of_nonpos ?_
      rw [hlog]
      linarith
    · refine Real.smoothTransition.one_of_one_le ?_
      rw [hlog]
      linarith
  refine ⟨hfar, ⟨β', hfar', fun s t => ?_, fun w => ?_⟩, fun t => ?_⟩
  · simp only [β', show phase (-s) 0 = phase (-s) (-0) by rw [neg_zero], hlog]
  · have hK : 0 ≤ L * C' * Real.exp (-(2 * Real.pi * (d - ℓ))) *
        Real.exp (-(2 * Real.pi * T)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hL (le_max_right _ _)) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    rcases le_or_gt ‖w‖ (R + 1) with h | h
    · rwa [hone w h, hone' w h, sub_self, abs_zero]
    obtain ⟨s, t, rfl⟩ :=
      exists_cylinderPoint (norm_pos_iff.1 ((by linarith : (0 : ℝ) < R + 1).trans h))
    rcases le_or_gt s (T + d - ℓ) with hs | hs
    · rwa [hfar.eq_one_of_le s t hs, hfar'.eq_one_of_le s t hs, sub_self, abs_zero]
    have hw : R ≤ ‖phase (-s) (-t)‖ := (lt_add_one R).le.trans h.le
    rw [heq _ hw]
    refine (hlip _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (hnear _ hw) hL).trans ?_
    rw [norm_cylinderPoint, div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc, mul_assoc (L * C'),
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hL (le_max_right _ _))
    nlinarith [Real.pi_pos]
  · obtain ⟨hi, hsrc, hre⟩ := hend T t (by linarith)
    refine ⟨hi, ?_⟩
    set z := v.endPoint p 1 (Real.exp (-(2 * Real.pi) * T), t)
    have hpc := P.point_coord z hi
    have hbig : R + 1 < ‖P.coord z‖ := by
      by_contra h
      have := hm (P.coord z) (not_lt.1 h) (hpc.symm ▸ hsrc)
      rw [hpc, hre] at this
      linarith
    obtain ⟨s, t', hst⟩ :=
      exists_cylinderPoint (norm_pos_iff.1 ((by linarith : (0 : ℝ) < R + 1).trans hbig))
    have h := abs_le.1 (hnear' (P.coord z) ((lt_add_one R).le.trans hbig.le))
    rw [hpc, hre, ← hst, hlog] at h
    exact ⟨s, t', hst, by linarith, by linarith⟩

end FarFloer.Taubes.HyperboloidPlane

end
