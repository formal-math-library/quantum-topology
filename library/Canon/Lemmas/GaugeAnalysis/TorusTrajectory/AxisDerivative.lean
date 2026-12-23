/-
The derivative of the gradient of an axis function at connections constant along the axis.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisGradient
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# The derivative of the gradient of an axis function

Where the component along the axis is a constant `s u`, `u` an imaginary unit and `s` in
`[1/16, 1/8]`, the gradient is `φ s • u`.  Its derivative in a constant direction is explicit, and
in any direction it is bounded by three times the mean of the direction along the loop, as the
holonomy moves by at most that mean and stays on the unit sphere.

## Main results

* `GaugeAnalysis.TorusTrajectory.traceField_axisHolonomy_const`: the value.
* `GaugeAnalysis.TorusTrajectory.hasDerivAt_axisHolonomy_field_const`: constant directions.
* `GaugeAnalysis.TorusTrajectory.norm_deriv_traceField_axisHolonomy_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MeasureTheory Set Filter
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

variable {A A' : Form (FlatTorus 3)}

/-- An imaginary unit squares to minus one. -/
theorem mul_self_of_unit {u : ℍ[ℝ]} (hu : u.re = 0) (h1 : ‖u‖ = 1) : u * u = -1 := by
  have hn : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    have h := Quaternion.normSq_def' u
    rw [Quaternion.normSq_eq_norm_mul_self, h1, one_mul, hu] at h
    linarith
  ext <;> simp [hu] <;> first | ring1 | linear_combination -hn

/-- The unit quaternion at the angle `s` against the imaginary unit `u`. -/
def turn (u : ℍ[ℝ]) (s : ℝ) : ℍ[ℝ] := Real.cos s • (1 : ℍ[ℝ]) - Real.sin s • u

/-- Its imaginary part. -/
theorem imPart_turn {u : ℍ[ℝ]} (hu : u.re = 0) (s : ℝ) :
    imPart (turn u s) = -(Real.sin s • u) := by
  ext <;> simp [turn, imPart, hu] <;> ring

/-- Its real part. -/
theorem re_turn {u : ℍ[ℝ]} (hu : u.re = 0) (s : ℝ) : (turn u s).re = Real.cos s := by
  simp [turn, hu]

/-- The derivative of the turn. -/
theorem hasDerivAt_turn {u : ℍ[ℝ]} (hu : u.re = 0) (h1 : ‖u‖ = 1) (c r : ℝ) :
    HasDerivAt (fun τ => turn u (c * τ)) (-(c • u) * turn u (c * r)) r := by
  have h := (((Real.hasDerivAt_cos (c * r)).comp r ((hasDerivAt_id r).const_mul c)).smul_const
    (1 : ℍ[ℝ])).sub (((Real.hasDerivAt_sin (c * r)).comp r
      ((hasDerivAt_id r).const_mul c)).smul_const u)
  refine h.congr_deriv ?_
  simp only [turn, mul_sub, mul_smul_comm, mul_one, neg_mul, smul_mul_assoc,
    mul_self_of_unit hu h1]
  module

/-- The holonomy along an axis on which the form is constant. -/
theorem axisHolonomy_const (hA : IsConnection A) (a : Fin 3) {u : ℍ[ℝ]} (hu : u.re = 0)
    (h1 : ‖u‖ = 1) (s : ℝ) (hc : ∀ y, A a y = s • u) (x : FlatTorus 3) :
    axisHolonomy A a x = turn u s := by
  have hcd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (basedLoop a x) := by
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    rw [show basedLoop a (proj z) =
      proj ∘ fun r => z + (r / (2 * Real.pi)) • EuclideanSpace.single a (1 : ℝ) from
      funext fun r => (Manifold.FlatTorus.proj_add _ _).symm]
    exact (Manifold.FlatTorus.contMDiff_proj 1).comp
      (contDiff_const.add ((contDiff_id.div_const _).smul contDiff_const)).contMDiff
  refine (holonomy_eq_of_isTransport torusModel (fun k => (hA k).1.continuous) hcd
    (u := fun r => turn u (s / (2 * Real.pi) * r)) ⟨by simp [turn], fun r _ => ?_⟩).trans ?_
  · refine ((hasDerivAt_turn hu h1 (s / (2 * Real.pi)) r).congr_deriv ?_).hasDerivWithinAt
    rw [alongCurve_basedLoop, hc, smul_smul, inv_mul_eq_div]
  · rw [div_mul_cancel₀ _ Real.two_pi_pos.ne']

/-- **The value of the field** where the form is constant along the axis. -/
theorem traceField_axisHolonomy_const (hA : IsConnection A) (a : Fin 3) {u : ℍ[ℝ]}
    (hu : u.re = 0) (h1 : ‖u‖ = 1) {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8))
    (hc : ∀ y, A a y = s • u) (x : FlatTorus 3) :
    traceField (axisHolonomy A a x) = slope s • u := by
  rw [axisHolonomy_const hA a hu h1 s hc, traceField, re_turn hu, imPart_turn hu, smul_neg,
    smul_smul, deriv_profileFun_mul_sin hs, neg_smul, neg_neg]

/-- **The derivative in a constant direction.** -/
theorem hasDerivAt_axisHolonomy_field_const (hA : IsConnection A) {B : Form (FlatTorus 3)}
    (hB : IsConnection B) (a : Fin 3) {u b : ℍ[ℝ]} (hu : u.re = 0) (h1 : ‖u‖ = 1) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (hc : ∀ y, A a y = s • u) (hb : ∀ y, B a y = b)
    (hb0 : b.re = 0) (x : FlatTorus 3) :
    HasDerivAt (fun ε : ℝ => traceField (axisHolonomy (A + ε • B) a x))
      (((3 / 16 - 6 * s - slope s / s) * ⟪u, b⟫) • u + (slope s / s) • b) 0 := by
  have hs0 : 0 < s := by linarith [hs.1]
  set n : ℝ → ℝ := fun ε => ‖s • u + ε • b‖
  have hn0 : n 0 = s := by simp [n, norm_smul, h1, abs_of_pos hs0]
  have hne : s • u + (0 : ℝ) • b ≠ 0 := fun h => hs0.ne' (by
    have := hn0; simp only [n, h, norm_zero] at this; exact this.symm)
  have hn : HasDerivAt n ⟪u, b⟫ 0 := by
    have hl : HasDerivAt (fun ε : ℝ => s • u + ε • b) b 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (s • u)).congr_deriv (one_smul _ _)
    have h := hl.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
    refine (h.congr_of_eventuallyEq (.of_forall fun ε => (Real.sqrt_sq (norm_nonneg _)).symm)
      ).congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _), show ‖s • u + (0 : ℝ) • b‖ = s from hn0, zero_smul, add_zero,
      real_inner_smul_left]
    field_simp
  have hev : (fun ε : ℝ => traceField (axisHolonomy (A + ε • B) a x)) =ᶠ[𝓝 0]
      fun ε => (slope (n ε) / n ε) • (s • u + ε • b) := by
    filter_upwards [hn.continuousAt.preimage_mem_nhds
      (show {r | deriv profileFun (Real.cos r) * Real.sin r = -slope r} ∈ 𝓝 (n 0) from by
        rw [hn0]; exact deriv_profileFun_mul_sin_eventually hs),
      hn.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 0 < n 0 by rw [hn0]; exact hs0))] with ε hε hpos
    set w := s • u + ε • b
    have hwne : ‖w‖ ≠ 0 := (ne_of_gt hpos)
    have hwre : w.re = 0 := by simp [w, hu, hb0]
    have hunit : ((n ε)⁻¹ • w).re = 0 ∧ ‖(n ε)⁻¹ • w‖ = 1 :=
      ⟨by simp [hwre], by rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hwne⟩
    rw [axisHolonomy_const (hA.add (hB.smul ε)) a hunit.1 hunit.2 (n ε) (fun y => by
        rw [smul_smul, mul_inv_cancel₀ hwne, one_smul]; simp [w, hc, hb]),
      traceField, re_turn hunit.1, imPart_turn hunit.1, smul_neg, smul_smul,
      show deriv profileFun (Real.cos (n ε)) * Real.sin (n ε) = -slope (n ε) from hε,
      neg_smul, neg_neg, smul_smul, div_eq_mul_inv]
  have hd := ((((hasDerivAt_slope (n 0)).comp 0 hn).div hn (by rw [hn0]; exact hs0.ne')).smul
    (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (s • u)))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply, hn0, id, zero_smul, add_zero, one_smul, smul_smul, Pi.div_apply]
  rw [add_comm]
  congr 2
  field_simp

/-- A based loop has a transport on the whole line, of unit quaternions. -/
theorem exists_basedTransport (hA : IsConnection A) (a : Fin 3) (x : FlatTorus 3) :
    ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ (∀ r, ‖u r‖ = 1) ∧ u (2 * Real.pi) = axisHolonomy A a x ∧
      ∀ r, HasDerivAt u (-((2 * Real.pi)⁻¹ • A a (basedLoop a x r)) * u r) r := by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
  rcases hp : axisCoord a z with ⟨τ, y⟩
  have hx : axisLoopMap a (τ, y) = proj z := by rw [← hp, axisLoopMap_axisCoord]
  set c := loopPullback torusModel (axisLoopMap a) A
  have hc := contDiff_loopPullback torusModel (contMDiff_axisLoopMap a) hA
  have hr := re_loopPullback torusModel (q := axisLoopMap a) hA
  set T : ℝ → ℍ[ℝ] := fun r => LinearTransport.transport 7 c (r, y)
  have hn : ∀ r, ‖T r‖ = 1 := fun r => LinearTransport.norm_transport 7 hc hr _
  refine ⟨fun r => T (τ + r) * star (T τ), ?_, fun r => by simp [hn], ?_, fun r => ?_⟩
  · simp [(LinearTransport.star_mul_self_of_norm_eq_one (hn τ)).2]
  · rw [← hx, axisHolonomy_axisLoopMap hA a 7]
    exact congrArg (· * star (T τ)) (LinearTransport.transport_add_period 7 hc hr y
      (fun r => loopPullback_periodic torusModel (contMDiff_axisLoopMap a)
        (fun s => periodic_axisLoopMap a y s) A r) τ)
  · have h := ((LinearTransport.hasDerivAt_transport 7 hc (τ + r) y).comp_const_add τ r).mul_const
      (star (T τ))
    refine h.congr_deriv ?_
    rw [← hx, basedLoop_eq, mul_assoc]
    simp only [loopPullback_axisLoopMap]
    rfl

/-- The derivative of the quotient of two transports. -/
theorem hasDerivAt_star_mul {u v : ℝ → ℍ[ℝ]} {a b : ℍ[ℝ]} (hb : b.re = 0) {r : ℝ}
    (hu : HasDerivAt u (-a * u r) r) (hv : HasDerivAt v (-b * v r) r) :
    HasDerivAt (fun s => star (v s) * u s) (star (v r) * (b - a) * u r) r := by
  set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    ({ toFun := star, map_add' := star_add, map_smul' := fun c q => by simp } :
      ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) with hS
  have h1 : HasDerivAt (fun s => star (v s)) (star (-b * v r)) r :=
    (S.hasFDerivAt.comp_hasDerivAt r hv : _)
  refine (h1.mul hu).congr_deriv ?_
  rw [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 hb]
  noncomm_ring

/-- **Two holonomies differ by at most the mean distance along the loop.** -/
theorem norm_axisHolonomy_sub_le (hA : IsConnection A) (hA' : IsConnection A') (a : Fin 3)
    (x : FlatTorus 3) :
    ‖axisHolonomy A a x - axisHolonomy A' a x‖ ≤
      ∫ t in (0 : ℝ)..1, ‖A a (x + proj (t • EuclideanSpace.single a (1 : ℝ))) -
        A' a (x + proj (t • EuclideanSpace.single a (1 : ℝ)))‖ := by
  obtain ⟨u, hu0, hun, huU, hud⟩ := exists_basedTransport hA a x
  obtain ⟨v, hv0, hvn, hvU, hvd⟩ := exists_basedTransport hA' a x
  set f' : ℝ → ℍ[ℝ] := fun r => star (v r) *
    ((2 * Real.pi)⁻¹ • (A' a (basedLoop a x r) - A a (basedLoop a x r))) * u r with hf'
  have hd : ∀ r, HasDerivAt (fun r => star (v r) * u r) (f' r) r := fun r => by
    refine (hasDerivAt_star_mul (by simp [(hA' a).2]) (hud r) (hvd r)).congr_deriv ?_
    simp only [f', smul_sub]
  have hu : Continuous u := continuous_iff_continuousAt.2 fun r => (hud r).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.2 fun r => (hvd r).continuousAt
  have hloop : Continuous (basedLoop a x) :=
    continuous_const.add (Manifold.FlatTorus.continuous_proj.comp (by fun_prop))
  have hA'c : Continuous fun r => A' a (basedLoop a x r) := (hA' a).1.continuous.comp hloop
  have hAc : Continuous fun r => A a (basedLoop a x r) := (hA a).1.continuous.comp hloop
  have hfc : Continuous f' :=
    ((LinearTransport.contDiff_quaternion_star.continuous.comp hv).mul
      ((continuous_const (y := (2 * Real.pi)⁻¹)).smul (hA'c.sub hAc))).mul hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hfc.intervalIntegrable 0 (2 * Real.pi))
  have h0 : star (v 0) * u 0 = 1 := by simp [hu0, hv0]
  have hdist : ‖axisHolonomy A a x - axisHolonomy A' a x‖ =
      ‖star (v (2 * Real.pi)) * u (2 * Real.pi) - star (v 0) * u 0‖ := by
    rw [h0, ← (LinearTransport.star_mul_self_of_norm_eq_one (hvn (2 * Real.pi))).1, ← mul_sub,
      norm_mul, norm_star, hvn, one_mul, huU, hvU]
  rw [hdist, ← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
  have e : ∀ r, ‖f' r‖ = (2 * Real.pi)⁻¹ *
      ‖A a (basedLoop a x r) - A' a (basedLoop a x r)‖ := fun r => by
    simp only [f', norm_mul, norm_star, hvn, hun, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 Real.two_pi_pos), one_mul, mul_one, norm_sub_rev (A' a _)]
  simp only [e, intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_div
    (fun t => ‖A a (x + proj (t • EuclideanSpace.single a (1 : ℝ))) -
      A' a (x + proj (t • EuclideanSpace.single a (1 : ℝ)))‖)
    Real.two_pi_pos.ne' (a := 0) (b := 2 * Real.pi)
  rw [zero_div, div_self Real.two_pi_pos.ne', smul_eq_mul] at h
  simp only [basedLoop]
  rw [h, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- The holonomy moves differentiably along a line of connections. -/
theorem differentiableAt_axisHolonomy_line (hA : IsConnection A) {b : Form (FlatTorus 3)}
    (hb : IsConnection b) (a : Fin 3) (x : FlatTorus 3) :
    DifferentiableAt ℝ (fun s : ℝ => axisHolonomy (A + s • b) a x) 0 := by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
  set p := axisCoord a z
  have hq := contMDiff_axisLoopMap a
  have hF : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ fun s : ℝ =>
      LinearTransport.fromBase 7 (loopPullback torusModel (axisLoopMap a) (A + s • b)) t :=
    fun t => by
    have h := (contDiff_fromBase_family torusModel hq 7 (n := 1) hA (b := fun _ => b)
      fun _ => hb).comp (f := fun s : ℝ => ((fun _ => s : Fin 1 → ℝ), t))
      ((contDiff_pi.2 fun _ => contDiff_id).prodMk contDiff_const)
    simpa [Function.comp_def] using h
  have hT : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ fun s : ℝ =>
      LinearTransport.transport 7 (loopPullback torusModel (axisLoopMap a) (A + s • b)) t :=
    fun t => (hF t).mul (LinearTransport.contDiff_quaternion_star.comp (hF (0, t.2)))
  have heq : (fun s : ℝ => axisHolonomy (A + s • b) a (proj z)) = fun s =>
      LinearTransport.transport 7 (loopPullback torusModel (axisLoopMap a) (A + s • b)) p *
        LinearTransport.transport 7 (loopPullback torusModel (axisLoopMap a) (A + s • b))
          (2 * Real.pi, p.2) *
        star (LinearTransport.transport 7 (loopPullback torusModel (axisLoopMap a) (A + s • b))
          p) := funext fun s => by
    rw [← axisHolonomy_axisLoopMap (hA.add (hb.smul s)) a 7, axisLoopMap_axisCoord]
  rw [heq]
  exact (((hT p).mul (hT _)).mul (LinearTransport.contDiff_quaternion_star.comp (hT p))
    ).differentiable (by simp) 0

/-- **The bound on the derivative.** -/
theorem norm_deriv_traceField_axisHolonomy_le (hA : IsConnection A) {b : Form (FlatTorus 3)}
    (hb : IsConnection b) (a : Fin 3) {u : ℍ[ℝ]} (hu : u.re = 0) (h1 : ‖u‖ = 1) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (hc : ∀ y, A a y = s • u) (x : FlatTorus 3) :
    ‖deriv (fun ε : ℝ => traceField (axisHolonomy (A + ε • b) a x)) 0‖ ≤
      3 * ∫ t in (0 : ℝ)..1, ‖b a (x + proj (t • EuclideanSpace.single a (1 : ℝ)))‖ := by
  set U : ℝ → ℍ[ℝ] := fun ε => axisHolonomy (A + ε • b) a x with hU
  set I := ∫ t in (0 : ℝ)..1, ‖b a (x + proj (t • EuclideanSpace.single a (1 : ℝ)))‖
  obtain ⟨X, hX⟩ : ∃ X, HasDerivAt U X 0 :=
    ⟨_, (differentiableAt_axisHolonomy_line hA hb a x).hasDerivAt⟩
  have hU0 : U 0 = turn u s := by simp [U, axisHolonomy_const hA a hu h1 s hc]
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _
  have hXI : ‖X‖ ≤ I := hX.le_of_lip' hI (.of_forall fun ε => by
    refine (norm_axisHolonomy_sub_le (hA.add (hb.smul ε)) (hA.add (hb.smul 0)) a x).trans_eq ?_
    simp [norm_smul, I, mul_comm])
  have hnorm : ∀ ε, ‖U ε‖ = 1 := fun ε => by
    obtain ⟨w, -, hw, hwU, -⟩ := exists_basedTransport (hA.add (hb.smul ε)) a x
    show ‖axisHolonomy (A + ε • b) a x‖ = 1
    rw [← hwU]; exact hw _
  have htan : ⟪turn u s, X⟫ = 0 := by
    have h2 := hX.norm_sq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun ε => by simp [hnorm]))
    rw [hU0] at h2
    linarith
  set L := reMap
  have hV : HasDerivAt (fun ε => traceField (U ε))
      (deriv profileFun (U 0).re • imPart X +
        (deriv (deriv profileFun) (U 0).re * X.re) • imPart (U 0)) 0 := by
    have hd : Differentiable ℝ (deriv profileFun) :=
      (contDiff_infty_iff_deriv.1 contDiff_profileFun).2.differentiable (by simp)
    have hre : HasDerivAt (fun ε => (U ε).re) X.re 0 := by
      simpa only [Function.comp_def, reMap_apply] using reMap.hasFDerivAt.comp_hasDerivAt 0 hX
    have him : HasDerivAt (fun ε => imPart (U ε)) (imPart X) 0 := by
      set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
        ({ toFun := star, map_add' := star_add, map_smul' := fun c q => by simp } :
          ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) with hS
      exact ((hX.sub (S.hasFDerivAt.comp_hasDerivAt 0 hX)).const_smul (1 / 2 : ℝ) : _)
    exact ((hd (U 0).re).hasDerivAt.comp 0 hre).smul him
  show ‖deriv (fun ε => traceField (U ε)) 0‖ ≤ 3 * I
  rw [hV.deriv, hU0, re_turn hu, imPart_turn hu]
  obtain ⟨hb1, hb2⟩ := abs_deriv_profileFun_le hs
  have hπ := Real.pi_gt_three
  have hsin : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2])
  have hsplit : ‖imPart X‖ ^ 2 + X.re ^ 2 = ‖X‖ ^ 2 := by
    simp only [sq, ← real_inner_self_eq_norm_mul_norm, Quaternion.inner_def, imPart]
    simp
    ring
  have hre2 : |X.re| ≤ Real.sin s * ‖X‖ := by
    have h4 : ⟪turn u s, X⟫ = Real.cos s * X.re - Real.sin s * ⟪u, X⟫ := by
      simp [turn, inner_sub_left, real_inner_smul_left, Quaternion.inner_def]
    have h5 : ⟪u, X⟫ = ⟪u, imPart X⟫ := by
      rw [real_inner_comm _ u, real_inner_comm _ u, inner_imPart hu]
    have h6 : |⟪u, imPart X⟫| ≤ ‖imPart X‖ := by
      simpa [h1] using abs_real_inner_le_norm u (imPart X)
    have h7 := Real.sin_sq_add_cos_sq s
    rw [← abs_of_nonneg (mul_nonneg hsin (norm_nonneg X)), ← sq_le_sq]
    have h8 : ⟪u, imPart X⟫ ^ 2 ≤ ‖imPart X‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h6 2
    have h9 : Real.cos s * X.re = Real.sin s * ⟪u, imPart X⟫ := by
      rw [← h5]; linarith
    have h10 : (Real.cos s * X.re) ^ 2 ≤ Real.sin s ^ 2 * (‖X‖ ^ 2 - X.re ^ 2) := by
      rw [h9, mul_pow]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith [h10]
  have himle : ‖imPart X‖ ≤ ‖X‖ :=
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
      (by nlinarith [sq_nonneg X.re])
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, norm_smul, h1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hsin]
  have e1 : |deriv profileFun (Real.cos s)| * ‖imPart X‖ ≤ ‖X‖ :=
    (mul_le_mul hb1 himle (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e2 : |deriv (deriv profileFun) (Real.cos s)| * |X.re| * Real.sin s ≤ 2 * ‖X‖ :=
    calc |deriv (deriv profileFun) (Real.cos s)| * |X.re| * Real.sin s
        ≤ |deriv (deriv profileFun) (Real.cos s)| * (Real.sin s * ‖X‖) * Real.sin s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre2 (abs_nonneg _)) hsin
      _ = (|deriv (deriv profileFun) (Real.cos s)| * Real.sin s ^ 2) * ‖X‖ := by ring
      _ ≤ 2 * ‖X‖ := mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)
  linarith

end GaugeAnalysis.TorusTrajectory

end
