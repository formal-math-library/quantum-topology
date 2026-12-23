/-
The Gauss integral plus the twist of a frame does not change along a family of knots.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Jacobi.Invariance.Derivative
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Knot.RingKnot.Twist
import Canon.Lemmas.Knot.StandardCurves

/-!
# The Gauss integral and the twist

Along a family of knots with a nowhere tangent field the Gauss integral changes by minus twice the
area swept by the unit tangent and the twist by twice this area, so their sum is constant.

## Main results

* `Knot.gaussSelfLinking_add_frameTwist_congr`
* `Knot.frameTwist_unknotCurve_turns`: the twist of `m` turns around the round circle is `m`.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set MeasureTheory

noncomputable section

namespace Knot

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The rate of the twist is a multiple of the area swept by the unit tangent. -/
private theorem inner_unitTangent_cross (Γ : Jacobi.Invariance.CurveFamily) (u θ : ℝ) :
    ⟪unitTangent (Γ.curve u) θ, cross (deriv (unitTangent (Γ.curve u)) θ)
        (deriv (fun v => unitTangent (Γ.curve v) θ) u)⟫_ℝ =
      4 * Real.pi * Jacobi.Invariance.tangentForm Γ u θ := by
  set g : ℝ × ℝ → E3 := fun p => fderiv ℝ (fun q : ℝ × ℝ => Γ.curve q.1 q.2) p (0, 1) with hg
  have hgc : ContDiff ℝ ∞ g :=
    (Γ.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hge : ∀ v s, deriv (Γ.curve v) s = g (v, s) := fun v s => by
    refine HasDerivAt.deriv ?_
    exact (Γ.smooth.differentiable (by simp) (v, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s v).prodMk (hasDerivAt_id s))
  have key : ∀ {f : ℝ → E3} {x : ℝ}, DifferentiableAt ℝ f x → f x ≠ 0 →
      ∃ r : ℝ, deriv (fun y => ‖f y‖⁻¹ • f y) x = r • f x + ‖f x‖⁻¹ • deriv f x := by
    intro f x hf hx
    have hr : DifferentiableAt ℝ (fun y => ‖f y‖⁻¹) x :=
      (hf.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
    exact ⟨_, (hr.hasDerivAt.smul hf.hasDerivAt).deriv.trans (add_comm _ _)⟩
  have hs : DifferentiableAt ℝ (deriv (Γ.curve u)) θ := by
    rw [show deriv (Γ.curve u) = fun s => g (u, s) from funext (hge u)]
    exact ((hgc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) θ
  have hu : DifferentiableAt ℝ (fun v => deriv (Γ.curve v) θ) u := by
    simp only [hge]
    exact ((hgc.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) u
  obtain ⟨r, hr⟩ := key hs (Γ.immersion u θ)
  obtain ⟨r', hr'⟩ := key hu (Γ.immersion u θ)
  have e1 : deriv (unitTangent (Γ.curve u)) θ = _ := hr
  have e2 : deriv (fun v => unitTangent (Γ.curve v) θ) u = _ := hr'
  rw [e1, e2, Jacobi.Invariance.tangentForm, Jacobi.Diagram.solidAngleForm_det, unitTangent]
  have hn := norm_ne_zero_iff.2 (Γ.immersion u θ)
  simp [inner_eq_three, cross]
  field_simp
  ring

/-- **The Gauss integral plus the twist of a frame is constant along a family.** -/
theorem gaussSelfLinking_add_frameTwist_congr {C E : ℝ → ℝ → E3}
    (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2) (hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2)
    (hCp : ∀ u, Function.Periodic (C u) (2 * Real.pi))
    (hEp : ∀ u, Function.Periodic (E u) (2 * Real.pi)) (hC0 : ∀ u s, deriv (C u) s ≠ 0)
    (hCinj : ∀ u s t, C u s = C u t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hE0 : ∀ u s, normalPart (deriv (C u) s) (E u s) ≠ 0)
    {K₀ K₁ : Link 𝓘(ℝ, E3) E3 1} (h₀ : K₀ 0 = C 0) (h₁ : K₁ 0 = C 1) :
    Jacobi.gaussSelfLinking K₀ + frameTwist (C 0) (E 0) =
      Jacobi.gaussSelfLinking K₁ + frameTwist (C 1) (E 1) := by
  set Γ : Jacobi.Invariance.CurveFamily := ⟨C, hC, hCp, hC0, hCinj⟩ with hΓ
  have hd : ∀ u, HasDerivAt (fun u => Jacobi.Diagram.singleChord.knotConfigurationIntegral (C u) +
      frameTwist (C u) (E u)) 0 u := by
    intro u
    have h := (Jacobi.Invariance.hasDerivAt_singleChord (Γ := Γ) (u₀ := u)).add
      (hasDerivAt_frameTwist hC hE hCp hEp hC0 hE0 u)
    refine h.congr_deriv ?_
    have hπ := Real.pi_pos
    rw [intervalIntegral.integral_congr (g := fun θ => 4 * Real.pi *
        Jacobi.Invariance.tangentForm Γ u θ) fun θ _ => inner_unitTangent_cross Γ u θ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) 0 1
  unfold Jacobi.gaussSelfLinking
  rw [h₀, h₁]
  exact hconst

/-- The chord has no weight on the round circle, which lies in a plane. -/
theorem gaussSelfLinking_eq_zero_of_unknotCurve {K : Link 𝓘(ℝ, E3) E3 1}
    (hK : K 0 = unknotCurve) : Jacobi.gaussSelfLinking K = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun c => ?_)
  simp only [hK, Pi.zero_apply]
  have hT : Jacobi.Diagram.singleChord.edgeTails = {Sum.inr 0} := by
    unfold Jacobi.Diagram.singleChord; decide
  have hu : (Finset.univ : Finset (Equiv.Perm (Jacobi.HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (Jacobi.HalfEdge (Fin 0) (Fin 2))) ≠
      Equiv.swap (Sum.inr 0) (Sum.inr 1) := by decide
  rw [Jacobi.Diagram.knotConfigurationDensity, Jacobi.Diagram.directionFormValue, hT, hu,
    Finset.sum_pair hne]
  simp [Jacobi.Diagram.singleChord, Jacobi.Diagram.knotPosition,
    Jacobi.Diagram.knotCoordinateVector, Jacobi.Diagram.vertexOf,
    Jacobi.Diagram.solidAngleForm_det, (hasDerivAt_unknotCurve _).deriv, unknotCurve]

/-- The twist of the frame that makes `m` turns around the round circle is `m`. -/
theorem frameTwist_unknotCurve_turns (m : ℤ) {e : ℝ → E3}
    (he : ∀ s, e s = !₂[Real.cos (m * s) * Real.cos s, Real.cos (m * s) * Real.sin s,
      -Real.sin (m * s)]) : frameTwist unknotCurve e = m := by
  have hT : ∀ s, deriv unknotCurve s = !₂[-Real.sin s, Real.cos s, 0] := fun s =>
    (hasDerivAt_unknotCurve s).deriv
  have hn1 : ∀ s, ‖(!₂[-Real.sin s, Real.cos s, 0] : E3)‖ = 1 := fun s => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hn2 : ∀ s, ‖e s‖ = 1 := fun s => by
    rw [he]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    linear_combination (Real.cos (m * s) ^ 2) * Real.sin_sq_add_cos_sq s +
      Real.sin_sq_add_cos_sq (m * s)
  have hν : unitNormalField unknotCurve e = e := funext fun s => by
    rw [unitNormalField, hT, normalPart_of_inner_eq_zero (v := e s), hn2, inv_one, one_smul]
    rw [he]
    simp [inner_eq_three]
    ring
  have hde : ∀ s, HasDerivAt e
      (!₂[-(m * Real.sin (m * s)) * Real.cos s - Real.cos (m * s) * Real.sin s,
        -(m * Real.sin (m * s)) * Real.sin s + Real.cos (m * s) * Real.cos s,
        -(m * Real.cos (m * s))] : E3) s := by
    intro s
    have hc : HasDerivAt (fun r : ℝ => Real.cos (m * r)) (-(m * Real.sin (m * s))) s :=
      ((Real.hasDerivAt_cos (m * s)).comp s ((hasDerivAt_id s).const_mul (m : ℝ))).congr_deriv
        (by ring)
    have hs : HasDerivAt (fun r : ℝ => Real.sin (m * r)) (m * Real.cos (m * s)) s :=
      ((Real.hasDerivAt_sin (m * s)).comp s ((hasDerivAt_id s).const_mul (m : ℝ))).congr_deriv
        (by ring)
    have hP : ∀ i : Fin 3, HasDerivAt
        (fun r => WithLp.ofLp (!₂[Real.cos (m * r) * Real.cos r, Real.cos (m * r) * Real.sin r,
          -Real.sin (m * r)] : E3) i)
        (WithLp.ofLp (!₂[-(m * Real.sin (m * s)) * Real.cos s - Real.cos (m * s) * Real.sin s,
          -(m * Real.sin (m * s)) * Real.sin s + Real.cos (m * s) * Real.cos s,
          -(m * Real.cos (m * s))] : E3) i) s := by
      intro i
      fin_cases i
      · simp
        exact (hc.mul (Real.hasDerivAt_cos s)).congr_deriv (by ring)
      · simp
        exact (hc.mul (Real.hasDerivAt_sin s)).congr_deriv (by ring)
      · simp
        exact hs.neg
    rw [funext he]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s (hasDerivAt_pi.2 hP)
  have hrate : ∀ s, turnRate (unitTangent unknotCurve) (unitNormalField unknotCurve e) s = m := by
    intro s
    rw [hν, turnRate, (hde s).deriv, unitTangent, hT, hn1, inv_one, one_smul, he]
    simp [inner_eq_three, cross]
    linear_combination (m : ℝ) * (Real.sin (m * s) ^ 2) * Real.sin_sq_add_cos_sq s +
      (m : ℝ) * (Real.cos (m * s) ^ 2) * Real.sin_sq_add_cos_sq s +
      (m : ℝ) * Real.sin_sq_add_cos_sq (m * s)
  rw [frameTwist]
  simp only [hrate, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

end Knot

end
