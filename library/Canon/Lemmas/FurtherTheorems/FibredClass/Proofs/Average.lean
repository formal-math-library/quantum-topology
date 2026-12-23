/-
Classes that grow along the orbits of a field after a fixed time.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Exact
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PositiveField
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow
import Canon.Lemmas.Topology.MappingTorus.Bundle

/-!
# Averaging closed forms along a flow

A closed form whose integrals over all orbit pieces of one length are positive differs by the
differential of a function from a form that is positive on the field: the mean of the form over
these pieces.

## Main results

* `FurtherTheorems.FibredClass.contMDiff_integral`: parametric integrals on manifolds with boundary.
* `FurtherTheorems.FibredClass.isPositiveAlong_of_integral_pos`: the averaging.
-/

open Set Filter Topology Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.FibredClass

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The integral over the interval `[0, 1]` of a smooth family of functions on a manifold with
boundary is smooth. -/
theorem contMDiff_integral {F : ℝ × M → ℝ} (hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ F) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => ∫ t in (0 : ℝ)..1, F (t, x) := fun x₀ => by
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x₀)
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ).prod I) ∞
      (fun y : E × ℝ => (y.2, (extChartAt I x₀).symm y.1))
      ((range I ∩ Metric.ball (extChartAt I x₀ x₀) r) ×ˢ Icc (0 : ℝ) 1) :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
      contDiff_fst.contMDiff.contMDiffOn fun y hy => hrt ⟨hy.1.2, hy.1.1⟩)
  have h2 := ConvexPrimitive.contDiffOn_parametric_integral
    (I.convex_range.inter (convex_ball _ r)) (I.uniqueDiffOn.inter Metric.isOpen_ball)
    (contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn h1))
  exact (h2 _ ⟨mem_range_self _, Metric.mem_ball_self hr⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)))

end Integral

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {η : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {v : RealFirstCohomology N x₀} {X : (x : N) → TangentSpace (𝓡∂ 3) x}

/-- The differential of a smooth function represents the trivial class. -/
theorem exists_represents_zero {h : N → ℝ} (hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ h) :
    ∃ θ, Represents θ (0 : RealFirstCohomology N x₀) ∧ ∀ x u, θ x ![u] = mvfderiv (𝓡∂ 3) h x u := by
  have hθ := fun x =>
    Manifold.extDeriv_constOfIsEmpty_apply h x ((hh x).mdifferentiableAt (by simp))
  exact ⟨_, ⟨(isClosed_of_eq_mvfderiv hh hθ).1, (isClosed_of_eq_mvfderiv hh hθ).2,
    fun c γ hc hγ => integral_speed_eq_zero hh hθ hc hγ⟩, hθ⟩

/-- The value of a closed form on a smooth field is smooth. -/
theorem Represents.contMDiff_apply (h : Represents η v)
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N))) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ fun x => η x ![X x] := fun x => by
  obtain ⟨f, hf⟩ := exists_isLocalPrimitive h.1 h.2.1 x
  exact (Manifold.contMDiffAt_mfderiv_apply hf.self_of_nhds.1 (hX x)).congr_of_eventuallyEq
    (hf.mono fun y hy => (hy.2 (X y)).symm)

/-- The mean of a continuous function over the interval `[0, T]` is its value at zero changed by the
derivative of a weighted integral. -/
theorem hasDerivAt_weighted_integral {G : ℝ → ℝ} (hG : Continuous G) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, T * (1 - t) * G (t * T + s))
      ((∫ t in (0 : ℝ)..T, G t) / T - G 0) 0 := by
  set P : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, G t with hP
  have hPd : ∀ u, HasDerivAt P (G u) u := fun u => intervalIntegral.integral_hasDerivAt_right
    (hG.intervalIntegrable _ _) hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun u => (hPd u).continuousAt
  set Q : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, P t with hQ
  have hQd : ∀ u, HasDerivAt Q (P u) u := fun u => intervalIntegral.integral_hasDerivAt_right
    (hPc.intervalIntegrable _ _) hPc.stronglyMeasurable.stronglyMeasurableAtFilter hPc.continuousAt
  have key : ∀ s, ∫ t in (0 : ℝ)..1, T * (1 - t) * G (t * T + s) =
      (Q (T + s) - Q s) / T - P s := fun s => by
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * T + s) T t := fun t => by
      simpa using ((hasDerivAt_id t).mul_const T).add_const s
    have hd : ∀ t : ℝ, HasDerivAt (fun t => (1 - t) * P (t * T + s) + Q (t * T + s) / T)
        (T * (1 - t) * G (t * T + s)) t := fun t => by
      have h1 := ((hasDerivAt_id t).const_sub 1).mul ((hPd _).comp t (hl t))
      have h2 := ((hQd _).comp t (hl t)).div_const T
      refine (h1.add h2).congr_deriv ?_
      simp only [Function.comp_apply, id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [one_mul, zero_mul, zero_add, sub_self, sub_zero]
    ring
  have h1 : HasDerivAt (fun s => (Q (T + s) - Q s) / T - P s)
      ((P (T + 0) - P 0) / T - G 0) 0 :=
    ((((hQd (T + 0)).comp_const_add T 0).sub (hQd 0)).div_const T).sub (hPd 0)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall key)).congr_deriv ?_
  simp [hP]

/-- **Averaging.**  A class is positive along a field tangent to the boundary when one of its closed
forms has positive integrals over all orbit pieces of one length. -/
theorem isPositiveAlong_of_integral_pos [T2Space N] [CompactSpace N]
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0)
    (hη : Represents η v) {T : ℝ} (hT : 0 < T) (hpos : ∀ γ : ℝ → N, IsMIntegralCurve γ X →
      0 < ∫ t in (0 : ℝ)..T, η (γ t) ![X (γ t)]) : IsPositiveAlong X v := by
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘadd⟩ := exists_contMDiff_flow_of_tangent hX htan
  have hg := hη.contMDiff_apply hX
  set g : N → ℝ := fun x => η x ![X x]
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) 𝓘(ℝ) ∞
      fun p : ℝ × N => T * (1 - p.1) * g (Θ (p.1 * T) p.2) := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) 𝓘(ℝ) ∞ fun p : ℝ × N => T * (1 - p.1) :=
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) 𝓘(ℝ) ∞ fun p : ℝ × N => p.1 * T :=
      (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
    exact h1.mul (hg.comp (hΘ.comp (h2.prodMk contMDiff_snd)))
  obtain ⟨h, hh, hhx⟩ : ∃ h : N → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ h ∧
      ∀ x, h x = ∫ t in (0 : ℝ)..1, T * (1 - t) * g (Θ (t * T) x) :=
    ⟨_, contMDiff_integral hF, fun _ => rfl⟩
  obtain ⟨θ, hθ, hθv⟩ := exists_represents_zero (x₀ := x₀) hh
  refine ⟨η + θ, add_zero v ▸ hη.add hθ, fun x => ?_⟩
  have hG : Continuous fun t => g (Θ t x) := hg.continuous.comp (hΘi x).continuous
  have h1 : HasDerivAt (h ∘ fun t => Θ t x) ((∫ t in (0 : ℝ)..T, g (Θ t x)) / T - g x) 0 := by
    have h1 := hasDerivAt_weighted_integral hG hT
    rw [hΘ0] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, hhx, hΘadd]
  have h2 : HasFDerivAt (h ∘ fun t => Θ t x) (show ℝ →L[ℝ] ℝ from (mfderiv (𝓡∂ 3) 𝓘(ℝ) h
      (Θ 0 x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Θ 0 x)))) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1
      (((hh (Θ 0 x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (hΘi x 0))
  have h3 : (mfderiv (𝓡∂ 3) 𝓘(ℝ) h (Θ 0 x)) (X (Θ 0 x)) =
      (∫ t in (0 : ℝ)..T, g (Θ t x)) / T - g x := by
    refine Eq.trans ?_ (h2.hasDerivAt.unique h1)
    exact congrArg _ (one_smul ℝ (X (Θ 0 x))).symm
  rw [hΘ0] at h3
  have h4 : (η + θ) x ![X x] = g x + ((∫ t in (0 : ℝ)..T, g (Θ t x)) / T - g x) :=
    congrArg (g x + ·) ((hθv x (X x)).trans h3)
  rw [h4, add_sub_cancel]
  exact div_pos (hpos _ (hΘi x)) hT

/-- Along an orbit the integral of the angular form of a map to the circle is the change of the
angle. -/
theorem integral_angularForm_eq {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {γ : ℝ → N}
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (hγ : IsMIntegralCurve γ X) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθg : ∀ t, Circle.exp (2 * π * θ t) = g (γ t)) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Manifold.angularForm (𝓡∂ 3) (fun y => (g y : ℂ)) (γ t) ![X (γ t)] =
      θ T - θ 0 := by
  have hgi := Checks.FibredForm.isIntegral_angularForm hg
  have hp : ∀ x, ∃ f, Checks.FibredForm.IsPrimitiveAt (𝓡∂ 3)
      (Manifold.angularForm (𝓡∂ 3) fun y => (g y : ℂ)) f x := fun x => (hgi x).imp fun f hf => hf.1
  have hγs : ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ γ := Manifold.contMDiff_of_isMIntegralCurve hγ hX
  have hspeed : ∀ t, Checks.FibredForm.speed (𝓡∂ 3) (Manifold.angularForm (𝓡∂ 3) fun y => (g y : ℂ))
      γ t = Manifold.angularForm (𝓡∂ 3) (fun y => (g y : ℂ)) (γ t) ![X (γ t)] := fun t =>
    congrArg (fun u => Manifold.angularForm (𝓡∂ 3) (fun y => (g y : ℂ)) (γ t) ![u])
      ((congrArg (fun L => L (1 : ℝ)) (hγ t).mfderiv).trans (one_smul ℝ (X (γ t))))
  have hc := Checks.FibredForm.continuous_speed hp hγs
  choose k hk using fun t => MappingTorusB.exp_two_pi_mul_eq_iff.1 <|
    (hθg t).trans ((hgi.apply_eq hγs t).trans (by rw [← hθg 0, ← Circle.exp_add, ← mul_add]))
  have hk' : (fun t => (k t : ℝ)) = fun t => (θ 0 + ∫ u in (0 : ℝ)..t, Checks.FibredForm.speed
      (𝓡∂ 3) (Manifold.angularForm (𝓡∂ 3) fun y => (g y : ℂ)) γ u) - θ t :=
    funext fun t => by rw [hk t, add_sub_cancel_left]
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 <|
    (show Continuous fun t => (k t : ℝ) from hk' ▸ (continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0)).sub hθ)
  have h0 := hk 0
  have hT := hk T
  rw [PreconnectedSpace.constant inferInstance hkc (x := T) (y := 0)] at hT
  simp only [intervalIntegral.integral_same] at h0
  rw [← intervalIntegral.integral_congr fun t _ => hspeed t]
  linarith

end FurtherTheorems.FibredClass
