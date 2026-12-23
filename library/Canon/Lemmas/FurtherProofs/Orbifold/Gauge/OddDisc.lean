/-
Odd tori one of whose curves bounds a disc.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ParallelFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Connection

/-!
# Odd tori with a disc

A bundle over an orbifold is odd over a torus off the singular points.  If one of the two periods of
the torus bounds a disc there, then the bundle has no flat connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_curvature_ne_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Odd tori one of whose curves bounds a disc** off the singular points: no connection is
flat. -/
theorem QuaternionBundle.exists_curvature_ne_zero {F : QuaternionBundle T}
    {φ : ℝ × ℝ → RegularPart I X} (hφ : F.onRegular.IsOddTorus φ) {δ : ℂ → RegularPart I X}
    (hδ : Continuous δ) (hδφ : ∀ t : ℝ, δ (Circle.exp (2 * Real.pi * t)) = φ (0, t))
    {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    ∃ i j x, F.curvature A i j x ≠ 0 := by
  by_contra! h0
  have hB := hA.comp_val
  have hB0 (i j x) : F.onRegular.curvature (A ∘ RegularPart.val) i j x = 0 :=
    (curvature_comp_val hA i j x).trans (h0 i j x.val)
  have hd := hφ.contMDiff.mdifferentiable (by simp)
  -- a parallel frame along the torus
  obtain ⟨V₀, _, _, hV₀, -⟩ := hφ.exists_frame
  obtain ⟨V, hV, hV0⟩ := hV₀.exists_isFormAt_zero hB hφ.contMDiff fun z i j => hB0 i j _
  obtain ⟨p, hp, hpV⟩ := hV.exists_conj_const hV0 hd hφ.apply_add_left
  obtain ⟨r, hr, hrV⟩ := hV.exists_conj_const hV0 hd hφ.apply_add_right
  have hpr : p * r = -(r * p) := hφ.mul_eq_neg hV (p := fun _ => p) (q := fun _ => r)
    continuous_const (fun z => ⟨hp, hpV z⟩) continuous_const (fun z => ⟨hr, hrV z⟩) 0
  -- a parallel section along the disc
  obtain ⟨u, hu, hu1⟩ := InstantonKnot.MetricBundle.exists_isParallelAlong
    (F := (F.onRegular.recentre hB.1).toMetricBundle) hδ (fun z => .of_forall fun y i j =>
      ContinuousLinearMap.ext fun q => by simp [curvatureMap_recentre, hB0, Ring.lie_def]) 1
        (V (0, 0) p)
  have h1 : IsLocallyConstant fun t : ℝ =>
      (V (0, t)).symm (u (Circle.exp (2 * Real.pi * t))) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨s, hs, hus⟩ := hu (Circle.exp (2 * Real.pi * t))
    rw [hδφ] at hs
    obtain ⟨O, hsO, hO, htO⟩ := eventually_nhds_iff.1 hs
    have hc : Continuous fun t : ℝ => ((0 : ℝ), t) := by fun_prop
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1
      ((hφ.contMDiff.continuous.comp hc).continuousAt.eventually (hO.mem_nhds htO))
    have hab : t - ε / 2 ≤ t + ε / 2 := by linarith
    have h3 := symm_apply_eq_of_covForm_eq_zero hV0 hφ.contMDiff.continuous hO (f := s)
      (fun x hx => ⟨(hsO x hx).1.isDiffAt, by
        rw [← gradient_recentre hB.1]
        exact (hsO x hx).2⟩) (l := fun τ => (0, (projIcc _ _ hab τ : ℝ))) (by fun_prop)
      fun τ => h2 (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(projIcc _ _ hab τ).2.1, (projIcc _ _ hab τ).2.2])
    have h4 : ContinuousAt (fun t : ℝ => ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)) t := by
      fun_prop
    filter_upwards [h4.eventually hus, Icc_mem_nhds (by linarith : t - ε / 2 < t)
      (by linarith : t < t + ε / 2)] with t' ht' htt
    have h5 := h3 t' t
    rw [projIcc_of_mem hab htt, projIcc_of_mem hab ⟨by linarith, by linarith⟩] at h5
    rw [ht', hus.self_of_nhds, hδφ, hδφ]
    exact h5
  have h2 := h1.apply_eq_of_preconnectedSpace 1 0
  have h3 := hrV (0, 0) p
  simp only [mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero, Circle.coe_one, hu1,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_eq] at h2
  rw [Prod.mk_add_mk, zero_add, zero_add, ← h2] at h3
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have h4 := (eq_mul_inv_iff_mul_eq₀ hr0).1 ((V (0, 0)).injective h3)
  rw [hpr, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h4
  simpa [norm_smul, hp, hr] using congrArg norm h4

end FurtherProofs.Orbifold
