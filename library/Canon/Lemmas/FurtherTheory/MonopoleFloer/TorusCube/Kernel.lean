/-
The linearised flow along paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Hessian
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Trajectories

/-!
# Decaying solutions of the linearised flow

Along a trajectory the decaying solutions of the linearised flow are constant in space, too.

## Main definitions

* `TorusCube.IsCubeVariation`: the linearised flow on variations that are constant in space.
* `TorusCube.HasOrbitEnd`: their limits are tangent to the gauge orbits.

## Main results

* `TorusCube.exists_isCubeVariation`, `TorusCube.IsCubeVariation.isDecaying`: the decaying
  solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The variation with the constant one-form `x`, the radial part `ρ` and the constant spinor
`n`. -/
def cubeTangent (x : Fin 3 → ℝ) (ρ : ℝ) (n : ℍ[ℝ]) : Tangent (FlatTorus 3) :=
  (fun _ => x, ρ, fun _ => n)

/-- The linearised flow on variations that are constant in space. -/
structure IsCubeVariation (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ) (r : ℝ → ℝ) (p : ℝ → ℍ[ℝ])
    (x : ℝ → Fin 3 → ℝ) (ρ : ℝ → ℝ) (n : ℝ → ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ n
  inner_eq_zero (t : ℝ) : ⟪p t, n t⟫ = 0
  hasDerivAt_form (t : ℝ) (k : Fin 3) : HasDerivAt (fun t => x t k) (-(4 * m t k * x t k)) t
  hasDerivAt_radius (t : ℝ) : HasDerivAt ρ (-((⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β) * ρ t +
    (2 * ⟪n t, unitI * p t * unitI⟫ + ν ⬝ᵥ x t) * r t)) t
  hasDerivAt_spinor (t : ℝ) : HasDerivAt n (-(unitI * n t * unitI -
    ⟪p t, unitI * p t * unitI⟫ • n t - (2 * ⟪n t, unitI * p t * unitI⟫) • p t)) t

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {r : ℝ → ℝ} {p : ℝ → ℍ[ℝ]}

/-- Conjugation by `i` is symmetric. -/
theorem inner_unitI_mul_mul (x y : ℍ[ℝ]) : ⟪x, unitI * y * unitI⟫ = ⟪unitI * x * unitI, y⟫ := by
  rw [inner_mul_unitI, unitI, inner_imQ_mul, neg_neg, mul_assoc]

/-- The derivative of the rate at a constant spinor. -/
theorem turnedRateDeriv_const (q : ℍ[ℝ]) {η : FlatTorus 3 → ℍ[ℝ]}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    turnedRateDeriv (fun _ => q) η = 2 * ⟪∫ y, η y ∂haar 3, unitI * q * unitI⟫ := by
  have i1 := integrable_of_continuous_torus hη.continuous
  have i2 := integrable_of_continuous_torus (contMDiff_turnedDirac hη).continuous
  have hc := hη.continuous
  have hd := (contMDiff_turnedDirac hη).continuous
  have i3 : Integrable (fun y => ⟪η y, unitI * q * unitI⟫) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  have i4 : Integrable (fun y => ⟪q, turnedDirac η y⟫) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  rw [turnedRateDeriv, turnedDirac_const, integral_add i3 i4, integral_inner i2,
    integral_turnedDirac hη, inner_unitI_mul_mul, two_mul]
  refine congrArg₂ (· + ·) ?_ (real_inner_comm _ _)
  simp only [real_inner_comm (unitI * q * unitI)]
  exact integral_inner i1 _

/-- **The linearised flow** along a path of constant data. -/
theorem linearisedFlow_cube (h : IsCubePath ν β m r p) {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsTangentAlong (torusFrame (d := 3)) (fun t => cubePoint (m t) (r t) (p t)) w) (t : ℝ) :
    linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => cubePoint (m t) (r t) (p t)) w t =
      (fun y => deriv (fun s => (w s).1 y) t + formDriftDeriv (fun _ => m t) (w t).1 y,
        deriv (fun s => (w s).2.1) t + ((⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β) * (w t).2.1 +
          (2 * ⟪∫ y, (w t).2.2 y ∂haar 3, unitI * p t * unitI⟫ +
            ν ⬝ᵥ (∫ y, (w t).1 y ∂haar 3)) * r t),
        fun y => deriv (fun s => (w s).2.2 y) t + (turnedDirac (w t).2.2 y -
          ⟪p t, unitI * p t * unitI⟫ • (w t).2.2 y -
            (2 * ⟪∫ y, (w t).2.2 y ∂haar 3, unitI * p t * unitI⟫) • p t)) := by
  have hb : IsSmoothFunctionFamily fun t => (w t).1 := hw.1.1.1
  have h1 := turnedRateDeriv_const (p t) (hw.2 t).1.2
  have h2 : ∫ _ : FlatTorus 3, m t ∂haar 3 = m t := by simp
  rw [linearisedFlow,
    hessian_cube (isConfiguration_cubePoint (h.nonneg t) (h.norm_eq_one t)) (hw.2 t)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact congrArg (· + formDriftDeriv (fun _ => m t) (w t).1 y k)
      (hasDerivAt_pi.1 (hb.differentiableAt y t).hasDerivAt k).deriv
  · show deriv (fun s => (w s).2.1) t + ((turnedRate (fun _ => p t) +
      ν ⬝ᵥ (∫ _ : FlatTorus 3, m t ∂haar 3) + β) * (w t).2.1 +
        (turnedRateDeriv (fun _ => p t) (w t).2.2 + ν ⬝ᵥ (∫ y, (w t).1 y ∂haar 3)) * r t) = _
    rw [turnedRate_const, h1, h2]
  · show deriv (fun s => (w s).2.2 y) t + (turnedDirac (w t).2.2 y - turnedRate (fun _ => p t) •
      (w t).2.2 y - turnedRateDeriv (fun _ => p t) (w t).2.2 • p t) = _
    rw [turnedRate_const, h1]

/-- The limits of a decaying variation are smooth, and the spinor converges. -/
theorem exists_limits {l : Filter ℝ} [l.NeBot] (h : IsCubePath ν β m r p)
    {w : ℝ → Tangent (FlatTorus 3)}
    (hw : ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l (fun t => cubePoint (m t) (r t) (p t)) c ∧
      IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
        TendsToTangent (torusFrame (d := 3)) l w w₀) :
    ∃ (p₀ : ℍ[ℝ]) (f : FlatTorus 3 → ℝ), ‖p₀‖ = 1 ∧ Tendsto p l (𝓝 p₀) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsToTangent (torusFrame (d := 3)) l w
        (fun y k => -2 * frameDeriv torusFrame k f y, 0, fun y => f y • -(p₀ * unitI)) := by
  obtain ⟨c, w₀, hc, ⟨f, hf, rfl⟩, hw⟩ := hw
  have h1 (y : FlatTorus 3) : Tendsto p l (𝓝 (c.spinor y)) := hc.2.2.tendsto y
  have h2 (y : FlatTorus 3) : c.spinor y = c.spinor 0 := tendsto_nhds_unique (h1 y) (h1 0)
  refine ⟨c.spinor 0, f, ?_, h1 0, hf, ?_⟩
  · exact tendsto_nhds_unique ((h1 0).norm.congr h.norm_eq_one) tendsto_const_nhds
  · have e : gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) c f =
        (fun y k => -2 * frameDeriv torusFrame k f y, 0, fun y => f y • -(c.spinor 0 * unitI)) := by
      simp only [gaugeDirection, spinorSMul_I_torus, h2]
    exact e ▸ hw

/-- **The decaying solutions** of the linearised flow are constant in space. -/
theorem exists_isCubeVariation (h : IsCubePath ν β m r p) {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsDecaying isLocalFrameOn_torus (torusFrame 0) (fun t => cubePoint (m t) (r t) (p t)) w)
    (h0 : linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => cubePoint (m t) (r t) (p t)) w = 0) :
    ∃ x ρ n, IsCubeVariation ν β m r p x ρ n ∧ w = fun t => cubeTangent (x t) (ρ t) (n t) := by
  obtain ⟨hwa, hbot, htop⟩ := hw
  obtain ⟨p₀, f₀, hp₀, hpt₀, hf₀, hb₀, -, hη₀⟩ := exists_limits h hbot
  obtain ⟨p₁, f₁, hp₁, hpt₁, hf₁, hb₁, -, hη₁⟩ := exists_limits h htop
  have hg (t : ℝ) := (linearisedFlow_cube (ν := ν) (β := β) h hwa t).symm.trans (congrFun h0 t)
  obtain ⟨⟨⟨hwb, hwη⟩, hwρ⟩, hwt⟩ := hwa
  set b : ℝ → FlatTorus 3 → Fin 3 → ℝ := fun t => (w t).1
  set η : ℝ → FlatTorus 3 → ℍ[ℝ] := fun t => (w t).2.2
  have hb : IsSmoothFunctionFamily b := hwb
  have hη : IsSmoothFunctionFamily η := hwη
  set M : ℝ → Fin 3 → ℝ := fun t => ∫ y, b t y ∂haar 3
  set n : ℝ → ℍ[ℝ] := fun t => ∫ y, η t y ∂haar 3
  set l : ℝ → ℝ := fun t => ⟪p t, unitI * p t * unitI⟫
  have hp := h.contDiff.2.2.continuous
  have hl : Continuous l := by fun_prop
  have hlt {f : Filter ℝ} {q : ℍ[ℝ]} (hq : Tendsto p f (𝓝 q)) :
      Tendsto l f (𝓝 ⟪q, unitI * q * unitI⟫) :=
    hq.inner ((hq.const_mul unitI).mul_const unitI)
  -- the form
  have db (t : ℝ) (y : FlatTorus 3) : deriv (fun s => b s y) t =
      -(starCurvature isLocalFrameOn_torus (torusFrame 0) (b t) y + b t y +
        ((fun k => 4 * m t k * M t k) - M t)) := by
    rw [eq_neg_of_add_eq_zero_left (congrFun (congrArg (fun v => v.1) (hg t)) y), formDriftDeriv,
      show ∫ _ : FlatTorus 3, m t ∂haar 3 = m t by simp]
    abel
  have hdf {f : FlatTorus 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => -2 * frameDeriv torusFrame k f y :=
    contMDiff_pi_space.2 fun k => (contMDiff_const (c := (-2 : ℝ))).mul
      (contMDiff_frameDeriv_torusFrame hf k)
  have eM (t : ℝ) (y : FlatTorus 3) : b t y = M t :=
    eq_mean_of_curl_flow hb db (hdf hf₀) (hdf hf₁) hb₀ hb₁ t y
  have hM (t : ℝ) (k : Fin 3) : HasDerivAt (fun t => M t k) (-(4 * m t k * M t k)) t := by
    have i1 := integrable_of_continuous_torus
      (contMDiff_starCurvature_torus (hb.contMDiff t)).continuous
    have i2 := integrable_of_continuous_torus (hb.contMDiff t).continuous
    have h2 := hasDerivAt_integral_family hb t
    simp only [db] at h2
    rw [integral_neg, integral_add (i1.fun_add i2) (integrable_const _), integral_add i1 i2,
      integral_starCurvature_torus (hb.contMDiff t), zero_add] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    rw [add_sub_cancel] at h2
    exact hasDerivAt_pi.1 h2 k
  -- the spinor
  have dη (t : ℝ) (y : FlatTorus 3) : deriv (fun s => η s y) t =
      -(turnedDirac (η t) y - l t • η t y - (2 * ⟪n t, unitI * p t * unitI⟫) • p t) :=
    eq_neg_of_add_eq_zero_left (congrFun (congrArg (fun v => v.2.2) (hg t)) y)
  have hfp {f : FlatTorus 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (q : ℍ[ℝ]) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => f y • -(q * unitI) := hf.smul contMDiff_const
  have en (t : ℝ) (y : FlatTorus 3) : η t y = n t := by
    refine eq_mean_of_dirac_flow hη hl (c := fun t => unitI * n t * unitI - n t * unitI -
      (2 * ⟪n t, unitI * p t * unitI⟫) • p t) (fun t y => ?_) (hfp hf₀ p₀) (hfp hf₁ p₁) hη₀ hη₁
        (hlt hpt₀) (hlt hpt₁) (abs_le.1 (abs_inner_unitI_le hp₀)).2
          (abs_le.1 (abs_inner_unitI_le hp₁)).1 t y
    rw [dη, turnedDirac, sub_mul]
    abel
  have eη (t : ℝ) : η t = fun _ => n t := funext (en t)
  refine ⟨M, fun t => (w t).2.1, n,
    ⟨⟨contDiff_integral_family hb, hwρ, contDiff_integral_family hη⟩, fun t => ?_, hM,
      fun t => ?_, fun t => ?_⟩, ?_⟩
  · have h2 := (hwt t).2
    rw [frameVolume_torusFrame_eq_haar, show (w t).2.2 = fun _ => n t from eη t] at h2
    simpa [cubePoint] using h2
  · have h2 := congrArg (fun v => v.2.1) (hg t)
    have h3 := (hwρ.differentiable (by simp) t).hasDerivAt
    exact h3.congr_deriv (eq_neg_of_add_eq_zero_left h2)
  · have h2 := (hη.differentiableAt 0 t).hasDerivAt
    rw [dη, eη, turnedDirac_const] at h2
    exact h2.congr_of_eventuallyEq (.of_forall fun s => (en s 0).symm)
  · exact funext fun t => Prod.ext (funext (eM t)) (Prod.ext rfl (eη t))

/-- The gauge action of a constant. -/
theorem gaugeDirection_cubePoint (m : Fin 3 → ℝ) (r : ℝ) (p : ℍ[ℝ]) (c : ℝ) :
    gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
      (cubePoint m r p) (fun _ => c) = cubeTangent 0 0 (-c • (p * unitI)) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
  · show -2 * frameDeriv torusFrame k (fun _ => c) y = 0
    rw [frameDeriv_fun_const, mul_zero]
  · show c • spinorSMul (direction isLocalFrameOn_torus (torusFrame 0) y) Complex.I p = _
    rw [spinorSMul_I_torus, smul_neg, neg_smul]
    rfl

variable {x : ℝ → Fin 3 → ℝ} {ρ : ℝ → ℝ} {n : ℝ → ℍ[ℝ]}

/-- The variation converges along `l` to a tangent of the gauge orbit. -/
def HasOrbitEnd (l : Filter ℝ) (m : ℝ → Fin 3 → ℝ) (r : ℝ → ℝ) (p : ℝ → ℍ[ℝ]) (x : ℝ → Fin 3 → ℝ)
    (ρ : ℝ → ℝ) (n : ℝ → ℍ[ℝ]) : Prop :=
  ∃ (m₀ : Fin 3 → ℝ) (r₀ : ℝ) (p₀ : ℍ[ℝ]) (c : ℝ), Tendsto m l (𝓝 m₀) ∧ Tendsto r l (𝓝 r₀) ∧
    Tendsto p l (𝓝 p₀) ∧ Tendsto x l (𝓝 0) ∧ Tendsto ρ l (𝓝 0) ∧
      Tendsto n l (𝓝 (c • (p₀ * unitI)))

/-- **Constant variations which converge to the orbits** are decaying solutions. -/
theorem IsCubeVariation.isDecaying (h : IsCubePath ν β m r p)
    (hv : IsCubeVariation ν β m r p x ρ n) (h0 : HasOrbitEnd atBot m r p x ρ n)
    (h1 : HasOrbitEnd atTop m r p x ρ n) :
    IsDecaying isLocalFrameOn_torus (torusFrame 0) (fun t => cubePoint (m t) (r t) (p t))
        (fun t => cubeTangent (x t) (ρ t) (n t)) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) (r t) (p t)) (fun t => cubeTangent (x t) (ρ t) (n t)) = 0 := by
  obtain ⟨⟨hx, hρ, hn⟩, hpn, dx, dρ, dn⟩ := hv
  have ht : IsTangentAlong (torusFrame (d := 3)) (fun t => cubePoint (m t) (r t) (p t))
      fun t => cubeTangent (x t) (ρ t) (n t) := by
    refine ⟨⟨⟨contMDiff_family_of_contDiff hx, contMDiff_family_of_contDiff hn⟩, hρ⟩, fun t =>
      ⟨⟨contMDiff_const, contMDiff_const⟩, ?_⟩⟩
    rw [frameVolume_torusFrame_eq_haar]
    simpa [cubePoint, cubeTangent] using hpn t
  have hend {l : Filter ℝ} (hl : HasOrbitEnd l m r p x ρ n) :
      ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l (fun t => cubePoint (m t) (r t) (p t)) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
          TendsToTangent (torusFrame (d := 3)) l (fun t => cubeTangent (x t) (ρ t) (n t)) w₀ := by
    obtain ⟨m₀, r₀, p₀, c, hm, hr, hp, hx, hρ, hn⟩ := hl
    exact ⟨cubePoint m₀ r₀ p₀, cubeTangent 0 0 (c • (p₀ * unitI)), tendsToPoint_cubePoint hm hr hp,
      ⟨fun _ => -c, contMDiff_const, by rw [gaugeDirection_cubePoint, neg_neg]⟩,
      tendsSmoothly_const_family (.of_forall fun t => rfl) hx, hρ,
      tendsSmoothly_const_family (.of_forall fun t => rfl) hn⟩
  refine ⟨⟨ht, hend h0, hend h1⟩, funext fun t => ?_⟩
  rw [linearisedFlow_cube h ht]
  refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · show deriv x t + formDriftDeriv (fun _ => m t) (fun _ => x t) y = 0
    rw [(hasDerivAt_pi.2 (dx t)).deriv]
    funext k
    simp [formDriftDeriv, starCurvature_torus, frameDeriv_fun_const]
  · show deriv ρ t + ((⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β) * ρ t +
      (2 * ⟪∫ _ : FlatTorus 3, n t ∂haar 3, unitI * p t * unitI⟫ +
        ν ⬝ᵥ (∫ _ : FlatTorus 3, x t ∂haar 3)) * r t) = 0
    rw [(dρ t).deriv]
    simp
  · show deriv n t + (turnedDirac (fun _ => n t) y - ⟪p t, unitI * p t * unitI⟫ • n t -
      (2 * ⟪∫ _ : FlatTorus 3, n t ∂haar 3, unitI * p t * unitI⟫) • p t) = 0
    rw [(dn t).deriv, turnedDirac_const]
    simp

end FurtherTheory.TorusCube
