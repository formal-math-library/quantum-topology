/-
The trajectories of the flow with sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Paths

/-!
# The trajectories between the sixteen critical classes

All trajectories are constant in space.  So they are the solutions of ordinary differential
equations.

## Main definitions

* `TorusCube.IsCubePath`: a path of constant data that moves by the flow.
* `TorusCube.HasCubeEnd`: its limit represents a critical class.

## Main results

* `TorusCube.exists_isCubePath_of_isTrajectory`, `TorusCube.IsCubePath.isTrajectory`: the
  trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The means of functions that tend to a constant tend to it. -/
theorem tendsto_mean_of_tendsSmoothly {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {l : Filter ℝ} {f : ℝ → FlatTorus 3 → V} {v : V}
    (h : TendsSmoothly (torusFrame (d := 3)) l f fun _ => v) (hf : ∀ t, Continuous (f t)) :
    Tendsto (fun t => ∫ z, f t z ∂haar 3) l (𝓝 v) := by
  simpa using h.tendsto_integral hf continuous_const

section Rate

variable {φ : ℝ → FlatTorus 3 → ℍ[ℝ]} (hφ : IsSmoothFunctionFamily φ)
include hφ

/-- The images of a smooth path of spinors. -/
theorem isSmoothFunctionFamily_turnedDirac : IsSmoothFunctionFamily fun t => turnedDirac (φ t) := by
  have hm := contDiff_integral_family hφ
  refine ((isSmoothFunctionFamily_flatDirac hφ).add ((isSmoothFunctionFamily_sub_mean hφ).clm_comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip unitI))).add (contMDiff_family_of_contDiff
      (c := fun t => unitI * (∫ z, φ t z ∂haar 3) * unitI) ?_)
  exact (contDiff_const.mul hm).mul contDiff_const

/-- The rate is continuous in the time. -/
theorem continuous_turnedRate : Continuous fun t => turnedRate (φ t) :=
  (contDiff_integral_family (f := fun p : ℝ × FlatTorus 3 => ⟪φ p.1 p.2, turnedDirac (φ p.1) p.2⟫)
    (contMDiff_bilin (innerSL ℝ) hφ (isSmoothFunctionFamily_turnedDirac hφ))).continuous

/-- The rate converges to that of a constant limit. -/
theorem tendsto_turnedRate {l : Filter ℝ} [l.IsCountablyGenerated] {p : ℍ[ℝ]}
    (h : TendsSmoothly (torusFrame (d := 3)) l φ fun _ => p) :
    Tendsto (fun t => turnedRate (φ t)) l (𝓝 ⟪p, unitI * p * unitI⟫) := by
  have hm := tendsto_mean_of_tendsSmoothly h fun t => (hφ.contMDiff t).continuous
  have h1 := tendsSmoothly_sub_mean hφ.contMDiff contMDiff_const h
  have h2 := tendsto_integral_inner (l := l) (f := φ) (f' := fun t => turnedDirac (φ t))
    (g := fun _ => p) (g' := fun _ => unitI * p * unitI) (fun t => (hφ.contMDiff t).continuous)
    (fun t => (contMDiff_turnedDirac (hφ.contMDiff t)).continuous) continuous_const continuous_const
    (h []) ?_
  · simp only [integral_const, probReal_univ, one_smul] at h2
    exact h2
  · intro ε hε
    have h3 := eventually_norm_flatDirac_sub_lt h (ε / 3) (by positivity)
    have h4 : Tendsto (fun t => unitI * (∫ z, φ t z ∂haar 3) * unitI) l (𝓝 (unitI * p * unitI)) :=
      (hm.const_mul unitI).mul_const unitI
    filter_upwards [h3, h1 [] (ε / 3) (by positivity), Metric.tendsto_nhds.1 h4 (ε / 3)
      (by positivity)] with t ha hb hc y
    have hb' : ‖φ t y - ∫ z, φ t z ∂haar 3‖ < ε / 3 := by simpa [iteratedFrameDeriv] using hb y
    have ha' : ‖flatDirac (φ t) y‖ < ε / 3 := by
      simpa [flatDirac, frameDeriv_fun_const] using ha y
    rw [dist_eq_norm] at hc
    rw [turnedDirac, add_sub_assoc]
    refine (norm_add₃_le (a := flatDirac (φ t) y)).trans_lt ?_
    rw [norm_mul, show ‖unitI‖ = 1 from norm_imQ_single 0, mul_one]
    linarith

end Rate

/-- The rate of a constant unit spinor is at most one. -/
theorem abs_inner_unitI_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1) : |⟪p, unitI * p * unitI⟫| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_mul, norm_mul, show ‖unitI‖ = 1 from norm_imQ_single 0, hp]
  norm_num

/-- A path of data that are constant in space moves by the flow. -/
structure IsCubePath (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ) (r : ℝ → ℝ) (p : ℝ → ℍ[ℝ]) :
    Prop where
  contDiff : ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ p
  norm_eq_one (t : ℝ) : ‖p t‖ = 1
  nonneg (t : ℝ) : 0 ≤ r t
  hasDerivAt_form (t : ℝ) (k : Fin 3) : HasDerivAt (fun t => m t k) (-(2 * (m t k ^ 2 - 1))) t
  hasDerivAt_radius (t : ℝ) :
    HasDerivAt r (-((⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β) * r t)) t
  hasDerivAt_spinor (t : ℝ) :
    HasDerivAt p (-(unitI * p t * unitI - ⟪p t, unitI * p t * unitI⟫ • p t)) t

/-- The data converge along `l` to a representative of the class `a`. -/
def HasCubeEnd {ν : Fin 3 → ℝ} {β : ℝ} (l : Filter ℝ) (m : ℝ → Fin 3 → ℝ) (r : ℝ → ℝ) (p : ℝ → ℍ[ℝ])
    (a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) : Prop :=
  ∃ (m₀ : Fin 3 → ℝ) (p₀ : ℍ[ℝ]), a.IsRepresentedBy _ _ _ (cubePoint m₀ 0 p₀) ∧
    Tendsto m l (𝓝 m₀) ∧ Tendsto r l (𝓝 0) ∧ Tendsto p l (𝓝 p₀)

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {r : ℝ → ℝ} {p : ℝ → ℍ[ℝ]}

/-- Converging data give converging points. -/
theorem tendsToPoint_cubePoint {l : Filter ℝ} {m₀ : Fin 3 → ℝ} {r₀ : ℝ} {p₀ : ℍ[ℝ]}
    (hm : Tendsto m l (𝓝 m₀)) (hr : Tendsto r l (𝓝 r₀)) (hp : Tendsto p l (𝓝 p₀)) :
    TendsToPoint (torusFrame (d := 3)) l (fun t => cubePoint (m t) (r t) (p t))
      (cubePoint m₀ r₀ p₀) :=
  ⟨tendsSmoothly_const_family (.of_forall fun _ => rfl) hm, hr,
    tendsSmoothly_const_family (.of_forall fun _ => rfl) hp⟩

variable {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- The data of a trajectory are constant in space. -/
theorem exists_isCubePath_of_isTrajectory (h0 : HasRates ν β) {γ : ℝ → BlownUp (FlatTorus 3)}
    (h : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ) :
    ∃ m r p, IsCubePath ν β m r p ∧ HasCubeEnd atBot m r p a ∧ HasCubeEnd atTop m r p b ∧
      γ = fun t => cubePoint (m t) (r t) (p t) := by
  obtain ⟨⟨⟨ha, hφ⟩, hr⟩, hc, hflow, ⟨c₀, hc₀, ht₀⟩, c₁, hc₁, ht₁⟩ := h
  obtain ⟨m₀, s₀, p₀, hm₀, hp₀, hs₀, rfl⟩ := (isCriticalPoint_cube_iff h0).1 hc₀.choose
  obtain ⟨m₁, s₁, p₁, hm₁, hp₁, hs₁, rfl⟩ := (isCriticalPoint_cube_iff h0).1 hc₁.choose
  have h1 (t : ℝ) : ∫ y, ‖(γ t).spinor y‖ ^ 2 ∂haar 3 = 1 := by
    rw [← (hc t).2.2, frameVolume_torusFrame_eq_haar]
  have hg (t : ℝ) := (hflow t).trans
    (congrArg Neg.neg (blownGradient_cube (ν := ν) (β := β) (hc t).1.2 (h1 t)))
  set A : ℝ → FlatTorus 3 → Fin 3 → ℝ := fun t => (γ t).form
  set φ : ℝ → FlatTorus 3 → ℍ[ℝ] := fun t => (γ t).spinor
  have hA : IsSmoothFunctionFamily A := ha
  have hφ' : IsSmoothFunctionFamily φ := hφ
  -- the forms
  set M : ℝ → Fin 3 → ℝ := fun t => ∫ y, A t y ∂haar 3
  have dA (t : ℝ) (y : FlatTorus 3) : deriv (fun s => A s y) t = -formDrift (A t) y := by
    refine (hasDerivAt_pi.2 fun k => ?_).deriv
    have h2 := (hasDerivAt_pi.1 (hA.differentiableAt y t).hasDerivAt k)
    refine h2.congr_deriv (h2.deriv.symm.trans ?_)
    exact congrFun (congrFun (congrArg (fun v => v.1) (hg t)) y) k
  have eM (t : ℝ) (y : FlatTorus 3) : A t y = M t := by
    refine eq_mean_of_curl_flow (c := fun t => (fun k => 2 * (M t k ^ 2 - 1)) - M t) hA
      (fun t y => ?_) contMDiff_const contMDiff_const ht₀.1 ht₁.1 t y
    rw [dA, formDrift]
    abel
  have hM (t : ℝ) (k : Fin 3) : HasDerivAt (fun t => M t k) (-(2 * (M t k ^ 2 - 1))) t := by
    have h2 := hasDerivAt_integral_family hA t
    simp only [dA, integral_neg] at h2
    rw [integral_formDrift (hA.contMDiff t)] at h2
    exact hasDerivAt_pi.1 h2 k
  -- the spinors
  have dφ (t : ℝ) (y : FlatTorus 3) : deriv (fun s => φ s y) t =
      -(turnedDirac (φ t) y - turnedRate (φ t) • φ t y) :=
    congrFun (congrArg (fun v => v.2.2) (hg t)) y
  set P : ℝ → ℍ[ℝ] := fun t => ∫ y, φ t y ∂haar 3
  have eP (t : ℝ) (y : FlatTorus 3) : φ t y = P t := by
    refine eq_mean_of_dirac_flow hφ' (continuous_turnedRate hφ') (c := fun t =>
      unitI * P t * unitI - P t * unitI) (fun t y => ?_) contMDiff_const contMDiff_const ht₀.2.2
        ht₁.2.2 (tendsto_turnedRate hφ' ht₀.2.2) (tendsto_turnedRate hφ' ht₁.2.2)
          (abs_le.1 (abs_inner_unitI_le hp₀)).2 (abs_le.1 (abs_inner_unitI_le hp₁)).1 t y
    rw [dφ, turnedDirac, sub_mul]
    abel
  have eφ (t : ℝ) : φ t = fun _ => P t := funext (eP t)
  have hP0 : Tendsto P atBot (𝓝 p₀) :=
    tendsto_mean_of_tendsSmoothly ht₀.2.2 fun t => (hφ'.contMDiff t).continuous
  have hP1 : Tendsto P atTop (𝓝 p₁) :=
    tendsto_mean_of_tendsSmoothly ht₁.2.2 fun t => (hφ'.contMDiff t).continuous
  refine ⟨M, fun t => (γ t).radius, P, ⟨⟨contDiff_integral_family ha, hr,
    contDiff_integral_family hφ⟩, fun t => ?_, fun t => (hc t).2.1, hM, fun t => ?_, fun t => ?_⟩,
    ⟨m₀, p₀, hc₀, tendsto_mean_of_tendsSmoothly ht₀.1 fun t => (hA.contMDiff t).continuous, ht₀.2.1,
      hP0⟩, ⟨m₁, p₁, hc₁, tendsto_mean_of_tendsSmoothly ht₁.1 fun t => (hA.contMDiff t).continuous,
        ht₁.2.1, hP1⟩, funext fun t => BlownUp.ext (funext (eM t)) rfl (eφ t)⟩
  · have h2 := h1 t
    rw [show (γ t).spinor = fun _ => P t from eφ t] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h2)
  · have h2 := (hr.differentiable (by simp) t).hasDerivAt
    refine h2.congr_deriv ((congrArg (fun v => v.2.1) (hg t)).trans ?_)
    show -((turnedRate (φ t) + ν ⬝ᵥ M t + β) * (γ t).radius) = _
    rw [eφ, turnedRate_const]
  · have h2 := (hφ'.differentiableAt 0 t).hasDerivAt
    rw [dφ, eφ, turnedRate_const, turnedDirac_const] at h2
    exact h2.congr_of_eventuallyEq (.of_forall fun s => (eP s 0).symm)

/-- **Converging paths of data that are constant in space are trajectories.** -/
theorem IsCubePath.isTrajectory (h : IsCubePath ν β m r p) (ha : HasCubeEnd atBot m r p a)
    (hb : HasCubeEnd atTop m r p b) :
    IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b
      fun t => cubePoint (m t) (r t) (p t) := by
  obtain ⟨⟨hm, hr, hp⟩, h1, h0, dm, dr, dp⟩ := h
  obtain ⟨m₀, p₀, hc₀, hm₀, hr₀, hp₀⟩ := ha
  obtain ⟨m₁, p₁, hc₁, hm₁, hr₁, hp₁⟩ := hb
  refine ⟨⟨⟨contMDiff_family_of_contDiff hm, contMDiff_family_of_contDiff hp⟩, hr⟩,
    fun t => isConfiguration_cubePoint (h0 t) (h1 t), fun t => ?_,
    ⟨_, hc₀, tendsToPoint_cubePoint hm₀ hr₀ hp₀⟩, ⟨_, hc₁, tendsToPoint_cubePoint hm₁ hr₁ hp₁⟩⟩
  rw [blownGradient_cubePoint (m t) (r t) (h1 t)]
  exact Prod.ext (funext fun y => funext fun k => (dm t k).deriv) (Prod.ext (dr t).deriv
    (funext fun y => (dp t).deriv))

end FurtherTheory.TorusCube
