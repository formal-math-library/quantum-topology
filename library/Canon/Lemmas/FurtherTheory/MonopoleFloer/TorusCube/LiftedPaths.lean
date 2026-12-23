/-
Irreducible trajectories over the edges of the cube on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossPath
import Canon.Lemmas.MonopoleFloer.DimensionRank
import Canon.Lemmas.MonopoleFloer.Reducible.RadialEquation

/-!
# Irreducible trajectories

The distance of a trajectory from the boundary of the blow-up satisfies a linear equation whose
coefficient is the rate.  So if the rate changes from negative to positive, there are irreducible
trajectories with the same forms and spinors as a reducible one.  The distance is a parameter of
their moduli space, and the time is another one.

## Main results

* `TorusCube.IsCubePath.exists_pos`: **irreducible trajectories**.
* `TorusCube.IsCubePath.linearIndependent`: the time and the distance are independent parameters.
* `TorusCube.hasDimension_edge`: over an edge of the cube there are no others.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ}

/-- The data converge along `l` to a critical point on the boundary of the blow-up. -/
def HasVertexEnd (l : Filter ℝ) (m : ℝ → Fin 3 → ℝ) (r : ℝ → ℝ) (p : ℝ → ℍ[ℝ]) : Prop :=
  ∃ (m₀ : Fin 3 → ℝ) (p₀ : ℍ[ℝ]), (∀ k, m₀ k ^ 2 = 1) ∧
    unitI * p₀ * unitI = ⟪p₀, unitI * p₀ * unitI⟫ • p₀ ∧ Tendsto m l (𝓝 m₀) ∧
      Tendsto r l (𝓝 0) ∧ Tendsto p l (𝓝 p₀)

namespace IsCubePath

variable {m : ℝ → Fin 3 → ℝ} {r : ℝ → ℝ} {p : ℝ → ℍ[ℝ]} (hF : IsCubePath ν β m r p)
include hF

/-- **The velocity of a path** solves the linearised flow. -/
theorem isCubeVariation_deriv :
    IsCubeVariation ν β m r p (deriv m) (deriv r) (deriv p) := by
  obtain ⟨⟨hm, hr, hp⟩, h1, -, dm, dr, dp⟩ := hF
  have em : deriv m = fun t k => -(2 * (m t k ^ 2 - 1)) :=
    funext fun t => (hasDerivAt_pi.2 (dm t)).deriv
  have er : deriv r = fun t => -((⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β) * r t) :=
    funext fun t => (dr t).deriv
  have ep : deriv p = fun t => -(unitI * p t * unitI - ⟪p t, unitI * p t * unitI⟫ • p t) :=
    funext fun t => (dp t).deriv
  have hd (t : ℝ) : HasDerivAt m (deriv m t) t := (hm.differentiable (by simp) t).hasDerivAt
  have hd' (t : ℝ) : HasDerivAt p (deriv p t) t := (hp.differentiable (by simp) t).hasDerivAt
  have dl (t : ℝ) : HasDerivAt (fun t => ⟪p t, unitI * p t * unitI⟫)
      (2 * ⟪deriv p t, unitI * p t * unitI⟫) t := by
    refine ((hd' t).inner ℝ (((hd' t).const_mul unitI).mul_const unitI)).congr_deriv ?_
    rw [inner_unitI_mul_mul, real_inner_comm (deriv p t), two_mul]
  have dν (t : ℝ) : HasDerivAt (fun t => ν ⬝ᵥ m t) (ν ⬝ᵥ deriv m t) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 (hd t) k).const_mul (ν k)
  refine ⟨⟨(contDiff_infty_iff_deriv.1 hm).2, (contDiff_infty_iff_deriv.1 hr).2,
    (contDiff_infty_iff_deriv.1 hp).2⟩, fun t => ?_, fun t k => ?_, fun t => ?_, fun t => ?_⟩
  · have h2 := (hd' t).norm_sq
    simp only [h1, one_pow] at h2
    linarith [h2.unique (hasDerivAt_const t 1)]
  · rw [em]
    exact (((((hasDerivAt_pi.1 (hd t) k).fun_pow 2).sub_const 1).const_mul 2).fun_neg).congr_deriv
      (by rw [em]; norm_num; ring)
  · rw [er]
    exact ((((dl t).fun_add (dν t)).add_const β).fun_mul
      (hr.differentiable (by simp) t).hasDerivAt).fun_neg.congr_deriv (by rw [er]; ring)
  · nth_rw 1 [ep]
    refine ((((hd' t).const_mul unitI).mul_const unitI).fun_sub
      ((dl t).fun_smul (hd' t))).fun_neg.congr_deriv ?_
    abel

/-- The velocity tends to zero at a critical point. -/
private theorem hasOrbitEnd_deriv {l : Filter ℝ} (h : HasVertexEnd l m r p) :
    HasOrbitEnd l m r p (deriv m) (deriv r) (deriv p) := by
  obtain ⟨m₀, p₀, hm₀, hp₀, hm, hr, hp⟩ := h
  have hi := (hp.const_mul unitI).mul_const unitI
  refine ⟨m₀, 0, p₀, 0, hm, hr, hp, ?_, ?_, ?_⟩
  · rw [show deriv m = fun t k => -(2 * (m t k ^ 2 - 1)) from
      funext fun t => (hasDerivAt_pi.2 (hF.hasDerivAt_form t)).deriv]
    refine tendsto_pi_nhds.2 fun k => ?_
    have h1 := ((((tendsto_pi_nhds.1 hm k).pow 2).sub_const 1).const_mul 2).neg
    simpa [hm₀] using h1
  · rw [show deriv r = _ from funext fun t => (hF.hasDerivAt_radius t).deriv]
    have h1 : Tendsto (fun t => ν ⬝ᵥ m t) l (𝓝 (ν ⬝ᵥ m₀)) :=
      tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.1 hm k).const_mul _
    simpa using ((((hp.inner (𝕜 := ℝ) hi).add h1).add_const β).mul hr).neg
  · rw [show deriv p = _ from funext fun t => (hF.hasDerivAt_spinor t).deriv]
    have h1 := (hi.sub ((hp.inner (𝕜 := ℝ) hi).smul hp)).neg
    rw [← hp₀, sub_self, neg_zero] at h1
    simpa using h1

/-- **Irreducible trajectories** with the same forms and spinors as a given one, if the rate changes
from negative to positive. -/
theorem exists_pos {m₀ m₁ : Fin 3 → ℝ} {p₀ p₁ : ℍ[ℝ]} (hm₀ : Tendsto m atBot (𝓝 m₀))
    (hm₁ : Tendsto m atTop (𝓝 m₁)) (hp₀ : Tendsto p atBot (𝓝 p₀)) (hp₁ : Tendsto p atTop (𝓝 p₁))
    (h : ⟪p₀, unitI * p₀ * unitI⟫ + ν ⬝ᵥ m₀ + β < 0)
    (h' : 0 < ⟪p₁, unitI * p₁ * unitI⟫ + ν ⬝ᵥ m₁ + β) :
    ∃ R, (∀ t, 0 < R t) ∧ IsCubePath ν β m R p ∧ Tendsto R atBot (𝓝 0) ∧
      Tendsto R atTop (𝓝 0) := by
  have hp := hF.contDiff.2.2
  have hs : ContDiff ℝ ∞ fun t => ⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β :=
    ((hp.inner ℝ ((contDiff_const.mul hp).mul contDiff_const)).add (ContDiff.sum fun k _ =>
      contDiff_const.mul (contDiff_pi.1 hF.contDiff.1 k))).add contDiff_const
  have hl {l : Filter ℝ} {m₀ : Fin 3 → ℝ} {p₀ : ℍ[ℝ]} (hm : Tendsto m l (𝓝 m₀))
      (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun t => ⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β) l
        (𝓝 (⟪p₀, unitI * p₀ * unitI⟫ + ν ⬝ᵥ m₀ + β)) :=
    ((hp.inner ((hp.const_mul unitI).mul_const unitI)).add (tendsto_finsetSum _ fun k _ =>
      (tendsto_pi_nhds.1 hm k).const_mul _)).add_const β
  exact ⟨_, fun t => Real.exp_pos _, ⟨⟨hF.contDiff.1, contDiff_radialSolution hs, hp⟩,
    hF.norm_eq_one, fun t => (Real.exp_pos _).le, hF.hasDerivAt_form, fun t =>
      (hasDerivAt_radialSolution hs.continuous t).congr_deriv (neg_mul _ _), hF.hasDerivAt_spinor⟩,
    tendsto_radialSolution_atBot hs.continuous (hl hm₀ hp₀) h,
    tendsto_radialSolution_atTop hs.continuous (hl hm₁ hp₁) h'⟩

/-- The variation of the distance from the boundary alone solves the linearised flow, too. -/
theorem isCubeVariation_radial {r' : ℝ → ℝ} :
    IsCubeVariation ν β m r' p (fun _ => 0) r fun _ => 0 where
  contDiff := ⟨contDiff_const, hF.contDiff.2.1, contDiff_const⟩
  inner_eq_zero _ := inner_zero_right _
  hasDerivAt_form t k := (hasDerivAt_const t 0).congr_deriv (by simp)
  hasDerivAt_radius t := (hF.hasDerivAt_radius t).congr_deriv (by simp)
  hasDerivAt_spinor t := (hasDerivAt_const t 0).congr_deriv (by simp)

/-- **The time and the distance from the boundary are independent parameters.** -/
theorem linearIndependent {t : ℝ} (ht : deriv m t ≠ 0 ∨ deriv p t ≠ 0) {R : ℝ → ℝ} (hR : R t ≠ 0) :
    letI G := (gaugePaths (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
      fun t => cubePoint (m t) (r t) (p t)).mkQ
    LinearIndependent ℝ ![G fun t => cubeTangent (deriv m t) (deriv r t) (deriv p t),
      G fun t => cubeTangent 0 (R t) 0] := by
  refine LinearIndependent.pair_iff.2 fun c d h => ?_
  rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨f, hf, h⟩ := h
  have h1 := h t
  have hm (k : Fin 3) : c * deriv m t k = 0 := by
    have h2 (y : FlatTorus 3) : c * deriv m t k = -2 * frameDeriv torusFrame k f y := by
      simpa [cubeTangent, gaugeDirection] using congrFun (congrFun (congrArg (fun v => v.1) h1) y) k
    have h3 := integral_frameDeriv_eq_zero hf (i := k)
    rw [show frameDeriv torusFrame k f = fun _ => c * deriv m t k / -2 from
      funext fun y => by linarith [h2 y]] at h3
    simpa using h3
  have hp : c • deriv p t = 0 := by
    have h2 : c • deriv p t = -(f 0 • (p t * unitI)) := by
      have h3 := congrFun (congrArg (fun v => v.2.2) h1) 0
      simpa [cubeTangent, gaugeDirection, spinorSMul_I_torus, cubePoint] using h3
    have h3 : ⟪unitI * p t, p t⟫ = 0 := by
      have h4 := inner_imQ_mul (Pi.single 0 1) (p t) (p t)
      rw [real_inner_comm (imQ _ * p t) (p t)] at h4
      exact self_eq_neg.1 h4
    have h4 : ⟪p t, p t * unitI⟫ = 0 := by
      have h5 := inner_mul_unitI (p t) (p t)
      rw [real_inner_comm (p t) (p t * unitI)] at h5
      exact self_eq_neg.1 h5
    have h5 : ⟪deriv p t, p t * unitI⟫ = 0 := by
      rw [(hF.hasDerivAt_spinor t).deriv, inner_neg_left, inner_sub_left, real_inner_smul_left, h4,
        inner_mul_unitI, mul_assoc (unitI * p t), unitI_mul_unitI, mul_neg_one, inner_neg_left, h3]
      simp
    have h6 := congrArg (fun q => ⟪q, p t * unitI⟫) h2
    have h7 : ‖p t * unitI‖ = 1 := by
      rw [norm_mul, hF.norm_eq_one, show ‖unitI‖ = 1 from norm_imQ_single 0, one_mul]
    simp only [real_inner_smul_left, h5, mul_zero, inner_neg_left, real_inner_self_eq_norm_sq, h7,
      one_pow, mul_one] at h6
    rw [h2, neg_eq_zero.1 h6.symm, zero_smul, neg_zero]
  obtain rfl : c = 0 := by
    rcases ht with ht | ht
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 ht
      exact (mul_eq_zero.1 (hm k)).resolve_right hk
    · exact (smul_eq_zero.1 hp).resolve_right ht
  have h2 : d * R t = 0 := by
    simpa [cubeTangent, gaugeDirection] using congrArg (fun v => v.2.1) h1
  exact ⟨rfl, (mul_eq_zero.1 h2).resolve_right hR⟩

/-- The velocity and the variation of the distance are decaying solutions. -/
theorem span_le_solutionSpace {R : ℝ → ℝ} (hR : IsCubePath ν β m R p)
    (hb : HasVertexEnd atBot m r p) (ht : HasVertexEnd atTop m r p) (hRb : Tendsto R atBot (𝓝 0))
    (hRt : Tendsto R atTop (𝓝 0)) :
    letI G := (gaugePaths (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
      fun t => cubePoint (m t) (r t) (p t)).mkQ
    Submodule.span ℝ (range ![G fun t => cubeTangent (deriv m t) (deriv r t) (deriv p t),
      G fun t => cubeTangent 0 (R t) 0]) ≤ solutionSpace isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation ν β) univ fun t => cubePoint (m t) (r t) (p t) := by
  have he {l : Filter ℝ} (h : HasVertexEnd l m r p) (hR : Tendsto R l (𝓝 0)) :
      HasOrbitEnd l m r p (fun _ => 0) R fun _ => 0 :=
    let ⟨m₀, p₀, _, _, hm, hr, hp⟩ := h
    ⟨m₀, 0, p₀, 0, hm, hr, hp, tendsto_const_nhds, hR, by simpa using tendsto_const_nhds⟩
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [Submodule.subset_span ⟨_, ⟨mem_univ _, hF.isCubeVariation_deriv.isDecaying hF
      (hF.hasOrbitEnd_deriv hb) (hF.hasOrbitEnd_deriv ht)⟩, rfl⟩,
    Submodule.subset_span ⟨_, ⟨mem_univ _, hR.isCubeVariation_radial.isDecaying hF (he hb hRb)
      (he ht hRt)⟩, rfl⟩]

end IsCubePath

section Edge

variable {m : Fin 3 → ℝ} {k : Fin 3} {p : ℍ[ℝ]} {s : ℝ} (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p)
include hm hp hs

/-- **The dimension over an edge** along which the rate becomes positive is two, for reducible and
for irreducible trajectories. -/
theorem hasDimension_edge {τ : ℝ} {r : ℝ → ℝ}
    (hF : IsCubePath ν β (fun t => Function.update m k (crossForm (t + τ))) r fun _ => p)
    (h : s + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (h' : 0 < s + ν ⬝ᵥ Function.update m k 1 + β) :
    HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => cubePoint (Function.update m k (crossForm (t + τ))) (r t) p) 2 := by
  have hl : ⟪p, unitI * p * unitI⟫ = s := by
    rw [hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
  have hb := tendsto_update m k
    (tendsto_crossForm.1.comp (tendsto_atBot_add_const_right _ τ tendsto_id))
  have ht := tendsto_update m k
    (tendsto_crossForm.2.comp (tendsto_atTop_add_const_right _ τ tendsto_id))
  obtain ⟨R, hR0, hR, hRb, hRt⟩ := hF.exists_pos hb ht tendsto_const_nhds tendsto_const_nhds
    (by rwa [hl]) (by rwa [hl])
  have hu {ρ : ℝ → ℝ} (hρ : ∀ t, HasDerivAt ρ (-((⟪p, unitI * p * unitI⟫ +
      ν ⬝ᵥ Function.update m k (crossForm (t + τ)) + β) * ρ t)) t) : ∃ c, ρ = fun t => c * R t := by
    have h1 := exists_eq_smul_of_hasDerivAt (fun t => (hR0 t).ne')
      (fun t => (hR.hasDerivAt_radius t).congr_deriv (neg_mul _ _).symm)
      fun t => (hρ t).congr_deriv (neg_mul _ _).symm
    exact ⟨(R 0)⁻¹ * ρ 0, funext fun t => (h1 t).trans (by simp only [smul_eq_mul]; ring)⟩
  have hd (t : ℝ) : deriv (fun t => Function.update m k (crossForm (t + τ))) t =
      Pi.single k (8 * (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2) := by
    rw [(hasDerivAt_pi.2 (hF.hasDerivAt_form t)).deriv]
    funext j
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, Pi.single_eq_same, crossForm]
      linear_combination -2 * (flowUnstable (t + τ) ^ 2 + flowStable (t + τ) ^ 2 + 1) *
        flowUnstable_sq_add (t + τ)
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj, hm]
  have hli := hF.linearIndependent (t := 0) (.inl (by
    have h1 := pow_pos (mul_pos (flowUnstable_pos (0 + τ)) (flowStable_pos (0 + τ))) 2
    rw [hd, Ne, Pi.single_eq_zero_iff]
    positivity)) (hR0 0).ne'
  obtain ⟨c, rfl⟩ := hu hF.hasDerivAt_radius
  have hr {l : Filter ℝ} (h : Tendsto R l (𝓝 0)) : Tendsto (fun t => c * R t) l (𝓝 0) := by
    simpa using h.const_mul c
  have hu2 {ε : ℝ} (hε : ε ^ 2 = 1) (j : Fin 3) : Function.update m k ε j ^ 2 = 1 := by
    rw [Function.update_apply]
    split_ifs
    exacts [hε, hm j]
  have hp' : unitI * p * unitI = ⟪p, unitI * p * unitI⟫ • p := by rw [hl, hs]
  have h3 := finrank_span_eq_card hli
  refine hasDimensionWithin_iff.2 ?_
  suffices h4 : solutionSpace _ _ _ _ _ = _ by
    rw [h4]
    exact ⟨Module.Finite.span_of_finite ℝ (finite_range _), h3⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (hF.span_le_solutionSpace hR
    ⟨_, p, hu2 (by norm_num), hp', hb, hr hRb, tendsto_const_nhds⟩
    ⟨_, p, hu2 (by norm_num), hp', ht, hr hRt, tendsto_const_nhds⟩ hRb hRt)
  rintro _ ⟨w, ⟨-, hwd, hw0⟩, rfl⟩
  obtain ⟨C, e, ρ, hv, rfl⟩ := exists_eq_cubeTangent_of_edge hm hp hs hF hwd hw0
  have h4 : ⟪p * unitI, p⟫ = 0 := by
    have h5 := inner_mul_unitI p p
    rw [real_inner_comm] at h5
    exact self_eq_neg.1 h5
  obtain ⟨d, hd'⟩ := hu (ρ := fun t => ρ t - C / 8 * deriv (fun t => c * R t) t) fun t =>
    ((hv.hasDerivAt_radius t).fun_sub ((hF.isCubeVariation_deriv.hasDerivAt_radius t).const_mul
      (C / 8))).congr_deriv (by
        simp only [hd, deriv_const, hs, real_inner_smul_left, real_inner_smul_right, h4,
          inner_zero_left, dotProduct_single]
        ring)
  have h5 : (fun t => cubeTangent (Pi.single k (C * (flowUnstable (t + τ) *
      flowStable (t + τ)) ^ 2)) (ρ t) (e • (p * unitI))) - ((C / 8) • (fun t => cubeTangent
        (deriv (fun t => Function.update m k (crossForm (t + τ))) t) (deriv (fun t => c * R t) t)
          (deriv (fun _ => p) t)) + d • fun t => cubeTangent 0 (R t) 0) ∈
      gaugePaths (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        fun t => cubePoint (Function.update m k (crossForm (t + τ))) (c * R t) p := by
    refine ⟨fun _ => -e, contMDiff_const, fun t => ?_⟩
    rw [gaugeDirection_cubePoint, neg_neg]
    refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hd]
      show Pi.single k _ - ((C / 8) • Pi.single k _ + d • 0) = 0
      rw [← Pi.single_smul, smul_zero, add_zero, sub_eq_zero, smul_eq_mul]
      ring_nf
    · have h6 := congrFun hd' t
      show ρ t - (C / 8 * deriv (fun t => c * R t) t + d * R t) = 0
      linarith
    · show e • (p * unitI) - ((C / 8) • deriv (fun _ => p) t + d • 0) = e • (p * unitI)
      simp
  exact mem_of_eq_of_mem ((Submodule.Quotient.eq _).2 h5) (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (1 : Fin 2)))))

end Edge

end FurtherTheory.TorusCube
