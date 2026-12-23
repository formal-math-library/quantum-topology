/-
Trajectories along the edges of the cube on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Scalar

/-!
# The paths along the edges of the cube

The sixteen critical classes lie over the vertices of a cube of flat connections.  A path along an
edge of the cube changes the sign of one component of the one-form and keeps the spinor.

## Main definition

* `TorusCube.crossPath`: the path along an edge of the cube.

## Main results

* `TorusCube.isTrajectory_crossPath`: it is a trajectory.
* `TorusCube.exists_eq_cubeTangent_of_edge`: the decaying solutions along all trajectories over an
  edge.
* `TorusCube.hasReducibleDimension_crossPath`: its reducible moduli space has dimension one.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- Conjugation by `i` in coordinates. -/
theorem unitI_mul_mul (p : ℍ[ℝ]) : unitI * p * unitI = ⟨-p.re, -p.imI, p.imJ, p.imK⟩ := by
  ext <;> simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- **The eigenspaces are complex lines.** -/
theorem eq_smul_add_smul {s : ℝ} {p n : ℍ[ℝ]} (hp : ‖p‖ = 1) (h : unitI * p * unitI = s • p)
    (h' : unitI * n * unitI = s • n) : n = ⟪p, n⟫ • p + ⟪p * unitI, n⟫ • (p * unitI) := by
  have h1 : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hp, one_mul]
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
  have hs := sq_eq_one_of_unitI hp0 h
  rw [unitI_mul_mul] at h h'
  have h2 (q : ℍ[ℝ]) (hq : (⟨-q.re, -q.imI, q.imJ, q.imK⟩ : ℍ[ℝ]) = s • q) :
      (1 + s) * q.re = 0 ∧ (1 + s) * q.imI = 0 ∧ (1 - s) * q.imJ = 0 ∧ (1 - s) * q.imK = 0 := by
    have e1 := congrArg (fun q : ℍ[ℝ] => q.re) hq
    have e2 := congrArg (fun q : ℍ[ℝ] => q.imI) hq
    have e3 := congrArg (fun q : ℍ[ℝ] => q.imJ) hq
    have e4 := congrArg (fun q : ℍ[ℝ] => q.imK) hq
    simp at e1 e2 e3 e4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3, a4⟩ := h2 p h
  obtain ⟨b1, b2, b3, b4⟩ := h2 n h'
  have hi (a b : ℍ[ℝ]) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
    simp [Quaternion.inner_def]
  have u0 : (p * unitI).re = -p.imI := by simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have u1 : (p * unitI).imI = p.re := by simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have u2 : (p * unitI).imJ = p.imK := by simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have u3 : (p * unitI).imK = -p.imJ := by simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl
  · obtain ⟨a1, a2, b1, b2⟩ : p.re = 0 ∧ p.imI = 0 ∧ n.re = 0 ∧ n.imI = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    ext <;> simp [hi, u0, u1, u2, u3, a1, a2, b1, b2] at h1 ⊢
    · linear_combination -(n.imJ * h1)
    · linear_combination -(n.imK * h1)
  · obtain ⟨a1, a2, b1, b2⟩ : p.imJ = 0 ∧ p.imK = 0 ∧ n.imJ = 0 ∧ n.imK = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    ext <;> simp [hi, u0, u1, u2, u3, a1, a2, b1, b2] at h1 ⊢
    · linear_combination -(n.re * h1)
    · linear_combination -(n.imI * h1)

variable {ν : Fin 3 → ℝ} {β : ℝ}
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- The path along an edge of the cube: the component `k` of the one-form is `tanh 2t`, the others
are those of `m`, and the spinor is constant. -/
def crossPath (m : Fin 3 → ℝ) (k : Fin 3) (p : ℍ[ℝ]) (t : ℝ) : BlownUp (FlatTorus 3) :=
  cubePoint (Function.update m k (crossForm t)) 0 p

/-- **At a resting spinor** the converging solutions of the linearised flow are infinitesimal
phases. -/
theorem IsCubeVariation.exists_eq_smul_mul_unitI {m x : ℝ → Fin 3 → ℝ} {r ρ : ℝ → ℝ} {p : ℍ[ℝ]}
    {n : ℝ → ℍ[ℝ]} (hv : IsCubeVariation ν β m r (fun _ => p) x ρ n) {s : ℝ} (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (h0 : ∃ z, Tendsto n atBot (𝓝 z))
    (h1 : ∃ z, Tendsto n atTop (𝓝 z)) : ∃ c : ℝ, ∀ t, n t = c • (p * unitI) := by
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
  have dn (t : ℝ) : HasDerivAt n (-(unitI * n t * unitI - s • n t)) t := by
    refine (hv.hasDerivAt_spinor t).congr_deriv ?_
    rw [hs, real_inner_smul_right, real_inner_smul_right, real_inner_comm p (n t),
      hv.inner_eq_zero, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, mul_zero, mul_zero,
      zero_smul, sub_zero]
  have h2 (t : ℝ) : unitI * n t * unitI = s • n t := by
    have d1 (t : ℝ) : HasDerivAt (fun t => n t - s • (unitI * n t * unitI))
        ((2 * s) • (n t - s • (unitI * n t * unitI))) t := by
      refine ((dn t).sub ((((dn t).const_mul unitI).mul_const unitI).const_smul s)).congr_deriv ?_
      rw [mul_neg, neg_mul, mul_sub, sub_mul, unitI_unitI_mul_mul, mul_smul_comm, smul_mul_assoc]
      match_scalars <;> linarith
    have d2 {l : Filter ℝ} (h : ∃ z, Tendsto n l (𝓝 z)) :
        ∃ z, Tendsto (fun t => n t - s • (unitI * n t * unitI)) l (𝓝 z) := by
      obtain ⟨z, h⟩ := h
      exact ⟨_, h.sub (((h.const_mul unitI).mul_const unitI).const_smul s)⟩
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs2
    have d3 := sub_eq_zero.1 (eq_zero_of_hasDerivAt_smul (mul_ne_zero two_ne_zero hs0) d1 (d2 h0)
      (d2 h1) t)
    rw [d3, smul_smul, ← sq, hs2, one_smul, ← d3]
  have h3 (t : ℝ) : n t = n 0 := is_const_of_deriv_eq_zero (fun t => (dn t).differentiableAt)
    (fun t => by rw [(dn t).deriv, h2, sub_self, neg_zero]) t 0
  have h4 := eq_smul_add_smul hp hs (h2 0)
  rw [hv.inner_eq_zero, zero_smul, zero_add] at h4
  exact ⟨_, fun t => (h3 t).trans h4⟩

variable {m : Fin 3 → ℝ} {k : Fin 3} {p : ℍ[ℝ]} {s : ℝ} (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p)

/-- The components of the one-form converge together. -/
theorem tendsto_update {l : Filter ℝ} {x : ℝ → ℝ} {c : ℝ} (m : Fin 3 → ℝ) (k : Fin 3)
    (h : Tendsto x l (𝓝 c)) :
    Tendsto (fun t => Function.update m k (x t)) l (𝓝 (Function.update m k c)) :=
  tendsto_const_nhds.update k h

/-- The translation of the path is a solution of the linearised flow. -/
theorem isCubeVariation_crossForm :
    IsCubeVariation ν β (fun t => Function.update m k (crossForm t)) (fun _ => 0) (fun _ => p)
      (fun t => Pi.single k ((flowUnstable t * flowStable t) ^ 2)) (fun _ => 0) fun _ => 0 where
  contDiff := ⟨contDiff_pi.2 fun j => by
    by_cases h : j = k
    · subst h
      simpa using (contDiff_flowUnstable.mul contDiff_flowStable).pow 2
    · simpa [Pi.single_eq_of_ne h] using contDiff_const, contDiff_const, contDiff_const⟩
  inner_eq_zero _ := inner_zero_right _
  hasDerivAt_form t j := by
    by_cases h : j = k
    · subst h
      simp only [Pi.single_eq_same, Function.update_self]
      exact hasDerivAt_crossVelocity t
    · simpa [Pi.single_eq_of_ne h] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_radius t := (hasDerivAt_const t 0).congr_deriv (by simp)
  hasDerivAt_spinor t := (hasDerivAt_const t 0).congr_deriv (by simp)

include hm hp hs

/-- The path moves by the flow. -/
theorem isCubePath_crossForm :
    IsCubePath ν β (fun t => Function.update m k (crossForm t)) (fun _ => 0) fun _ => p where
  contDiff := ⟨contDiff_pi.2 fun j => by
    by_cases h : j = k
    · subst h
      simpa using contDiff_crossForm
    · simpa [Function.update_of_ne h] using contDiff_const, contDiff_const, contDiff_const⟩
  norm_eq_one _ := hp
  nonneg _ := le_rfl
  hasDerivAt_form t j := by
    by_cases h : j = k
    · subst h
      simpa using hasDerivAt_crossForm t
    · simpa [Function.update_of_ne h, hm] using hasDerivAt_const t (m j)
  hasDerivAt_radius t := (hasDerivAt_const t 0).congr_deriv (by simp)
  hasDerivAt_spinor t := (hasDerivAt_const t p).congr_deriv (by
    rw [hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    simp)

/-- The path is a trajectory. -/
theorem isTrajectory_crossPath
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (Function.update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p)) :
    IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b
      (crossPath m k p) :=
  (isCubePath_crossForm hm hp hs).isTrajectory
    ⟨_, _, ha, tendsto_update m k tendsto_crossForm.1, tendsto_const_nhds, tendsto_const_nhds⟩
    ⟨_, _, hb, tendsto_update m k tendsto_crossForm.2, tendsto_const_nhds, tendsto_const_nhds⟩

/-- **The decaying solutions along a trajectory over an edge**, reducible or not, move the time, the
distance from the boundary and the phase of the spinor. -/
theorem exists_eq_cubeTangent_of_edge {τ : ℝ} {r : ℝ → ℝ}
    (hF : IsCubePath ν β (fun t => Function.update m k (crossForm (t + τ))) r fun _ => p)
    {w : ℝ → Tangent (FlatTorus 3)} (hd : IsDecaying isLocalFrameOn_torus (torusFrame 0)
      (fun t => cubePoint (Function.update m k (crossForm (t + τ))) (r t) p) w)
    (h0 : linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => cubePoint (Function.update m k (crossForm (t + τ))) (r t) p) w = 0) :
    ∃ (C c : ℝ) (ρ : ℝ → ℝ), IsCubeVariation ν β
        (fun t => Function.update m k (crossForm (t + τ))) r (fun _ => p)
        (fun t => Pi.single k (C * (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2)) ρ
        (fun _ => c • (p * unitI)) ∧
      w = fun t => cubeTangent (Pi.single k (C * (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2))
        (ρ t) (c • (p * unitI)) := by
  obtain ⟨x, ρ, n, hv, rfl⟩ := exists_isCubeVariation hF hd h0
  have hlim {l : Filter ℝ} [l.NeBot] (h : ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l
        (fun t => cubePoint (Function.update m k (crossForm (t + τ))) (r t) p) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
          TendsToTangent (torusFrame (d := 3)) l (fun t => cubeTangent (x t) (ρ t) (n t)) w₀) :
      (∃ z, Tendsto x l (𝓝 z)) ∧ ∃ z, Tendsto n l (𝓝 z) := by
    obtain ⟨-, w₀, -, -, h1, -, h2⟩ := h
    exact ⟨⟨_, h1.tendsto 0⟩, _, h2.tendsto 0⟩
  obtain ⟨⟨x₀, hx₀⟩, n₀, hn₀⟩ := hlim hd.2.1
  obtain ⟨⟨x₁, hx₁⟩, n₁, hn₁⟩ := hlim hd.2.2
  obtain ⟨c, h2⟩ := hv.exists_eq_smul_mul_unitI hp hs ⟨_, hn₀⟩ ⟨_, hn₁⟩
  obtain rfl : n = fun _ => c • (p * unitI) := funext h2
  -- the form
  have h4 := exists_eq_smul_of_hasDerivAt
    (h := fun t => (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2)
    (f' := fun t => -(4 * crossForm (t + τ))) (x := fun t => x t k)
    (fun t => (pow_pos (mul_pos (flowUnstable_pos _) (flowStable_pos _)) 2).ne')
    (fun t => ((hasDerivAt_crossVelocity (t + τ)).comp_add_const t τ).congr_deriv
      (neg_mul _ _).symm)
    (fun t => (hv.hasDerivAt_form t k).congr_deriv (by
      rw [smul_eq_mul, Function.update_self, neg_mul]))
  have h5 (t : ℝ) : x t = Pi.single k (x t k) := funext fun j => by
    by_cases h : j = k
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      have hmj : m j ≠ 0 := fun h => by simpa [h] using hm j
      refine eq_zero_of_hasDerivAt_smul (c := -(4 * m j)) (by simpa using hmj) (fun t => ?_)
        ⟨_, tendsto_pi_nhds.1 hx₀ j⟩ ⟨_, tendsto_pi_nhds.1 hx₁ j⟩ t
      refine (hv.hasDerivAt_form t j).congr_deriv ?_
      rw [Function.update_of_ne h, smul_eq_mul, neg_mul]
  obtain ⟨C, rfl⟩ : ∃ C : ℝ, x = fun t =>
      Pi.single k (C * (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2) := ⟨_, funext fun t => by
    rw [h5 t, h4 t, smul_eq_mul, mul_comm]⟩
  exact ⟨_, _, ρ, hv, rfl⟩

/-- **The reducible moduli space has dimension one** at the path. -/
theorem hasReducibleDimension_crossPath :
    HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (crossPath m k p) 1 := by
  have hF : IsCubePath ν β (fun t => Function.update m k (crossForm t)) (fun _ => 0) fun _ => p :=
    isCubePath_crossForm hm hp hs
  have hend {l : Filter ℝ} {P S c : ℝ} (hP : Tendsto flowUnstable l (𝓝 P))
      (hS : Tendsto flowStable l (𝓝 S)) (h : P * S = 0) (hc : Tendsto crossForm l (𝓝 c)) :
      HasOrbitEnd l (fun t => Function.update m k (crossForm t)) (fun _ => 0) (fun _ => p)
        (fun t => Pi.single k ((flowUnstable t * flowStable t) ^ 2)) (fun _ => 0) fun _ => 0 := by
    have h1 := (hP.mul hS).pow 2
    rw [h, zero_pow two_ne_zero] at h1
    refine ⟨_, 0, p, 0, tendsto_update m k hc, tendsto_const_nhds, tendsto_const_nhds, ?_,
      tendsto_const_nhds, by simpa using tendsto_const_nhds⟩
    simpa [Pi.single, Function.update_eq_self_iff] using tendsto_update 0 k h1
  refine ⟨fun _ t => cubeTangent (Pi.single k ((flowUnstable t * flowStable t) ^ 2)) 0 0,
    fun _ => ⟨fun t => rfl, isCubeVariation_crossForm.isDecaying hF
      (hend tendsto_flow_atBot.1 tendsto_flow_atBot.2 (by simp) tendsto_crossForm.1)
      (hend tendsto_flow_atTop.1 tendsto_flow_atTop.2 (by simp) tendsto_crossForm.2)⟩,
    fun w hw hd h0 => ?_⟩
  obtain ⟨C, c, ρ, -, h⟩ := exists_eq_cubeTangent_of_edge (τ := 0) (r := fun _ => 0) hm hp hs
    (by simpa only [add_zero]) (by simp only [add_zero]; exact hd)
    (by simp only [add_zero]; exact h0)
  simp only [add_zero] at h
  obtain rfl : ρ = fun _ => 0 := funext fun t => (congrArg (fun v => (v t).2.1) h).symm.trans (hw t)
  replace h := congrFun h
  refine ⟨fun _ => C, ⟨fun _ => -c, contMDiff_const, fun t => ?_⟩, ?_⟩
  · rw [h, crossPath, gaugeDirection_cubePoint, neg_neg, Fin.sum_univ_one]
    refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · simp [cubeTangent, ← Pi.single_smul]
    · simp [cubeTangent]
    · simp [cubeTangent]
  · rintro x ⟨f, hf, hx⟩
    funext i
    obtain rfl := Subsingleton.elim i 0
    have h5 (y : FlatTorus 3) : x 0 * (flowUnstable 0 * flowStable 0) ^ 2 +
        -2 * frameDeriv torusFrame k f y = C * (flowUnstable 0 * flowStable 0) ^ 2 := by
      have h6 := congrFun (congrFun (congrArg (fun v => v.1) ((hx 0).symm.trans (h 0))) y) k
      simpa [cubeTangent, gaugeDirection] using h6
    have h6 : frameDeriv torusFrame k f =
        fun _ => (x 0 - C) * (flowUnstable 0 * flowStable 0) ^ 2 / 2 := funext fun y => by
      linarith [h5 y]
    have h7 := integral_frameDeriv_eq_zero hf (i := k)
    rw [h6] at h7
    have h8 := pow_pos (mul_pos (flowUnstable_pos 0) (flowStable_pos 0)) 2
    simp only [integral_const, probReal_univ, one_smul, div_eq_zero_iff, mul_eq_zero, h8.ne',
      or_false, OfNat.ofNat_ne_zero] at h7
    exact sub_eq_zero.1 h7

end FurtherTheory.TorusCube
