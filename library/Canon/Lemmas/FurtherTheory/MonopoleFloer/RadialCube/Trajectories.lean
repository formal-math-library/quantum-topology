/-
The trajectories from an unstable to an irreducible class on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.RadialPath
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Dimensions
import Canon.Lemmas.MonopoleFloer.CriticalKinds

/-!
# The trajectories into an irreducible class

Without its radius a trajectory is one of the flow with sixteen critical classes.  So it rests, and
the radius solves an ordinary differential equation.

## Main results

* `RadialCube.mem_unstableClasses_and_notMem_stableClasses`,
  `RadialCube.mem_irreducibleClasses_and_notMem_unstableClasses`: the kinds of the two classes.
* `RadialCube.exists_eq_of_isTrajectory`: the trajectories between the ends of `radialPath`.
* `RadialCube.isTrajectory_radialPath`: that path is one of them.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherTheory.TorusCube hiding exists_phase_of_isRepresentedBy exists_eq_of_isTrajectory

noncomputable section

namespace FurtherTheory.RadialCube

variable {β κ θ : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]}

/-- The constant data of a class are unique up to a phase. -/
theorem exists_phase_of_isRepresentedBy
    {a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)} {m' : Fin 3 → ℝ}
    {r r' : ℝ} {p' : ℍ[ℝ]} (hp : ‖p‖ = 1) (h : a.IsRepresentedBy _ _ _ (cubePoint m r p))
    (h' : a.IsRepresentedBy _ _ _ (cubePoint m' r' p')) :
    m' = m ∧ r' = r ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ p' = p * phase z := by
  obtain ⟨g, hg, h1⟩ := a.areGaugeEquivalent (torusFrame_ne_zero 0) h h'
  obtain ⟨z, hz, -, hm, hr, hp'⟩ := exists_phase_of_gauge hp hg h1
  exact ⟨hm, hr, z, hz, hp'⟩

/-- The rate at constant data. -/
theorem rate_radialCube {β κ s : ℝ} (m : Fin 3 → ℝ) (r : ℝ) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) :
    rate isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) (cubePoint m r p) =
      s + β + κ * r ^ 2 := by
  have h : ∫ z, ‖(cubePoint m r p).spinor z‖ ^ 2 ∂haar 3 = 1 := by simp [cubePoint, hp]
  rw [rate, spinorGradient_radialCube contMDiff_const, h]
  refine (rate_cubePoint hp hs).trans ?_
  rw [zero_dotProduct, add_zero, mul_one, add_assoc]
  rfl

variable (hθ : 0 < θ)
include hθ

/-- The final radius is positive. -/
theorem finalRadius_pos : 0 < finalRadius θ := Real.sqrt_pos.2 (by positivity)

/-- The radius has the limits zero and `finalRadius θ`. -/
theorem tendsto_radius :
    Tendsto (radius θ) atBot (𝓝 0) ∧ Tendsto (radius θ) atTop (𝓝 (finalRadius θ)) :=
  ⟨(isConverging_radialTime hθ).tendsto_atBot, (isConverging_radialTime hθ).tendsto_atTop⟩

/-- The radial term at the end of the trajectory. -/
theorem coupling_mul_finalRadius_sq : coupling θ * finalRadius θ ^ 2 = 2 * θ := by
  rw [finalRadius, Real.sq_sqrt (by positivity), coupling]
  field_simp
  ring

/-- **The radii that grow from zero to the final one** are translates of `radius θ`. -/
theorem exists_eq_radius {r : ℝ → ℝ} (h0 : ∀ t, 0 ≤ r t)
    (hr : ∀ t, HasDerivAt r (-((-1 + offset θ + coupling θ * r t ^ 2) * r t)) t)
    (hb : Tendsto r atBot (𝓝 0)) (ht : Tendsto r atTop (𝓝 (finalRadius θ))) :
    ∃ τ, ∀ t, r t = radius θ (t + τ) := by
  have hκ : 0 < coupling θ := by
    rw [coupling]
    positivity
  set v : ℝ → ℝ := fun t => coupling θ * r (θ⁻¹ * t) ^ 2 / θ - 1 with hv
  have dv (t : ℝ) : HasDerivAt v (-(2 * (v t ^ 2 - 1))) t := by
    refine ((((((hr (θ⁻¹ * t)).comp t ((hasDerivAt_id t).const_mul θ⁻¹)).fun_pow 2).const_mul
      (coupling θ)).div_const θ).sub_const 1).congr_deriv ?_
    simp only [hv, offset, Function.comp_apply]
    field_simp
    ring
  have h1 {l : Filter ℝ} {R : ℝ} (h : Tendsto r l (𝓝 R)) (hl : Tendsto (fun t => θ⁻¹ * t) l l) :
      Tendsto v l (𝓝 (coupling θ * R ^ 2 / θ - 1)) :=
    ((((h.comp hl).pow 2).const_mul _).div_const _).sub_const 1
  have h2 := h1 hb (tendsto_id.const_mul_atBot (inv_pos.2 hθ))
  have h3 := h1 ht (tendsto_id.const_mul_atTop (inv_pos.2 hθ))
  rw [coupling_mul_finalRadius_sq hθ, mul_div_cancel_right₀ _ hθ.ne'] at h3
  obtain ⟨-, -, τ, h4⟩ := (eq_const_or_eq_crossForm dv h2 h3).resolve_left fun h => by
    norm_num at h
  refine ⟨τ / θ, fun t => ?_⟩
  have h5 := h4 (θ * t)
  simp only [hv, inv_mul_cancel_left₀ hθ.ne'] at h5
  have h6 := coupling_mul_radius_sq hθ (t + τ / θ)
  rw [show θ * (t + τ / θ) = θ * t + τ by field_simp, ← h5] at h6
  refine (sq_eq_sq₀ (h0 t) (radius_pos hθ _).le).1 (mul_left_cancel₀ hκ.ne' ?_)
  rw [h6]
  field_simp
  ring

variable (hp : ‖p‖ = 1)
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))}
include hp

/-- The class of the end is irreducible. -/
theorem mem_irreducibleClasses_and_notMem_unstableClasses
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m (finalRadius θ) p)) :
    b ∈ irreducibleClasses isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) ∧
      b ∉ unstableClasses isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) := by
  refine ⟨⟨_, hb, finalRadius_pos hθ⟩, fun ⟨c, hc, h, _⟩ => (finalRadius_pos hθ).ne' ?_⟩
  obtain ⟨m', r, _, q, -, -, -, -, -, rfl⟩ := isCriticalPoint_radialCube_iff.1 hc.choose
  exact (exists_phase_of_isRepresentedBy hp hb hc).2.1.symm.trans h

variable (hs : unitI * p * unitI = -p)
include hs

/-- The class of the beginning is unstable. -/
theorem mem_unstableClasses_and_notMem_stableClasses
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p)) :
    a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)) ∧
      a ∉ stableClasses isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) := by
  have h (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (e : unitI * q * unitI = -q) :
      rate isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
        (cubePoint m 0 q) < 0 := by
    rw [rate_radialCube (s := -1) m 0 hq (e.trans (neg_one_smul ℝ q).symm), offset]
    linarith
  refine ⟨⟨_, ha, rfl, h p hp hs⟩, fun ⟨c, hc, h2, h3⟩ => ?_⟩
  obtain ⟨m', r, _, q, -, -, hq, -, -, rfl⟩ := isCriticalPoint_radialCube_iff.1 hc.choose
  obtain ⟨rfl, rfl, z, -, rfl⟩ := exists_phase_of_isRepresentedBy hp ha hc
  exact (h _ hq (by rw [unitI_mul_mul_phase, hs, neg_mul])).not_gt h3

/-- **The path is a trajectory.** -/
theorem isTrajectory_radialPath (hm : ∀ k, m k ^ 2 = 1)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m (finalRadius θ) p)) :
    IsTrajectory isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)) a b
      (radialPath θ m p) := by
  obtain ⟨h0, h1⟩ := tendsto_radius hθ
  refine ⟨⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_radius⟩,
    fun t => isConfiguration_cubePoint (radius_pos hθ t).le hp, fun t => ?_,
    ⟨_, ha, tendsToPoint_cubePoint tendsto_const_nhds h0 tendsto_const_nhds⟩,
    ⟨_, hb, tendsToPoint_cubePoint tendsto_const_nhds h1 tendsto_const_nhds⟩⟩
  have h2 : ⟪p, unitI * p * unitI⟫ = -1 := by
    rw [hs, inner_neg_right, real_inner_self_eq_norm_sq, hp, one_pow]
  rw [radialPath, blownGradient_radialCube_cubePoint m (radius θ t) hp, h2, hs]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (hasDerivAt_radius hθ t).deriv
    (funext fun y => ?_))
  · simp [tangentTimeDeriv, coordinates, radialPath, cubePoint, hm]
  · simp [tangentTimeDeriv, coordinates, radialPath, cubePoint]

/-- **The trajectories between the ends of the path** are its translates and their images under
phases. -/
theorem exists_eq_of_isTrajectory (h1 : θ < 1)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m (finalRadius θ) p)) {γ : ℝ → BlownUp (FlatTorus 3)}
    (h : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)) a b
      γ) : ∃ (τ : ℝ) (z : ℂ), ‖z‖ = 1 ∧ γ = fun t => radialPath θ m (p * phase z) (t + τ) := by
  have hs' : unitI * p * unitI = (-1 : ℝ) • p := hs.trans (neg_one_smul ℝ p).symm
  have hr0 : HasRates 0 (offset θ) := fun m s _ hs => by
    rw [zero_dotProduct, add_zero, offset]
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl <;> intro h <;> linarith
  have hm : ∀ k, m k ^ 2 = 1 := by
    obtain ⟨m', _, _, _, hm, -, -, -, -, h⟩ := isCriticalPoint_radialCube_iff.1 ha.choose
    obtain rfl : m = m' := congrFun (congrArg BlownUp.form h) 0
    exact hm
  obtain ⟨⟨hsm, hr⟩, hc, hflow, ⟨c₀, hc₀, ht₀⟩, c₁, hc₁, ht₁⟩ := h
  obtain ⟨m₀, r₀, _, p₀, -, -, hp₀, -, -, rfl⟩ := isCriticalPoint_radialCube_iff.1 hc₀.choose
  obtain ⟨m₁, r₁, _, p₁, -, -, hp₁, -, -, rfl⟩ := isCriticalPoint_radialCube_iff.1 hc₁.choose
  obtain ⟨rfl, rfl, z₀, hz₀, rfl⟩ := exists_phase_of_isRepresentedBy hp ha hc₀
  obtain ⟨rfl, rfl, z₁, hz₁, rfl⟩ := exists_phase_of_isRepresentedBy hp hb hc₁
  have hcr (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (e : unitI * q * unitI = (-1 : ℝ) • q) :=
    (isCriticalPoint_cube_iff hr0).2 ⟨m₁, -1, q, hm, hq, e, rfl⟩
  set a' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (offset θ)) :=
    Quot.mk _ ⟨cubePoint m₁ 0 p, hcr p hp hs'⟩
  have ha' : a'.IsRepresentedBy _ _ _ (cubePoint m₁ 0 p) := ⟨_, rfl⟩
  have e (z : ℂ) : unitI * (p * phase z) * unitI = (-1 : ℝ) • (p * phase z) := by
    rw [unitI_mul_mul_phase, hs', smul_mul_assoc]
  -- the trajectory without its radius
  have hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (offset θ)) a' a'
      fun t => ⟨(γ t).form, 0, (γ t).spinor⟩ := by
    refine ⟨⟨hsm, contDiff_const⟩, fun t => ⟨(hc t).1, le_rfl, (hc t).2.2⟩, fun t => ?_,
      ⟨_, isRepresentedBy_of_eigenvalue hr0 hp hp₀ hs' (e _) ha', ht₀.1, tendsto_const_nhds,
        ht₀.2.2⟩,
      ⟨_, isRepresentedBy_of_eigenvalue hr0 hp hp₁ hs' (e _) ha', ht₁.1, tendsto_const_nhds,
        ht₁.2.2⟩⟩
    have h2 : ∫ y, ‖(γ t).spinor y‖ ^ 2 ∂haar 3 = 1 := by
      rw [← (hc t).2.2, frameVolume_torusFrame_eq_haar]
    have h3 := hflow t
    rw [blownGradient_radialCube (hc t).1.2, blownGradient_cube (hc t).1.2 h2] at h3
    rw [blownGradient_cube (c := ⟨(γ t).form, 0, (γ t).spinor⟩) (hc t).1.2 h2]
    refine Prod.ext (congrArg (fun v => v.1) h3) (Prod.ext ?_ (congrArg (fun v => v.2.2) h3))
    simp [tangentTimeDeriv, coordinates]
  obtain ⟨m', p', z, _, -, h2, hz, -, h3, h4⟩ :=
    TorusCube.exists_eq_of_isTrajectory hr0 hp hp hs' hs' ha' ha' hγ fun _ => rfl
  have h5 (t : ℝ) : γ t = cubePoint m₁ (γ t).radius (p * phase z) := by
    have h6 := congrFun h2 t
    refine BlownUp.ext ((congrArg BlownUp.form h6).trans (funext fun _ => funext fun k => ?_)) rfl
      ((congrArg BlownUp.spinor h6).trans (funext fun _ => ?_))
    · exact ((h3 k).resolve_right fun h => by linarith [h.1, h.2.1]).2 t
    · exact (h4.resolve_right fun h => by norm_num at h).2 t
  have hpz : ‖p * phase z‖ = 1 := by rw [norm_mul, hp, norm_phase, hz, one_mul]
  obtain ⟨τ, h6⟩ := exists_eq_radius hθ (r := fun t => (γ t).radius) (fun t => (hc t).2.1)
    (fun t => (hr.differentiable (by simp) t).hasDerivAt.congr_deriv (by
      have h6 := congrArg (fun v => v.2.1) (hflow t)
      rw [h5 t, blownGradient_radialCube_cubePoint _ _ hpz, e, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hpz] at h6
      exact h6.trans (by simp))) ht₀.2.1 ht₁.2.1
  exact ⟨τ, z, hz, funext fun t => (h5 t).trans (congrArg (cubePoint m₁ · _) (h6 t))⟩

end FurtherTheory.RadialCube
