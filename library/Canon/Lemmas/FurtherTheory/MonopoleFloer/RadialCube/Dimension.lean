/-
The moduli space of an irreducible trajectory on the flat three-torus has dimension one.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Trajectories

/-!
# The irreducible trajectory is rigid

Along `radialPath` the linearised flow acts on the radial part by itself, and on the rest as at a
resting point of the flow with sixteen critical classes.  So the decaying solutions are the
translations in time, up to phases.

## Main results

* `RadialCube.hasDimension_radialPath`: **the dimension** is one.
* `RadialCube.rigidTrajectories_eq`: there is one rigid trajectory.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (equivalence_gauge const_mem_gaugeGroup setOf_eq_setOf_iff)
open FurtherTheory.TorusCube hiding exists_phase_of_isRepresentedBy exists_eq_of_isTrajectory

noncomputable section

namespace FurtherTheory.RadialCube

variable {β κ θ : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]}

/-- The linearised flow along the path splits. -/
private theorem linearisedFlow_radialPath (hθ : 0 < θ) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = -p) {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsTangentAlong (torusFrame (d := 3)) (radialPath θ m p) w) (t : ℝ) :
    linearisedFlow isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) (radialPath θ m p) w t =
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 β)
          (fun _ => cubePoint m 0 p) (fun t => ((w t).1, 0, (w t).2.2)) t +
        (0, deriv (fun t => (w t).2.1) t + (-1 + (β + 3 * κ * radius θ t ^ 2)) * (w t).2.1, 0) ∧
    (linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 β)
      (fun _ => cubePoint m 0 p) (fun t => ((w t).1, 0, (w t).2.2)) t).2.1 = 0 := by
  have hc := isConfiguration_cubePoint (m := m) (radius_pos hθ t).le hp
  have hc0 := isConfiguration_cubePoint (m := m) le_rfl hp
  have hv := hw.2 t
  have hv0 : IsTangent (torusFrame (d := 3)) (cubePoint m 0 p) ((w t).1, 0, (w t).2.2) := hv
  have h1 : turnedRate (fun _ : FlatTorus 3 => p) = -1 := by
    rw [turnedRate_const, hs, inner_neg_right, real_inner_self_eq_norm_sq, hp, one_pow]
  have h2 : turnedRateDeriv (fun _ => p) (w t).2.2 = 0 := by
    have h3 := hv.2
    rw [frameVolume_torusFrame_eq_haar] at h3
    have h4 := integral_inner (integrable_of_continuous_torus hv.1.2.continuous) p (𝕜 := ℝ)
    rw [turnedRateDeriv_const p hv.1.2, hs, inner_neg_right, real_inner_comm, ← h4]
    simpa [radialPath, cubePoint] using h3
  rw [linearisedFlow, linearisedFlow, radialPath, hessian_radialCube hc hv, hessian_cube hc hv,
    hessian_cube hc0 hv0]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), ?_⟩
  · simp [cubePoint, tangentTimeDeriv]
  · simp [cubePoint, tangentTimeDeriv, h1, h2]
    ring
  · simp [cubePoint, tangentTimeDeriv]
  · simp [tangentTimeDeriv, cubePoint]

variable (hθ : 0 < θ) (hm : ∀ k, m k ^ 2 = 1) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = -p)
include hθ hm hp hs

/-- The decaying solutions along the path are the translations and the constant gauge
transformations. -/
private theorem exists_eq_cubeTangent {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsDecaying isLocalFrameOn_torus (torusFrame 0) (radialPath θ m p) w)
    (h0 : linearisedFlow isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
      (radialPath θ m p) w = 0) :
    ∃ C c : ℝ, ∀ t, w t = cubeTangent 0 (C * deriv (radius θ) t) (c • (p * unitI)) := by
  have hs' : unitI * p * unitI = (-1 : ℝ) • p := hs.trans (neg_one_smul ℝ p).symm
  have h1 (t : ℝ) := linearisedFlow_radialPath (β := offset θ) (κ := coupling θ) hθ hp hs hw.1 t
  obtain ⟨⟨⟨hsm, hr⟩, ht⟩, hbot, htop⟩ := hw
  have hF : IsCubePath 0 (offset θ) (fun _ => m) (fun _ => 0) fun _ => p :=
    ⟨⟨contDiff_const, contDiff_const, contDiff_const⟩, fun _ => hp, fun _ => le_rfl,
      fun t k => (hasDerivAt_const t (m k)).congr_deriv (by simp [hm]),
      fun t => (hasDerivAt_const t 0).congr_deriv (by simp), fun t =>
        (hasDerivAt_const t p).congr_deriv (by
          rw [hs', real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
          simp)⟩
  -- the solution without its radial part
  have hend {l : Filter ℝ} [l.NeBot]
      (h : ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l (radialPath θ m p) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
          TendsToTangent (torusFrame (d := 3)) l w w₀) :
      ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l (fun _ => cubePoint m 0 p) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
          TendsToTangent (torusFrame (d := 3)) l (fun t => ((w t).1, 0, (w t).2.2)) w₀ := by
    obtain ⟨c, w₀, hc, ⟨f, hf, rfl⟩, h⟩ := h
    exact ⟨⟨c.form, 0, c.spinor⟩, _, ⟨hc.1, tendsto_const_nhds, hc.2.2⟩, ⟨f, hf, rfl⟩, h.1,
      tendsto_const_nhds, h.2.2⟩
  have h2 (t : ℝ) := (h1 t).1.symm.trans (congrFun h0 t)
  obtain ⟨x, ρ, n, hv, h3⟩ := exists_isCubeVariation hF
    (w := fun t => ((w t).1, 0, (w t).2.2)) ⟨⟨⟨hsm, contDiff_const⟩, ht⟩, hend hbot, hend htop⟩
    (funext fun t => Prod.ext (by simpa using congrArg (fun v => v.1) (h2 t)) (Prod.ext (h1 t).2
      (by simpa using congrArg (fun v => v.2.2) (h2 t))))
  have hlim {l : Filter ℝ} [l.NeBot]
      (h : ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l (radialPath θ m p) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
          TendsToTangent (torusFrame (d := 3)) l w w₀) :
      (∃ z, Tendsto x l (𝓝 z)) ∧ ∃ z, Tendsto n l (𝓝 z) := by
    obtain ⟨-, w₀, -, -, h4⟩ := hend h
    rw [h3] at h4
    exact ⟨⟨_, h4.1.tendsto 0⟩, _, h4.2.2.tendsto 0⟩
  obtain ⟨⟨x₀, hx₀⟩, hn₀⟩ := hlim hbot
  obtain ⟨⟨x₁, hx₁⟩, hn₁⟩ := hlim htop
  have h4 (t : ℝ) : x t = 0 := funext fun k => by
    have hk : m k ≠ 0 := fun h => by simpa [h] using hm k
    exact eq_zero_of_hasDerivAt_smul (c := -(4 * m k)) (by simpa using hk)
      (fun t => (hv.hasDerivAt_form t k).congr_deriv (neg_mul _ _).symm)
      ⟨_, tendsto_pi_nhds.1 hx₀ k⟩ ⟨_, tendsto_pi_nhds.1 hx₁ k⟩ t
  obtain ⟨c, h5⟩ := hv.exists_eq_smul_mul_unitI hp hs' hn₀ hn₁
  have h6 := exists_eq_smul_of_hasDerivAt (x := fun t => (w t).2.1)
    (f' := fun t => -(-1 + (offset θ + 3 * coupling θ * radius θ t ^ 2)))
    (fun t => (deriv_radius_pos hθ t).ne')
    (fun t => (hasDerivAt_deriv_radius hθ t).congr_deriv (neg_mul _ _).symm)
    fun t => (hr.differentiable (by simp) t).hasDerivAt.congr_deriv (by
      have h7 := congrArg (fun v => v.2.1) (h2 t)
      simp only [Prod.snd_add, Prod.fst_add, (h1 t).2, zero_add] at h7
      rw [smul_eq_mul, neg_mul]
      exact eq_neg_of_add_eq_zero_left h7)
  refine ⟨(deriv (radius θ) 0)⁻¹ * (w 0).2.1, c, fun t => ?_⟩
  have h7 := congrFun h3 t
  refine Prod.ext ((congrArg (fun v => v.1) h7).trans (by rw [h4]; rfl)) (Prod.ext ((h6 t).trans ?_)
    ((congrArg (fun v => v.2.2) h7).trans (by rw [h5]; rfl)))
  exact mul_comm _ _

/-- **The moduli space has dimension one** at the path. -/
theorem hasDimension_radialPath : HasDimension isLocalFrameOn_torus (torusFrame 0)
    (radialCube (offset θ) (coupling θ)) (radialPath θ m p) 1 := by
  obtain ⟨h0, h1⟩ := tendsto_radius hθ
  have hd : deriv (radius θ) = fun t =>
      -((-1 + offset θ + coupling θ * radius θ t ^ 2) * radius θ t) :=
    funext fun t => (hasDerivAt_radius hθ t).deriv
  have h2 : IsTangentAlong (torusFrame (d := 3)) (radialPath θ m p)
      fun t => cubeTangent 0 (deriv (radius θ) t) 0 :=
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, (contDiff_infty_iff_deriv.1 contDiff_radius).2⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp [cubeTangent]⟩⟩
  have hend {l : Filter ℝ} {R : ℝ} (h : Tendsto (radius θ) l (𝓝 R))
      (hR : (-1 + offset θ + coupling θ * R ^ 2) * R = 0) :
      ∃ c w₀, TendsToPoint (torusFrame (d := 3)) l (radialPath θ m p) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₀ ∧
          TendsToTangent (torusFrame (d := 3)) l (fun t => cubeTangent 0 (deriv (radius θ) t) 0)
            w₀ := by
    refine ⟨cubePoint m R p, cubeTangent 0 0 0,
      tendsToPoint_cubePoint tendsto_const_nhds h tendsto_const_nhds,
      ⟨fun _ => 0, contMDiff_const, by rw [gaugeDirection_cubePoint, neg_zero, zero_smul]⟩,
      tendsSmoothly_const_family (.of_forall fun t => rfl) tendsto_const_nhds, ?_,
      tendsSmoothly_const_family (.of_forall fun t => rfl) tendsto_const_nhds⟩
    have h3 := ((((h.pow 2).const_mul (coupling θ)).const_add (-1 + offset θ)).mul h).neg
    rw [hR, neg_zero] at h3
    rw [hd]
    exact h3
  refine ⟨fun _ t => cubeTangent 0 (deriv (radius θ) t) 0, fun _ => ⟨mem_univ _,
    ⟨h2, hend h0 (by simp), hend h1 ?_⟩, funext fun t => ?_⟩, fun w _ hw h => ?_⟩
  · rw [coupling_mul_finalRadius_sq hθ, offset]
    ring
  · have h3 := isConfiguration_cubePoint (m := m) (radius_pos hθ t).le hp
    rw [linearisedFlow, radialPath, hessian_radialCube h3 (h2.2 t), hessian_cube h3 (h2.2 t)]
    have h4 : turnedRateDeriv (fun _ => p) (fun _ => 0) = 0 := by
      simp [turnedRateDeriv_const p contMDiff_const]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · simp [tangentTimeDeriv, cubeTangent, formDriftDeriv, starCurvature_torus,
        frameDeriv_fun_const]
    · simp [tangentTimeDeriv, cubeTangent, cubePoint, turnedRate_const, h4, hs, hp,
        (hasDerivAt_deriv_radius hθ t).deriv]
      ring
    · simp [tangentTimeDeriv, cubeTangent, cubePoint, turnedDirac_const, h4]
  obtain ⟨C, c, h3⟩ := exists_eq_cubeTangent hθ hm hp hs hw h
  refine ⟨fun _ => C, ⟨fun _ => -c, contMDiff_const, fun t => ?_⟩, ?_⟩
  · rw [h3, radialPath, gaugeDirection_cubePoint, neg_neg, Fin.sum_univ_one]
    refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · simp [cubeTangent]
    · simp [cubeTangent]
    · simp [cubeTangent]
  · rintro x ⟨f, hf, hx⟩
    funext i
    obtain rfl := Subsingleton.elim i 0
    have h4 := congrArg (fun v => v.2.1) ((hx 0).symm.trans (h3 0))
    simpa [cubeTangent, gaugeDirection, (deriv_radius_pos hθ 0).ne'] using h4

/-- **There is one rigid trajectory** between the ends of the path. -/
theorem rigidTrajectories_eq (h1 : θ < 1)
    {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))}
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m (finalRadius θ) p)) :
    rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
        a b =
      {unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (radialPath θ m p)} := by
  refine Set.ext fun P => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, -, -, rfl⟩
    obtain ⟨τ, z, hz, rfl⟩ := exists_eq_of_isTrajectory hθ hp hs h1 ha hb hγ
    have h := setOf_eq_setOf_iff (equivalence_gauge (he := isLocalFrameOn_torus)
      (u := torusFrame (d := 3) 0) (torusFrame_ne_zero 0) ⊤) (a := radialPath θ m p)
      (b := fun t => radialPath θ m (p * phase z) (t + τ))
    simp only [AddSubgroup.mem_top, true_and] at h
    exact (h.2 ⟨τ, _, const_mem_gaugeGroup hz,
      funext fun t => (gauge_cubePoint _ _ _ _).symm⟩).symm
  · rintro rfl
    refine ⟨radialPath θ m p, isTrajectory_radialPath hθ hp hs hm ha hb, fun h => ?_,
      hasDimension_radialPath hθ hm hp hs, rfl⟩
    obtain ⟨g, hg, h2⟩ := h 1
    obtain ⟨-, -, -, -, h3, -⟩ := exists_phase_of_gauge hp hg h2
    exact (strictMono_of_deriv_pos (deriv_radius_pos hθ) zero_lt_one).ne' h3

end FurtherTheory.RadialCube
