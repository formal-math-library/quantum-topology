/-
The rigid reducible trajectories between the sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.MovingPaths
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Orbits

/-!
# The rigid reducible trajectories

A rigid reducible trajectory changes the sign of one component of the one-form.

## Main results

* `TorusCube.exists_eq_of_isTrajectory`: the reducible trajectories.
* `TorusCube.exists_eq_crossPath_of_isTrajectory`: those along an edge of the cube.
* `TorusCube.rigidReducibleTrajectories_crossPath`: the rigid reducible trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (equivalence_gauge setOf_eq_setOf_iff const_mem_gaugeGroup)

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ}
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- **The reducible trajectories** in terms of representatives of their ends. -/
theorem exists_eq_of_isTrajectory (h0 : HasRates ν β) {m₀ m₁ : Fin 3 → ℝ} {s₀ s₁ : ℝ}
    {p₀ p₁ : ℍ[ℝ]} (n0 : ‖p₀‖ = 1) (n1 : ‖p₁‖ = 1) (e0 : unitI * p₀ * unitI = s₀ • p₀)
    (e1 : unitI * p₁ * unitI = s₁ • p₁) (ha : a.IsRepresentedBy _ _ _ (cubePoint m₀ 0 p₀))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m₁ 0 p₁)) {γ : ℝ → BlownUp (FlatTorus 3)}
    (h : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
    (hr : ∀ t, (γ t).radius = 0) :
    ∃ (m : ℝ → Fin 3 → ℝ) (p : ℝ → ℍ[ℝ]) (z₀ z₁ : ℂ), IsCubePath ν β m (fun _ => 0) p ∧
      (γ = fun t => cubePoint (m t) 0 (p t)) ∧ ‖z₀‖ = 1 ∧ ‖z₁‖ = 1 ∧
      (∀ k, (m₁ k = m₀ k ∧ ∀ t, m t k = m₀ k) ∨
        m₀ k = -1 ∧ m₁ k = 1 ∧ ∃ τ, ∀ t, m t k = crossForm (t + τ)) ∧
      ((s₁ = s₀ ∧ ∀ t, p t = p₀ * phase z₀) ∨ s₀ = 1 ∧ s₁ = -1 ∧ ∃ τ, ∀ t, p t =
        flowStable (t + τ) • (p₀ * phase z₀) + flowUnstable (t + τ) • (p₁ * phase z₁)) := by
  obtain ⟨m, r, p, hp, ⟨m₀', p₀', ha', hm0, -, hp0⟩, ⟨m₁', p₁', hb', hm1, -, hp1⟩, rfl⟩ :=
    exists_isCubePath_of_isTrajectory h0 h
  obtain rfl : r = fun _ => 0 := funext hr
  obtain ⟨rfl, z₀, hz₀, rfl⟩ := exists_phase_of_isRepresentedBy n0 ha ha'
  obtain ⟨rfl, z₁, hz₁, rfl⟩ := exists_phase_of_isRepresentedBy n1 hb hb'
  refine ⟨m, p, z₀, z₁, hp, rfl, hz₀, hz₁, fun k => eq_const_or_eq_crossForm
    (fun t => hp.hasDerivAt_form t k) (tendsto_pi_nhds.1 hm0 k) (tendsto_pi_nhds.1 hm1 k),
    eq_const_or_eq_flow hp.norm_eq_one hp.hasDerivAt_spinor hp0 hp1 ?_ ?_⟩
  · rw [unitI_mul_mul_phase, e0, smul_mul_assoc]
  · rw [unitI_mul_mul_phase, e1, smul_mul_assoc]

variable {m : Fin 3 → ℝ} {k : Fin 3} {p : ℍ[ℝ]} {s : ℝ} (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p)

include hp hs in
/-- **All reducible trajectories** along an edge of the cube are the translates of one path, with the
spinor turned by a phase. -/
theorem exists_eq_crossPath_of_isTrajectory (h0 : HasRates ν β)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (Function.update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p))
    {γ : ℝ → BlownUp (FlatTorus 3)}
    (hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
    (hr : ∀ t, (γ t).radius = 0) :
    ∃ (τ : ℝ) (z : ℂ), ‖z‖ = 1 ∧ γ = fun t => crossPath m k (p * phase z) (t + τ) := by
  obtain ⟨x, q, z₀, z₁, -, rfl, hz₀, -, hx, hq⟩ :=
    exists_eq_of_isTrajectory h0 hp hp hs hs ha hb hγ hr
  obtain ⟨-, -, τ, hk⟩ := (hx k).resolve_left fun h => by norm_num at h
  obtain ⟨-, hq⟩ := hq.resolve_right fun h => by linarith [h.1, h.2.1]
  refine ⟨τ, z₀, hz₀, funext fun t => ?_⟩
  rw [crossPath, hq]
  refine congrArg (cubePoint · 0 _) (funext fun j => ?_)
  by_cases h : j = k
  · rw [h, hk, Function.update_self]
  · have h1 := hx j
    simp only [Function.update_of_ne h] at h1 ⊢
    exact (h1.resolve_right fun h => by linarith [h.1, h.2.1]).2 t

include hm hp hs in
/-- **The rigid reducible trajectories** along an edge of the cube are the translates of one
path. -/
theorem rigidReducibleTrajectories_crossPath (h0 : HasRates ν β)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (Function.update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p)) :
    rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b =
      {unparametrisedOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (crossPath m k p)} := by
  refine Set.ext fun P => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, -, hr, -, rfl⟩
    obtain ⟨τ, z, hz, rfl⟩ := exists_eq_crossPath_of_isTrajectory hp hs h0 ha hb hγ hr
    have h := setOf_eq_setOf_iff (equivalence_gauge (he := isLocalFrameOn_torus)
      (u := torusFrame (d := 3) 0) (torusFrame_ne_zero 0) ⊤) (a := crossPath m k p)
      (b := fun t => crossPath m k (p * phase z) (t + τ))
    simp only [AddSubgroup.mem_top, true_and] at h
    exact (h.2 ⟨τ, _, const_mem_gaugeGroup hz, funext fun t => by
      simp only [crossPath, gauge_cubePoint]⟩).symm
  · rintro rfl
    exact ⟨crossPath m k p, isTrajectory_crossPath hm hp hs ha hb, not_gauge_crossPath hp,
      fun t => rfl, hasReducibleDimension_crossPath hm hp hs, rfl⟩

end FurtherTheory.TorusCube
