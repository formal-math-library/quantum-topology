/-
Trajectories from unstable to stable classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Kinds
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.LiftedPaths
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Values

/-!
# Trajectories from unstable to stable classes

A trajectory from an unstable to a stable class may move in time and away from the boundary of the
blow-up.  So there are irreducible trajectories, and no rigid ones.

## Main results

* `TorusCube.exists_irreducible`: **irreducible trajectories**.
* `TorusCube.exists_irreducible_edge`: over an edge of the cube their dimension is two.
* `TorusCube.two_le_of_hasDimension`: the dimension is at least two.
* `TorusCube.rigidTrajectories_eq_empty`: there are **no rigid trajectories**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ}
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- The ends of a trajectory are critical points on the boundary. -/
private theorem HasCubeEnd.exists_rate (h0 : HasRates ν β) {l : Filter ℝ} {m : ℝ → Fin 3 → ℝ}
    {r : ℝ → ℝ} {p : ℝ → ℍ[ℝ]} (ha : HasCubeEnd l m r p a) : HasVertexEnd l m r p ∧
      ∃ (m₀ : Fin 3 → ℝ) (p₀ : ℍ[ℝ]), a.IsRepresentedBy _ _ _ (cubePoint m₀ 0 p₀) ∧
        Tendsto m l (𝓝 m₀) ∧ Tendsto p l (𝓝 p₀) ∧
        (a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
          ⟪p₀, unitI * p₀ * unitI⟫ + ν ⬝ᵥ m₀ + β < 0) ∧
        (a ∈ stableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
          0 < ⟪p₀, unitI * p₀ * unitI⟫ + ν ⬝ᵥ m₀ + β) := by
  obtain ⟨m₀, p₀, hc, hm, hr, hp⟩ := ha
  obtain ⟨hm₀, hn, s, -, hs⟩ := exists_eigenvalue h0 hc.1
  have hp₀ : unitI * p₀ * unitI = ⟪p₀, unitI * p₀ * unitI⟫ • p₀ := by
    rw [hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  exact ⟨⟨m₀, p₀, hm₀, hp₀, hm, hr, hp⟩, m₀, p₀, hc, hm, hp,
    (mem_unstableClasses_iff hn hp₀ hc h0).1, (mem_stableClasses_iff hn hp₀ hc h0).1⟩

/-- **Irreducible trajectories over an edge** along which the rate becomes positive: they have two
parameters. -/
theorem exists_irreducible_edge {m : Fin 3 → ℝ} {k : Fin 3} {p : ℍ[ℝ]} {s : ℝ}
    (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (Function.update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p))
    (h : s + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (h' : 0 < s + ν ⬝ᵥ Function.update m k 1 + β) : ∃ γ : ℝ → BlownUp (FlatTorus 3),
      IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ ∧
        (∀ t, 0 < (γ t).radius) ∧
          HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ 2 := by
  have hl : ⟪p, unitI * p * unitI⟫ = s := by
    rw [hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
  have h1 := tendsto_update m k tendsto_crossForm.1
  have h2 := tendsto_update m k tendsto_crossForm.2
  obtain ⟨R, hR0, hR, hRb, hRt⟩ := (isCubePath_crossForm hm hp hs).exists_pos h1 h2
    tendsto_const_nhds tendsto_const_nhds (by rwa [hl]) (by rwa [hl])
  refine ⟨_, hR.isTrajectory ⟨_, _, ha, h1, hRb, tendsto_const_nhds⟩
    ⟨_, _, hb, h2, hRt, tendsto_const_nhds⟩, hR0, ?_⟩
  have h3 := hasDimension_edge (τ := 0) hm hp hs (by simpa only [add_zero]) h h' (r := R)
  simpa only [add_zero] using h3

variable (h0 : HasRates ν β)
  (ha : a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β))
  (hb : b ∈ stableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β))
  {γ : ℝ → BlownUp (FlatTorus 3)}
  (hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
include h0 ha hb hγ

/-- **Irreducible trajectories** lead from an unstable to a stable class if any do. -/
theorem exists_irreducible : ∃ γ' : ℝ → BlownUp (FlatTorus 3),
    IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ' ∧
      ∀ t, 0 < (γ' t).radius := by
  obtain ⟨m, r, p, hF, h1, h2, rfl⟩ := exists_isCubePath_of_isTrajectory h0 hγ
  obtain ⟨-, m₀, p₀, hr, hm, hp, h3, -⟩ := h1.exists_rate h0
  obtain ⟨-, m₁, p₁, hr', hm', hp', -, h4⟩ := h2.exists_rate h0
  obtain ⟨R, hR0, hR, hRb, hRt⟩ := hF.exists_pos hm hm' hp hp' (h3 ha) (h4 hb)
  exact ⟨_, hR.isTrajectory ⟨m₀, p₀, hr, hm, hRb, hp⟩ ⟨m₁, p₁, hr', hm', hRt, hp'⟩, hR0⟩

/-- **From an unstable to a stable class** the dimension is at least two. -/
theorem two_le_of_hasDimension {n : ℕ}
    (h : HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ n) : 2 ≤ n := by
  obtain ⟨m, r, p, hF, h1, h2, rfl⟩ := exists_isCubePath_of_isTrajectory h0 hγ
  obtain ⟨h1, m₀, p₀, -, hm, hp, h3, -⟩ := h1.exists_rate h0
  obtain ⟨h2, m₁, p₁, -, hm', hp', -, h4⟩ := h2.exists_rate h0
  replace h3 := h3 ha
  replace h4 := h4 hb
  obtain ⟨R, hR0, hR, hRb, hRt⟩ := hF.exists_pos hm hm' hp hp' h3 h4
  obtain ⟨t, ht⟩ : ∃ t, deriv m t ≠ 0 ∨ deriv p t ≠ 0 := by
    by_contra! h
    have hm0 (t : ℝ) : m 0 = m t := is_const_of_deriv_eq_zero
      (hF.contDiff.1.differentiable (by simp)) (fun t => (h t).1) 0 t
    have hp0 (t : ℝ) : p 0 = p t := is_const_of_deriv_eq_zero
      (hF.contDiff.2.2.differentiable (by simp)) (fun t => (h t).2) 0 t
    rw [tendsto_nhds_unique hm (tendsto_const_nhds.congr hm0),
      tendsto_nhds_unique hp (tendsto_const_nhds.congr hp0)] at h3
    rw [tendsto_nhds_unique hm' (tendsto_const_nhds.congr hm0),
      tendsto_nhds_unique hp' (tendsto_const_nhds.congr hp0)] at h4
    exact lt_asymm h3 h4
  obtain ⟨hf, rfl⟩ := hasDimensionWithin_iff.1 h
  have h5 := finrank_span_eq_card (hF.linearIndependent ht (hR0 t).ne')
  rw [Fintype.card_fin] at h5
  exact h5.symm.trans_le (Submodule.finrank_mono (hF.span_le_solutionSpace hR h1 h2 hRb hRt))

omit hγ in
/-- **There are no rigid trajectories** from unstable to stable classes. -/
theorem rigidTrajectories_eq_empty :
    rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hγ, _, hd, _⟩ => by
    have := two_le_of_hasDimension h0 ha hb hγ hd
    omega

end FurtherTheory.TorusCube
