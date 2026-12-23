/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Circle
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Discrete faithful homomorphisms from test arcs

If only the identity keeps each of finitely many points of the circle in an open arc around it,
then the homomorphism is injective with discrete image.

## Main results

* `eventually_smul_quarterPoint_mem`: an element near the identity keeps a point in an open arc
  around it.
* `isDiscreteFaithful_of_forall_mem`: the criterion.
-/

open Filter Matrix FockGoncharov Set Topology GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {n : ℕ}

/-- An element near the identity moves a point of the circle by a small angle. -/
theorem eventually_smul_circlePoint_eq (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in 𝓝 (1 : SL(2, ℝ)), ∃ φ, |φ| < ε ∧ M • circlePoint θ = circlePoint (θ + φ) := by
  set K : SL(2, ℝ) → SL(2, ℝ) := fun M => planeRotation θ * M * planeRotation (-θ) with hK
  have hKc : Continuous K := by fun_prop
  have hK1 : K 1 = 1 := by simp [K, ← planeRotation_add, planeRotation_zero]
  have hent : ∀ i j, Tendsto (fun M => (K M : Matrix (Fin 2) (Fin 2) ℝ) i j) (𝓝 1)
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)) := fun i j => by
    have h : Continuous fun M => (K M : Matrix (Fin 2) (Fin 2) ℝ) i j :=
      (continuous_subtype_val.comp hKc).matrix_elem i j
    simpa [hK1] using h.tendsto 1
  have hφ : Tendsto (fun M => Real.arctan
      ((K M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (K M : Matrix (Fin 2) (Fin 2) ℝ) 1 1))
      (𝓝 1) (𝓝 0) := by
    have h := (Real.continuous_arctan.tendsto _).comp ((hent 0 1).div (hent 1 1) (by simp))
    simpa [Function.comp_def] using h
  filter_upwards [hφ.eventually (Metric.ball_mem_nhds 0 hε),
    (hent 1 1).eventually_ne (show (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 by simp)] with M hM hne
  set φ := Real.arctan
    ((K M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (K M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) with hφdef
  refine ⟨φ, by simpa using hM, ?_⟩
  have hcos : Real.cos φ ≠ 0 := (Real.cos_arctan_pos _).ne'
  have hK0 : K M • circlePoint 0 = circlePoint φ := by
    refine smul_circlePoint_eq ((K M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / Real.cos φ) ?_
    have ht : Real.sin φ / Real.cos φ =
        (K M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (K M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      rw [← Real.tan_eq_sin_div_cos, hφdef, Real.tan_arctan]
    rw [div_eq_div_iff hcos hne] at ht
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_mul_eq_mul_div,
        eq_div_iff hcos] using by linear_combination -ht
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_mul_cancel₀ _ hcos]
  have h := congrArg (planeRotation (-θ) • ·) hK0
  simp only [hK, ← mul_smul, ← mul_assoc, ← planeRotation_add, neg_add_cancel, planeRotation_zero,
    one_mul, planeRotation_smul_circlePoint, sub_neg_eq_add] at h
  rwa [mul_smul, planeRotation_smul_circlePoint, sub_neg_eq_add, zero_add, add_comm] at h

/-- An element of `PSL₂(ℝ)` near the identity keeps a point in an open arc around it. -/
theorem eventually_smul_quarterPoint_mem [NeZero n] {t a b : ℝ} (ht : t ∈ Ioo a b) :
    ∀ᶠ g in 𝓝 (1 : PSL(2, ℝ)), g • quarterPoint n t ∈ openArc n a b := by
  have hε : 0 < min (t - a) (b - t) * step n :=
    mul_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)) step_pos
  rw [← QuotientGroup.mk_one, QuotientGroup.nhds_eq, eventually_map]
  filter_upwards [eventually_smul_circlePoint_eq (t * step n) hε] with M hM
  obtain ⟨φ, hφ, hM⟩ := hM
  have h : |φ / step n| < min (t - a) (b - t) := by
    rwa [abs_div, abs_of_pos step_pos, div_lt_iff₀ step_pos]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  refine ⟨t + φ / step n, ⟨by linarith [min_le_left (t - a) (b - t)],
    by linarith [min_le_right (t - a) (b - t)]⟩, ?_⟩
  rw [quarterPoint, add_mul, div_mul_cancel₀ _ step_pos.ne', ← hM]
  rfl

/-- If only the identity keeps finitely many points in open arcs around them, the homomorphism is
discrete and faithful. -/
theorem isDiscreteFaithful_of_forall_mem [NeZero n] {Γ ι : Type*} [Group Γ] [Finite ι]
    (ψ : Γ →* PSL(2, ℝ)) (t a b : ι → ℝ) (ht : ∀ i, t i ∈ Ioo (a i) (b i))
    (h : ∀ γ, (∀ i, ψ γ • quarterPoint n (t i) ∈ openArc n (a i) (b i)) → γ = 1) :
    IsDiscreteFaithful ψ := by
  have hone : ∀ i, quarterPoint n (t i) ∈ openArc n (a i) (b i) := fun i => ⟨t i, ht i, rfl⟩
  refine ⟨(injective_iff_map_eq_one ψ).2 fun γ hγ => h γ fun i => by
      rw [hγ, one_smul]
      exact hone i,
    discreteTopology_of_isOpen_singleton_one ?_⟩
  obtain ⟨U, hU, hUo, hU1⟩ := eventually_nhds_iff.1
    (eventually_all.2 fun i => eventually_smul_quarterPoint_mem (n := n) (ht i))
  rw [isOpen_induced_iff]
  refine ⟨U, hUo, Set.ext fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := g.2
    have : γ = 1 := h γ fun i => hγ ▸ hU _ hg i
    exact Subtype.ext (by rw [← hγ, this, map_one, OneMemClass.coe_one])
  · rintro rfl
    exact hU1

end GarsideBaxter.HigherTeichmuller
