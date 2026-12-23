/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Tube

/-!
# Retractions onto compact groups of matrices

A neighbourhood of a compact group of unitary matrices in the space of all matrices retracts onto
the group, along the translates of a complement of the Lie algebra.

## Main results

* `Supplements.exists_groupRetraction`: the retraction.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting Metric Module Set Topology
open scoped Matrix.Norms.L2Operator

namespace Supplements

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G]

/-- **A neighbourhood of a compact group retracts onto it**, along the translates of a complement of
the Lie algebra. -/
theorem exists_groupRetraction {W : Submodule ℝ (Matrix n n ℂ)}
    (hW : IsCompl (lieSubmodule G) W) :
    ∃ (N : Set (Matrix n n ℂ)) (r : C(N, G)), IsOpen N ∧
      (∀ g : G, ∃ h : toMatrix G g ∈ N, r ⟨_, h⟩ = g) ∧
      ∀ M : N, ∃ D ∈ W, (M : Matrix n n ℂ) = toMatrix G (r M) * (1 + D) := by
  let P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    (lieSubmodule G).subtype ∘ₗ (lieSubmodule G).projectionOnto W hW
  have hPi : ∀ A ∈ lieSubmodule G, P A = A := fun A hA => by
    simp [P, Submodule.projectionOnto_apply_left hW ⟨A, hA⟩]
  have hP0 : ∀ D ∈ W, P D = 0 := fun D hD => by
    simp [P, (Submodule.projectionOnto_apply_eq_zero_iff hW).2 hD]
  obtain ⟨ε, hε, htube⟩ := exists_tube (G := G)
    (norm_nonneg (LinearMap.toContinuousLinearMap P))
  replace htube := htube P hPi (LinearMap.toContinuousLinearMap P).le_opNorm
  let T : G × ball (0 : W) ε → Matrix n n ℂ := fun p =>
    toMatrix G p.1 * (1 + (p.2.1 : Matrix n n ℂ))
  have hTc : Continuous T := (continuous_toMatrix.comp continuous_fst).mul (continuous_const.add
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  have hTi : Function.Injective T := fun p q h => by
    have h1 := htube p.1 q.1 p.2.1 q.2.1 (hP0 _ p.2.1.2) (hP0 _ q.2.1.2)
      (mem_ball_zero_iff.1 p.2.2) (mem_ball_zero_iff.1 q.2.2) h
    exact Prod.ext h1.1 (Subtype.ext (Subtype.ext h1.2))
  have hTo : IsOpenMap T := by
    refine Brouwer.isOpenMap_of_continuous_of_injective (E := lieSubmodule G × W)
      (F := Matrix n n ℂ) ?_ continuous_id Function.injective_id (fun p => ?_)
      (fun q => ⟨OpenPartialHomeomorph.refl _, trivial⟩) hTc hTi
    · rw [finrank_prod]
      exact Submodule.finrank_add_eq_of_isCompl hW
    · obtain ⟨φ, hφ⟩ := exists_groupChart p.1
      have : Nonempty (ball (0 : W) ε) := ⟨p.2⟩
      exact ⟨φ.prod (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _),
        hφ, by simp⟩
  have hT : IsOpenEmbedding T := .of_continuous_injective_isOpenMap hTc hTi hTo
  let e : G × ball (0 : W) ε ≃ₜ range T := hT.toIsEmbedding.toHomeomorph
  have he : ∀ M : range T, T (e.symm M) = M := fun M =>
    congrArg Subtype.val (e.apply_symm_apply M)
  have h0 : (0 : W) ∈ ball (0 : W) ε := mem_ball_self hε
  refine ⟨range T, ⟨fun M => (e.symm M).1, by fun_prop⟩, hTo.isOpen_range, fun g => ?_, fun M =>
    ⟨_, (e.symm M).2.1.2, (he M).symm⟩⟩
  have hg : T (g, ⟨0, h0⟩) = toMatrix G g := by simp [T]
  refine ⟨⟨_, hg⟩, ?_⟩
  have h1 : e.symm ⟨toMatrix G g, _, hg⟩ = (g, ⟨0, h0⟩) := hTi ((he _).trans hg.symm)
  exact congrArg Prod.fst h1

end Supplements
