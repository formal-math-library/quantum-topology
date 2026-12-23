/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusThom

/-!
# Spinors of pairs of tuples of the Lie algebra

## Main results

* `LieStrata.nonempty_tupleSpinors`: a simply connected compact group has equivariant spinors on the
  pairs of tuples of its Lie algebra.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.Spinors Matrix Module NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LieStrata

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)]

/-- **Spinors of pairs of tuples of the Lie algebra.** -/
theorem nonempty_tupleSpinors (κ : Type*) [Fintype κ]
    (hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ))) :
    Nonempty (SpinorModule G ((κ → AdjointSpace G) × (κ → AdjointSpace G))
      fun v => ‖tupleEntries G κ v‖ ^ 2) := by
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : FiniteDimensional ℝ (MatrixConj G) :=
    inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : FiniteDimensional ℝ (AdjointSpace G) :=
    inferInstanceAs (FiniteDimensional ℝ (adjointSubspace G))
  obtain ⟨e, he⟩ := exists_coordinates (tupleEntries G κ) injective_tupleEntries
    (p := 2 * (Fintype.card κ * finrank ℝ (AdjointSpace G))) (by
      rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        two_mul])
  let out : AdjointSpace G →ₗ[ℝ] MatrixConj G := (adjointSubspace G).subtype
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective out
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  replace hπ : ∀ a, π a.out = a := LinearMap.congr_fun hπ
  have hout : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G), ∀ a : AdjointSpace G,
      (π (bracketOp X a.out)).out = bracketOp X a.out := fun X hX a =>
    congrArg AdjointSpace.out (hπ ⟨_, (mem_adjointSubspace_iff hcl).2
      (JonesRep.lieSet_bracket_mem hcl (fun _ ha _ hb => mul_mem ha hb) hX
        ((mem_adjointSubspace_iff hcl).1 a.2))⟩)
  let P : (κ → MatrixConj G) × (κ → MatrixConj G) →ₗ[ℝ]
      (κ → AdjointSpace G) × (κ → AdjointSpace G) :=
    (LinearMap.pi fun i => π ∘ₗ LinearMap.proj i).prodMap
      (LinearMap.pi fun i => π ∘ₗ LinearMap.proj i)
  let D : Matrix n n ℂ →ₗ[ℝ] ((κ → AdjointSpace G) × (κ → AdjointSpace G)) →ₗ[ℝ]
      (κ → AdjointSpace G) × (κ → AdjointSpace G) :=
    LinearMap.mk₂ ℝ (fun X v => P (fun i => bracketOp X (out (v.1 i)),
        fun i => bracketOp X (out (v.2 i))))
      (fun X Y v => by
        rw [← map_add]
        exact congrArg P (Prod.ext (funext fun i => by simp) (funext fun i => by simp)))
      (fun r X v => by
        rw [← map_smul]
        exact congrArg P (Prod.ext (funext fun i => by simp) (funext fun i => by simp)))
      (fun X v w => by
        rw [← map_add]
        exact congrArg P (Prod.ext (funext fun i => by simp) (funext fun i => by simp)))
      (fun r X v => by
        rw [← map_smul]
        exact congrArg P (Prod.ext (funext fun i => by simp) (funext fun i => by simp)))
  let f : (κ → Matrix n n ℂ) × (κ → Matrix n n ℂ) →ₗ[ℝ]
      (Fin (2 * (Fintype.card κ * finrank ℝ (AdjointSpace G))) → ℝ) := e.toLinearMap ∘ₗ P
  refine nonempty_spinorModule e (fun v => (he v).symm) (fun g v => ?_) D (fun X γ hγ v => ?_)
    fun X hX Y hY v => ?_
  · rw [norm_tupleEntries_smul]
  · refine ((LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_pi.2 fun i => hasDerivAt_conj hγ (v.1 i).out).prodMk
        (hasDerivAt_pi.2 fun i => hasDerivAt_conj hγ (v.2 i).out))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_)
    exact congrArg e (Prod.ext (funext fun i => (hπ _).symm) (funext fun i => (hπ _).symm))
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show π (bracketOp (X * Y - Y * X) (v.1 i).out) =
        π (bracketOp X (π (bracketOp Y (v.1 i).out)).out) -
          π (bracketOp Y (π (bracketOp X (v.1 i).out)).out)
      rw [hout Y hY, hout X hX, ← map_sub, bracketOp_bracket]
    · show π (bracketOp (X * Y - Y * X) (v.2 i).out) =
        π (bracketOp X (π (bracketOp Y (v.2 i).out)).out) -
          π (bracketOp Y (π (bracketOp X (v.2 i).out)).out)
      rw [hout Y hY, hout X hX, ← map_sub, bracketOp_bracket]

end LieStrata
