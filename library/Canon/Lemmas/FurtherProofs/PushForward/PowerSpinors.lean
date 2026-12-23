/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.Orientations
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# Spinors of the Lie algebras of several circles

## Main results

* `FurtherProofs.PushForward.nonempty_powerSpinors`: the powers of a simply connected compact
  group have equivariant spinors on their Lie algebras, suspended by the dimension.
-/

open Module NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting QuantisationTheory.SurfaceCorrespondence

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {d k : ℕ}

/-- The Lie algebras of several circles in a complex Euclidean space. -/
def powerEntries : (Fin k → ThomSpace G d) →ₗ[ℝ]
    EuclideanSpace ℂ ((Fin k × n × n) ⊕ Fin k × Fin d) where
  toFun v := WithLp.toLp 2 (Sum.elim (fun x => (v x.1).1.out.out x.2.1 x.2.2)
    fun x => ((WithTrivialAction.out (v x.1).2 x.2 : ℝ) : ℂ))
  map_add' v w := PiLp.ext fun x => by
    rcases x with x | x
    exacts [rfl, Complex.ofReal_add _ _]
  map_smul' c v := PiLp.ext fun x => by
    rcases x with x | x
    · rfl
    · exact (Complex.ofReal_mul c (WithTrivialAction.out (v x.1).2 x.2)).trans
        Complex.real_smul.symm

variable [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)]

/-- The Lie algebras of several circles have spinors when `dim G + d` is even. -/
theorem nonempty_spinorModule_power (hd : Even (finrank ℝ (AdjointSpace G) + d)) :
    Nonempty (SpinorModule (Fin k → G) (Fin k → ThomSpace G d) powerForm) := by
  obtain ⟨π, hπ⟩ := exists_adjointBracket (G := G)
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup ↥(adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ ↥(adjointSubspace G))
  have : IsTopologicalAddGroup (ThomSpace G d) :=
    inferInstanceAs (IsTopologicalAddGroup (AdjointSpace G × EuclideanSpace ℝ (Fin d)))
  have : ContinuousSMul ℝ (ThomSpace G d) :=
    inferInstanceAs (ContinuousSMul ℝ (AdjointSpace G × EuclideanSpace ℝ (Fin d)))
  let D : (Fin k → Matrix n n ℂ) →ₗ[ℝ] (Fin k → ThomSpace G d) →ₗ[ℝ] Fin k → ThomSpace G d :=
    LinearMap.mk₂ ℝ
      (fun X v i => (π (KTheory.Spinors.bracketOp (X i) (v i).1.out), WithTrivialAction.mk 0))
      (fun X Y v => funext fun i => Prod.ext (by simp [map_add])
        (add_zero (0 : EuclideanSpace ℝ (Fin d))).symm)
      (fun r X v => funext fun i => Prod.ext (by simp [map_smul]) (smul_zero r).symm)
      (fun X v w => funext fun i => Prod.ext
        ((congrArg π (map_add (KTheory.Spinors.bracketOp (X i)) (v i).1.out (w i).1.out)).trans
          (map_add π _ _)) (add_zero (0 : EuclideanSpace ℝ (Fin d))).symm)
      fun r X v => funext fun i => Prod.ext
        ((congrArg π (map_smul (KTheory.Spinors.bracketOp (X i)) r (v i).1.out)).trans
          (map_smul π r _)) (smul_zero r).symm
  refine nonempty_spinorModule_of_embedding (powerEntries (G := G)) (fun v w h => ?_)
    (fun v => ?_) ?_ (fun u v => ?_) D (fun X hX γ hγ v j => ?_) fun X Y hX hY v => ?_
  · refine funext fun i => Prod.ext (Subtype.ext (Matrix.ext fun a b => ?_)) (PiLp.ext fun l => ?_)
    · exact congrFun (congrArg WithLp.ofLp h) (.inl (i, a, b))
    · exact Complex.ofReal_injective (congrFun (congrArg WithLp.ofLp h) (.inr (i, l)))
  · rw [powerForm, PiLp.norm_sq_eq_of_L2]
    simp only [powerEntries, thomForm, Fintype.sum_sum_type, Fintype.sum_prod_type,
      EuclideanSpace.norm_sq_eq, MatrixConj.form, Complex.normSq_eq_norm_sq, LinearMap.coe_mk,
      AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Complex.norm_real, Finset.sum_add_distrib]
  · have : FiniteDimensional ℝ (ThomSpace G d) :=
      inferInstanceAs (FiniteDimensional ℝ (AdjointSpace G × EuclideanSpace ℝ (Fin d)))
    have h : finrank ℝ (ThomSpace G d) = finrank ℝ (AdjointSpace G) + d := by
      refine (Module.finrank_prod (M := AdjointSpace G) (M' := EuclideanSpace ℝ (Fin d))).trans ?_
      rw [finrank_euclideanSpace_fin]
    rw [Module.finrank_pi_fintype, Finset.sum_const, h, smul_eq_mul]
    exact hd.mul_left _
  · refine Finset.sum_congr rfl fun i _ => congrArg (· + _) ?_
    exact KTheory.Spinors.form_smul (u i) (v i).1.out
  · rcases j with ⟨i, a, b⟩ | ⟨i, l⟩
    · show HasDerivAt _ ((π (KTheory.Spinors.bracketOp (X i) (v i).1.out)).out.out a b) 0
      rw [hπ _ (hX i)]
      exact hasDerivAt_mul_entry (fun t => hγ t i) (fun t => hγ t i) (v i).1.out.out a b
    · show HasDerivAt (fun _ : ℝ => ((WithTrivialAction.out (v i).2 l : ℝ) : ℂ)) ((0 : ℝ) : ℂ) 0
      rw [Complex.ofReal_zero]
      exact hasDerivAt_const _ _
  · refine funext fun i => Prod.ext ?_ (sub_zero (0 : EuclideanSpace ℝ (Fin d))).symm
    show π (KTheory.Spinors.bracketOp (X i * Y i - Y i * X i) (v i).1.out) =
      π (KTheory.Spinors.bracketOp (X i) (π (KTheory.Spinors.bracketOp (Y i) (v i).1.out)).out) -
        π (KTheory.Spinors.bracketOp (Y i) (π (KTheory.Spinors.bracketOp (X i) (v i).1.out)).out)
    rw [hπ _ (hY i), hπ _ (hX i), KTheory.Spinors.bracketOp_bracket, map_sub]

omit [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)] in
/-- Spinors on the powers of a simply connected compact group. -/
theorem nonempty_powerSpinors (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type)
    [LieRing L] [LieAlgebra ℂ L] (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (k : ℕ) :
    Nonempty (SpinorModule (Fin k → G) (Fin k → ThomSpace G (finrank ℂ L)) powerForm) := by
  have := hG.simplyConnectedSpace
  exact nonempty_spinorModule_power
    ⟨finrank ℂ L, by rw [KTheory.Spinors.finrank_adjointSubspace hG]⟩

end FurtherProofs.PushForward
