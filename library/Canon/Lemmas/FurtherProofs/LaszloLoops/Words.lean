/-
Words of root loops acting on the vacuum module.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.FurtherProofs.LaszloLoops.LoopOperator
import Canon.Lemmas.FurtherProofs.LaszloLoops.TensorExp
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Words of root loops

A word of root loops, with Laurent series for coefficients, gives a matrix of determinant one over
the Laurent series, the product of the transvections, and an automorphism of the vacuum module of
each level, the product of the exponentials, which lies over this matrix.

## Main definitions

* `LaszloLoops.SeriesFactor`, `LaszloLoops.seriesMatrix`: words and their matrices.
* `LaszloLoops.monomialFactor`: the factors with monomials for coefficients.
* `LaszloLoops.seriesOperator`: their action on the vacuum module.

## Main results

* `LaszloLoops.isLoopOperator_seriesOperator`: the action lies over the matrix.
* `LaszloLoops.loopOrbitVector_eq`: the orbit vectors of the words of monomial loops.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear QuantumRep.SUn

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

/-- One factor `1 + f Eᵢⱼ`, `i ≠ j`, with a Laurent series `f`. -/
abbrev SeriesFactor (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 ≠ p.2} × LaurentSeries ℂ

variable {N : ℕ}

/-- The matrix over the Laurent series of a word of root loops. -/
def seriesMatrix (w : List (SeriesFactor N)) :
    Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ) :=
  (w.map fun f => Matrix.SpecialLinearGroup.transvection f.1.2 f.2).prod

/-- The factor of a monomial loop. -/
def monomialFactor (f : RootFactor N) : SeriesFactor N :=
  (f.1, HahnSeries.single f.2.1 f.2.2)

variable (hN : 2 ≤ N) (K : ℕ)

/-- The loops of a root matrix act locally nilpotently on the vacuum module. -/
theorem exists_vacuumRep_pow_eq_zero {i j : Fin N} (hij : i ≠ j) (f : LaurentSeries ℂ)
    (u : vacuumModule hN K) :
    ∃ n, ((vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ single i j hij (1 : ℂ))) ^ n) u = 0 :=
  exists_pow_loop_apply_eq_zero _ (isSmoothModule_slRep hN _)
    ((LieSubalgebra.matrixTraceForm_apply _ _ _).trans (by
      rw [val_single, Matrix.single_mul_single_of_ne (h := hij.symm), Matrix.trace_zero]))
    (slRep_rootLoop_pow_apply_eq_zero hN _ i j hij) f u

/-- The product of the exponentials of the root loops of a word, on the vacuum module. -/
def seriesOperator : List (SeriesFactor N) → vacuumModule hN K ≃ₗ[ℂ] vacuumModule hN K
  | [] => LinearEquiv.refl ℂ _
  | f :: w => (seriesOperator w).trans
    (Module.End.locExpEquiv _ (exists_vacuumRep_pow_eq_zero hN K f.1.2 f.2))

/-- **The action of a word lies over its matrix.** -/
theorem isLoopOperator_seriesOperator [NeZero N] (w : List (SeriesFactor N)) :
    IsLoopOperator (vacuumRep hN K) (seriesMatrix w) (seriesOperator hN K w) := by
  induction w with
  | nil => exact isLoopOperator_one
  | cons f w ih =>
    rw [seriesMatrix, List.map_cons, List.prod_cons]
    exact (isLoopOperator_transvection f.1.2 f.2
      (exists_vacuumRep_pow_eq_zero hN K f.1.2 f.2)).mul ih

/-- **The orbit vectors of words of monomial loops**, through the action of words. -/
theorem loopOrbitVector_eq (w : List (RootFactor N)) :
    loopOrbitVector hN K w =
      seriesOperator hN K (w.map monomialFactor) (slHighestVector hN (vacuumWeight hN K)) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [List.map_cons, seriesOperator, LinearEquiv.trans_apply, ← ih, loopOrbitVector]
    refine LinearMap.congr_fun (locExp_congr ?_ _ (exists_vacuumRep_pow_eq_zero hN K
      (monomialFactor f).1.2 (monomialFactor f).2)) _
    have h : (monomialFactor f).2 = f.2.2 • HahnSeries.single f.2.1 (1 : ℂ) := by
      ext n
      rw [monomialFactor, HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
      simp
    rw [h, ← TensorProduct.smul_tmul', map_smul, map_smul]
    rfl

end LaszloLoops
