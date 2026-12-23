/-
A weight space inside a module, in bases.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Numeric

/-!
# Weight spaces inside the module, in bases

An operator of weight zero on a type 1 module `W` and its block on a weight space are intertwined
by the matrix of the inclusion, which stays injective over every field.  So an eigenvector of the
blocks is an eigenvector of the matrices on `W`, for instance of the transfer matrices at a point of
the torus.

## Main declarations

* `GarsideBaxter.Transfer.weightInclusion`, `mulVec_map_weightInclusion_injective`.
* `GarsideBaxter.Transfer.toMatrix_mul_weightInclusion`.
* `GarsideBaxter.Transfer.map_coefficientMatrix_eq_sum`.
-/

open Module Matrix QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {W : TypeOneModule C q} {z : I → ℤ} {N n : Type*} [Fintype N] [DecidableEq N] [Fintype n]
  [DecidableEq n] (b : Basis N ℂ W) (bz : Basis n ℂ (QuantumAffine.weightSpace C q W z))

/-- The matrix of the inclusion of a weight space. -/
noncomputable def weightInclusion : Matrix N n ℂ :=
  LinearMap.toMatrix bz b (QuantumAffine.weightSpace C q W z).subtype

omit [Fintype I] [DecidableEq I] in
/-- The inclusion has a left inverse. -/
theorem exists_mul_weightInclusion_eq_one (hq : ¬ IsOfFinOrder q) :
    ∃ L : Matrix n N ℂ, L * weightInclusion b bz = 1 := by
  refine ⟨LinearMap.toMatrix b bz (componentProjection (QuantumAffine.weightSpace C q W) z), ?_⟩
  rw [weightInclusion, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id bz]
  congr 1
  exact LinearMap.ext fun w => Subtype.ext (componentProjection_apply_of_mem
    (QuantumAffine.iSupIndep_weightSpace (Borel.not_isOfFinOrder_qPow hq)) W.typeOne.2 w.2)

omit [Fintype I] [DecidableEq I] in
/-- The inclusion stays injective over a ring receiving `ℂ`. -/
theorem mulVec_map_weightInclusion_injective (hq : ¬ IsOfFinOrder q) {F : Type*} [CommRing F]
    (g : ℂ →+* F) : Function.Injective ((weightInclusion b bz).map g).mulVec := by
  obtain ⟨L, hL⟩ := exists_mul_weightInclusion_eq_one b bz hq
  refine Function.LeftInverse.injective (g := (L.map g).mulVec) fun w => ?_
  rw [mulVec_mulVec, ← Matrix.map_mul, hL, Matrix.map_one _ (map_zero g) (map_one g), one_mulVec]

omit [Fintype I] [DecidableEq I] in
/-- An operator of weight zero and its block are intertwined by the inclusion. -/
theorem toMatrix_mul_weightInclusion (hq : ¬ IsOfFinOrder q) {T : End ℂ W}
    (hT : ∀ w ∈ QuantumAffine.weightSpace C q W z, T w ∈ QuantumAffine.weightSpace C q W z) :
    LinearMap.toMatrix b b T * weightInclusion b bz =
      weightInclusion b bz * LinearMap.toMatrix bz bz (weightBlock W z T) := by
  rw [weightInclusion, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1
  exact LinearMap.ext fun w => (coe_weightBlock_apply hq hT w).symm

variable {Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)} {h : ℂ}

/-- The matrix of Laurent polynomials at a point of the torus over any algebra. -/
theorem map_coefficientMatrix_eq_sum (hq : ¬ IsOfFinOrder q) {F : Type*} [CommRing F]
    [Algebra ℂ F] (v : I → Fˣ) (V : TypeOneModule C q) (m : ℕ) :
    (coefficientMatrix Θ h W hq bz V m).map (torusEval v) =
      ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset, ((∏ i, v i ^ y i : Fˣ) : F) •
        (LinearMap.toMatrix bz bz
          (weightBlock W z (twistedTrace C q Θ h (Borel.restrict C q V) W m y))).map
            (algebraMap ℂ F) := by
  rw [coefficientMatrix]
  ext r c
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, torusEval_single, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => (Algebra.smul_def _ _).trans (mul_comm _ _)

end GarsideBaxter.Transfer
