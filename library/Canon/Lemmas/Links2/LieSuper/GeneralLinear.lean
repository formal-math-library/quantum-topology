/-
The general linear Lie superalgebra with its supertrace form.
-/
import Canon.Lemmas.LieSuper.SpecialLinear
import Canon.Lemmas.LieSuper.SupertraceForm
import Canon.LieSuper.HomogeneousBasis
import Canon.LieSuper.Metrized
import Canon.Published2.LieSuper.OfSuperalgebra

/-!
# The general linear Lie superalgebra with its supertrace form

The matrices over a super vector space whose basis vectors have the degrees `ε` form a Lie
superalgebra, metrized by the form `(X, Y) ↦ str (X Y)`.  The matrix units are a homogeneous basis,
and `(-1)^(ε b) E_ba` is the left dual vector of `E_ab`.

## Main definitions

* `Published2.LieSuper.matrixForm K ε`: the supertrace form.
* `Published2.LieSuper.matrixUnits K ε`: the matrix units.

## Main results

* `Published2.LieSuper.isMetrized_matrixForm`: the form metrizes the Lie superalgebra.
* `Published2.LieSuper.dualBasis_matrixUnits`: the left dual basis of the matrix units.
-/

namespace Published2.LieSuper

open Matrix _root_.LieSuper LieSuperalgebraB

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

variable (K) in
/-- The supertrace form `(X, Y) ↦ str (X Y)` on the matrices. -/
abbrev matrixForm : LinearMap.BilinForm K (Matrix ι ι K) :=
  (LinearMap.mul K (Matrix ι ι K)).compr₂ (supertrace ε)

theorem matrixForm_single (X : Matrix ι ι K) (a b : ι) :
    matrixForm K ε (Matrix.single b a 1) X = (-1) ^ (ε b).val * X a b := by
  show supertrace ε (Matrix.single b a 1 * X) = _
  rw [supertrace_apply, Finset.sum_eq_single b (fun c _ hc => ?_) (by simp)]
  · simp
  · simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ hc]

theorem matrixForm_single_right (X : Matrix ι ι K) (a b : ι) :
    matrixForm K ε X (Matrix.single b a 1) = (-1) ^ (ε a).val * X a b := by
  show supertrace ε (X * Matrix.single b a 1) = _
  rw [supertrace_apply, Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)]
  · simp
  · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc]

theorem matrixForm_comm {i j : ZMod 2} {X Y : Matrix ι ι K} (hX : X ∈ parityPart ε i)
    (hY : Y ∈ parityPart ε j) :
    matrixForm K ε X Y = (-1) ^ (i.val * j.val) * matrixForm K ε Y X :=
  supertrace_mul_comm ε hX hY

/-- **The supertrace form metrizes the general linear Lie superalgebra.** -/
theorem isMetrized_matrixForm :
    (ofSuperalgebra (parityPart (R := K) ε)).IsMetrized (matrixForm K ε) where
  nondegenerate := by
    refine ⟨fun X h => ?_, fun X h => ?_⟩ <;> ext a b
    · simpa using (matrixForm_single_right ε X a b).symm.trans (h _)
    · simpa using (matrixForm_single ε X a b).symm.trans (h _)
  even X hX Y hY := by
    refine ⟨supertrace_of_mem_parityPart_one ε ?_, supertrace_of_mem_parityPart_one ε ?_⟩
    · simpa using mul_mem_parityPart ε 0 1 _ _ hX hY
    · simpa using mul_mem_parityPart ε 1 0 _ _ hY hX
  supersymmetric _ _ _ _ hX hY := matrixForm_comm ε hX hY
  invariant := isInvariantForm_of_forall_mem_part _ _ fun _ _ _ _ _ _ hX hY hZ =>
    supertrace_superCommutator_mul ε hX hY hZ

variable (K) in
/-- The matrix units, a homogeneous basis of the general linear Lie superalgebra. -/
noncomputable def matrixUnits :
    (ofSuperalgebra (parityPart (R := K) ε)).HomogeneousBasis (ι × ι) where
  basis := Matrix.stdBasis K ι ι
  degree p := ε p.1 + ε p.2
  mem_part p := by
    rw [Matrix.stdBasis_eq_single]
    exact single_mem_parityPart ε p.1 p.2

/-- The left dual vector of the matrix unit `E_ab` is `(-1)^(ε b) E_ba`. -/
theorem dualBasis_matrixUnits (p : ι × ι) :
    (matrixForm K ε).dualBasis (isMetrized_matrixForm ε).nondegenerate (matrixUnits K ε).basis p =
      (-1 : K) ^ (ε p.2).val • Matrix.single p.2 p.1 1 := by
  have hB := (isMetrized_matrixForm (K := K) ε).nondegenerate
  have key : matrixForm K ε ((matrixForm K ε).dualBasis hB (matrixUnits K ε).basis p) =
      matrixForm K ε ((-1 : K) ^ (ε p.2).val • Matrix.single p.2 p.1 1) := by
    refine (matrixUnits K ε).basis.ext fun q => ?_
    rw [LinearMap.BilinForm.apply_dualBasis_left, map_smul, LinearMap.smul_apply,
      matrixForm_single, smul_eq_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul, matrixUnits, Matrix.stdBasis_eq_single, Matrix.single_apply]
    simp only [Prod.ext_iff]
  exact sub_eq_zero.1 (hB.1 _ fun Y => by rw [map_sub, key, sub_self, LinearMap.zero_apply])

end Published2.LieSuper
