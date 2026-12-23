/-
Commutators of matrices as linear maps of a Euclidean space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Frame
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Adjoint
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Commutators of matrices

The commutator with a square matrix, as a linear map of the matrices read as vectors of a Euclidean
space through `LowDimensionalTopology.TwistedHodge.toVec`.

## Main definitions

* `FurtherTheory.Faithful.sandwich`: the product with two matrices.
* `FurtherTheory.Faithful.bracketCLM`: the commutator.

## Main results

* `FurtherTheory.Faithful.bracketCLM_adjoint`: the adjoint of a commutator.
* `FurtherTheory.Faithful.traceCLM_bracketCLM_comp`: the Killing form.
* `FurtherTheory.Faithful.eq_of_bracketCLM_eq`: a matrix of given trace is determined by its
  commutators.
-/

open Matrix LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ}

/-- Square matrices read as vectors. -/
abbrev MatrixVec (n : ℕ) : Type := EuclideanSpace ℂ (Fin n × Fin n)

variable (n) in
/-- The product with a matrix on the left. -/
def leftCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatrixVec n →L[ℂ] MatrixVec n :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun X v => toVec (X * toVec.symm v))
      (fun X X' v => by simp only [add_mul, map_add])
      (fun a X v => by simp only [Matrix.smul_mul, map_smul])
      (fun X v v' => by simp only [map_add, mul_add])
      (fun a X v => by simp only [map_smul, Matrix.mul_smul]))

variable (n) in
/-- The product with a matrix on the right. -/
def rightCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatrixVec n →L[ℂ] MatrixVec n :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun X v => toVec (toVec.symm v * X))
      (fun X X' v => by simp only [mul_add, map_add])
      (fun a X v => by simp only [Matrix.mul_smul, map_smul])
      (fun X v v' => by simp only [map_add, add_mul])
      (fun a X v => by simp only [map_smul, Matrix.smul_mul]))

/-- The product with one matrix on the left and one on the right. -/
def sandwich (A B : Matrix (Fin n) (Fin n) ℂ) : MatrixVec n →L[ℂ] MatrixVec n :=
  leftCLM n A ∘L rightCLM n B

/-- The values of the product with two matrices. -/
theorem sandwich_toVec (A B X : Matrix (Fin n) (Fin n) ℂ) :
    sandwich A B (toVec X) = toVec (A * X * B) := by
  simp [sandwich, leftCLM, rightCLM, mul_assoc]

/-- The products with two matrices compose. -/
theorem sandwich_comp (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    sandwich A B ∘L sandwich C D = sandwich (A * C) (D * B) := by
  ext1 v
  obtain ⟨X, rfl⟩ := toVec.surjective v
  simp only [ContinuousLinearMap.comp_apply, sandwich_toVec, mul_assoc]

/-- The trace of the product with two matrices. -/
theorem traceCLM_sandwich (A B : Matrix (Fin n) (Fin n) ℂ) :
    traceCLM (MatrixVec n) (sandwich A B) = A.trace * B.trace := by
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n × Fin n) ℂ),
    Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : EuclideanSpace.single (i, j) (1 : ℂ) = toVec (Matrix.single i j 1) := by
    ext ⟨k, l⟩
    simp [Matrix.single_apply, Prod.ext_iff, eq_comm]
  rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.inner_single_left, e, sandwich_toVec, toVec_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

variable (n) in
/-- The commutator with a matrix. -/
def bracketCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatrixVec n →L[ℂ] MatrixVec n :=
  leftCLM n - rightCLM n

/-- The commutator as a difference of products. -/
theorem bracketCLM_eq (X : Matrix (Fin n) (Fin n) ℂ) :
    bracketCLM n X = sandwich X 1 - sandwich 1 X := by
  ext1 v
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  simp [bracketCLM, leftCLM, rightCLM, sandwich_toVec]

/-- The values of the commutator. -/
theorem bracketCLM_toVec (X Y : Matrix (Fin n) (Fin n) ℂ) :
    bracketCLM n X (toVec Y) = toVec (X * Y - Y * X) := by
  simp [bracketCLM_eq, sandwich_toVec]

/-- The inner product of matrices as vectors. -/
theorem inner_toVec (X Y : Matrix (Fin n) (Fin n) ℂ) :
    inner ℂ (toVec X) (toVec Y) = (star X * Y).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, mul_comm]

/-- The adjoint of a product with two matrices. -/
theorem sandwich_adjoint (A B : Matrix (Fin n) (Fin n) ℂ) :
    (sandwich A B)† = sandwich (star A) (star B) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun x y => ?_) |>.symm
  obtain ⟨X, rfl⟩ := toVec.surjective x
  obtain ⟨Y, rfl⟩ := toVec.surjective y
  rw [sandwich_toVec, sandwich_toVec, inner_toVec, inner_toVec, star_mul, star_mul, star_star,
    star_star, mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

/-- **The adjoint of a commutator.** -/
theorem bracketCLM_adjoint (X : Matrix (Fin n) (Fin n) ℂ) :
    (bracketCLM n X)† = bracketCLM n (star X) := by
  rw [bracketCLM_eq, bracketCLM_eq, map_sub, sandwich_adjoint, sandwich_adjoint, star_one]

/-- Commutators have trace zero. -/
theorem traceCLM_bracketCLM (X : Matrix (Fin n) (Fin n) ℂ) :
    traceCLM (MatrixVec n) (bracketCLM n X) = 0 := by
  rw [bracketCLM_eq, map_sub, traceCLM_sandwich, traceCLM_sandwich, mul_comm, sub_self]

/-- **The trace of a product of commutators.** -/
theorem traceCLM_bracketCLM_comp (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceCLM (MatrixVec n) (bracketCLM n X ∘L bracketCLM n Y) =
      2 * (n * (X * Y).trace - X.trace * Y.trace) := by
  simp only [bracketCLM_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    sandwich_comp, map_sub, traceCLM_sandwich, mul_one, one_mul, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_mul_comm Y X]
  ring

/-- The commutators of a product. -/
theorem bracketCLM_sub_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
    bracketCLM n (X * Y - Y * X) = bracketCLM n X ∘L bracketCLM n Y -
      bracketCLM n Y ∘L bracketCLM n X := by
  ext1 v
  obtain ⟨Z, rfl⟩ := toVec.surjective v
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, bracketCLM_toVec, ← map_sub]
  congr 1
  noncomm_ring

/-- **A matrix of given trace is determined by its commutators.** -/
theorem eq_of_bracketCLM_eq {X Y : Matrix (Fin n) (Fin n) ℂ} (h : bracketCLM n X = bracketCLM n Y)
    (ht : X.trace = Y.trace) : X = Y := by
  have hc : ∀ Z, Commute Z (X - Y) := fun Z => by
    have e := DFunLike.congr_fun h (toVec Z)
    rw [bracketCLM_toVec, bracketCLM_toVec, toVec.injective.eq_iff] at e
    rw [commute_iff_eq, mul_sub, sub_mul]
    linear_combination (norm := noncomm_ring) -e
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single (M := X - Y) fun i j _ => hc _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.ext fun i => i.elim0
  have e := congrArg Matrix.trace ha
  rw [Matrix.trace_sub, ht, sub_self] at e
  have ha0 : a = 0 := by simpa [hn.ne'] using e
  rw [ha0, map_zero] at ha
  exact sub_eq_zero.1 ha.symm

end FurtherTheory.Faithful
