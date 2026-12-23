import Canon.Lemmas.Hopf.Sweedler
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Model representations: Sweedler's Hopf algebra, scalar representations, Laurent polynomials

Models for tests, in Mathlib's vocabulary alone.

* `Hopf.Sweedler.signChar`: the character `g ↦ -1`, `x ↦ 0` of Sweedler's algebra (the other
  character is the counit);
* `Hopf.Sweedler.repMatrix`, `Hopf.Sweedler.rep`: its two-dimensional indecomposable
  representation `g ↦ diag(1, -1)`, `x ↦ E₁₂`, by matrices and on `R²`, with the traces
  `Tr (rep a) = 2 a₁` and `Tr (rep (g * a)) = 2 a_g`, so that the trace of `rep g` vanishes
  although the rank is two;
* `Hopf.scalarRep n χ`: the representation of an algebra `A` on `Rⁿ` in which `a` acts by the
  scalar `χ a`, for a character `χ : A →ₐ[R] R`; the trace of `scalarRep n χ a ∘ f` is
  `χ a * Tr f`;
* `Hopf.Laurent.evalUnit u`: the character `T ↦ u` of the Hopf algebra `R[T;T⁻¹]` (the group
  algebra of `ℤ`) at a unit `u` of `R`; there `T n` is group-like, the antipode is an involution,
  and so `S (S p) = T n * p * S (T n)` for every `p`.
-/

namespace Hopf

namespace Sweedler

variable {R : Type*} [CommRing R]

/-- The sign character of Sweedler's algebra: `g ↦ -1`, `x ↦ 0`. -/
def signChar : Sweedler R →ₐ[R] R where
  toFun a := a.coeffOne - a.coeffG
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_coeffOne, mul_coeffG]
    ring
  map_zero' := by simp
  map_add' a b := by
    simp only [add_coeffOne, add_coeffG]
    ring
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The sign character in coordinates. -/
@[simp] lemma signChar_apply (a : Sweedler R) : signChar a = a.coeffOne - a.coeffG := rfl

/-- The two-dimensional representation by upper triangular matrices:
`g ↦ diag(1, -1)`, `x ↦ E₁₂`. -/
def repMatrix : Sweedler R →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun a := !![a.coeffOne + a.coeffG, a.coeffX + a.coeffGX; 0, a.coeffOne - a.coeffG]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The matrix of an element in the two-dimensional representation. -/
lemma repMatrix_apply (a : Sweedler R) :
    repMatrix a = !![a.coeffOne + a.coeffG, a.coeffX + a.coeffGX; 0, a.coeffOne - a.coeffG] :=
  rfl

/-- The matrix of `g` is `diag(1, -1)`. -/
lemma repMatrix_g : repMatrix (g : Sweedler R) = !![1, 0; 0, -1] := by
  simp [repMatrix_apply]

/-- The matrix of `x` is the elementary matrix `E₁₂`. -/
lemma repMatrix_x : repMatrix (x : Sweedler R) = !![0, 1; 0, 0] := by
  simp [repMatrix_apply]

/-- The trace of the matrix of `a` is twice its coordinate along `1`. -/
lemma trace_repMatrix (a : Sweedler R) : (repMatrix a).trace = 2 * a.coeffOne := by
  simp [repMatrix_apply, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The two-dimensional representation on `R²`: `g` acts by `diag(1, -1)` and `x` sends the
second basis vector to the first and kills the first. -/
def rep : Sweedler R →ₐ[R] Module.End R (Fin 2 → R) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) R ≃ₐ[R] _).toAlgHom.comp repMatrix

/-- The action of an element on a vector of `R²` is multiplication by its matrix. -/
lemma rep_apply (a : Sweedler R) (v : Fin 2 → R) : rep a v = (repMatrix a).mulVec v := by
  simp [rep, Matrix.toLinAlgEquiv'_apply]

/-- The operator of an element on `R²` is the linear map of its matrix. -/
lemma rep_eq_toLin' (a : Sweedler R) : rep a = Matrix.toLin' (repMatrix a) := rfl

/-- The trace of the operator of `a` on `R²` is twice its coordinate along `1`. -/
lemma trace_rep (a : Sweedler R) : LinearMap.trace R (Fin 2 → R) (rep a) = 2 * a.coeffOne := by
  rw [rep_eq_toLin', Matrix.trace_toLin'_eq, trace_repMatrix]

/-- The trace of the operator of `g * a` on `R²` is twice the coordinate of `a` along `g`. -/
lemma trace_rep_g_mul (a : Sweedler R) :
    LinearMap.trace R (Fin 2 → R) (rep (g * a)) = 2 * a.coeffG := by
  rw [trace_rep]
  simp

/-- The operator of `g` on `R²` has trace zero. -/
lemma trace_rep_g : LinearMap.trace R (Fin 2 → R) (rep (g : Sweedler R)) = 0 := by
  rw [trace_rep]
  simp

/-- The identity of `R²` has trace two. -/
lemma trace_rep_one : LinearMap.trace R (Fin 2 → R) (rep (1 : Sweedler R)) = 2 := by
  rw [trace_rep]
  simp

end Sweedler

end Hopf

/-! ### Scalar representations and characters of Laurent polynomials -/

namespace Hopf

open HopfAlgebra

section Scalar

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The representation on `Rⁿ` in which every `a` acts by the scalar `χ a`. -/
noncomputable def scalarRep (n : ℕ) (χ : A →ₐ[R] R) : A →ₐ[R] Module.End R (Fin n → R) :=
  (Algebra.ofId R (Module.End R (Fin n → R))).comp χ

/-- In a scalar representation `a` acts by `χ a` times the identity. -/
lemma scalarRep_apply (n : ℕ) (χ : A →ₐ[R] R) (a : A) :
    scalarRep n χ a = χ a • (LinearMap.id : Module.End R (Fin n → R)) := by
  simp [scalarRep, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]

/-- In a scalar representation the trace of `a` followed by an endomorphism `f` is `χ a` times
the trace of `f`. -/
lemma trace_scalarRep_comp (n : ℕ) (χ : A →ₐ[R] R) (a : A) (f : Module.End R (Fin n → R)) :
    LinearMap.trace R (Fin n → R) (scalarRep n χ a ∘ₗ f)
      = χ a * LinearMap.trace R (Fin n → R) f := by
  rw [scalarRep_apply, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]

/-- In a scalar representation on `Rⁿ` the trace of `a` is `n` times `χ a`. -/
lemma trace_scalarRep (n : ℕ) (χ : A →ₐ[R] R) (a : A) :
    LinearMap.trace R (Fin n → R) (scalarRep n χ a) = χ a * n := by
  rw [scalarRep_apply, map_smul, smul_eq_mul, ← Matrix.toLin'_one, Matrix.trace_toLin'_eq,
    Matrix.trace_one, Fintype.card_fin]

end Scalar

namespace Laurent

open LaurentPolynomial

variable {R : Type*} [CommSemiring R]

/-- Evaluation of Laurent polynomials at a unit of the ground ring, as a character. -/
noncomputable def evalUnit (u : Rˣ) : R[T;T⁻¹] →ₐ[R] R :=
  { LaurentPolynomial.eval₂ (RingHom.id R) u with
    commutes' := fun r => by
      rw [← LaurentPolynomial.C_eq_algebraMap]
      simp }

/-- Evaluation at `u` sends `T n` to `u ^ n`. -/
@[simp] lemma evalUnit_T (u : Rˣ) (n : ℤ) : evalUnit u (T n : R[T;T⁻¹]) = ((u ^ n : Rˣ) : R) :=
  LaurentPolynomial.eval₂_T (RingHom.id R) u n

/-- The monomial `T n` is group-like. -/
lemma isGroupLikeElem_T (n : ℤ) : IsGroupLikeElem R (T n : R[T;T⁻¹]) :=
  AddMonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) n

/-- The antipode of the Laurent polynomial Hopf algebra is an involution. -/
lemma antipode_antipode (p : R[T;T⁻¹]) : antipode R (antipode R p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => simp [CommSemiring.antipode_eq_id]

/-- In the Laurent polynomial Hopf algebra the square of the antipode is conjugation by `T n`
(both are the identity). -/
lemma antipode_antipode_eq_conj (n : ℤ) (p : R[T;T⁻¹]) :
    antipode R (antipode R p) = T n * p * antipode R (T n : R[T;T⁻¹]) := by
  rw [antipode_antipode, LaurentPolynomial.antipode_T, LaurentPolynomial.T_mul, mul_assoc,
    ← LaurentPolynomial.T_add]
  simp

end Laurent

end Hopf
