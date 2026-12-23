import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.CocycleModule
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Matrices acting by derivations on the rows of variables

A square matrix indexed by `m` acts on the polynomials in variables indexed by `m × τ` by the
derivation that is left multiplication on the first index.

## Main definitions

* `GarsideBaxter.FiniteGeneration.rowAction`: the action.

## Main statements

* `rowAction_pow_X`: the powers on a variable.
* `derivation_comm_rowAction_X`: a derivation acting on the second index commutes with it.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable (k : Type*) [CommRing k] (m τ : Type*) [Fintype m] [DecidableEq m]

/-- The derivation of a matrix. -/
def rowDerivation (A : Matrix m m k) :
    Derivation k (MvPolynomial (m × τ) k) (MvPolynomial (m × τ) k) :=
  mkDerivation k fun z => ∑ a, A a z.1 • X (a, z.2)

omit [DecidableEq m] in
/-- The derivation of a matrix on a variable. -/
theorem rowDerivation_X (A : Matrix m m k) (z : m × τ) :
    rowDerivation k m τ A (X z) = ∑ a, A a z.1 • X (a, z.2) :=
  mkDerivation_X _ _ _

/-- The action of the matrices. -/
def rowAction :
    Matrix m m k →ₗ⁅k⁆ Derivation k (MvPolynomial (m × τ) k) (MvPolynomial (m × τ) k) where
  toFun := rowDerivation k m τ
  map_add' A B := derivation_ext fun z => by
    simp [rowDerivation_X, add_smul, Finset.sum_add_distrib]
  map_smul' c A := derivation_ext fun z => by
    simp [rowDerivation_X, smul_smul, Finset.smul_sum]
  map_lie' {A B} := derivation_ext fun z => by
    simp only [Derivation.commutator_apply, rowDerivation_X, map_sum, Derivation.map_smul,
      Finset.smul_sum, smul_smul, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
      Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun a _ => by rw [mul_comm])

variable {k m τ}

/-- The action of a matrix on a variable. -/
theorem rowAction_X (A : Matrix m m k) (z : m × τ) :
    rowAction k m τ A (X z) = ∑ a, A a z.1 • X (a, z.2) :=
  rowDerivation_X k m τ A z

/-- An elementary matrix on a variable. -/
theorem rowAction_single_X (v : m × m) (z : m × τ) :
    rowAction k m τ (Matrix.single v.1 v.2 1) (X z) = if v.2 = z.1 then X (v.1, z.2) else 0 := by
  rw [rowAction_X, Finset.sum_eq_single v.1 (fun a _ ha => by
    rw [Matrix.single_apply, if_neg (fun h => ha h.1.symm), zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Matrix.single_apply]
  by_cases h : v.2 = z.1
  · rw [if_pos ⟨rfl, h⟩, if_pos h, one_smul]
  · rw [if_neg fun h' => h h'.2, if_neg h, zero_smul]

/-- The powers of the action on a variable. -/
theorem rowAction_pow_X (A : Matrix m m k) (n : ℕ) (z : m × τ) :
    (derivationEnd (rowAction k m τ) A ^ n) (X z) = ∑ a, (A ^ n) a z.1 • X (a, z.2) := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show rowAction k m τ A _ = _
    simp only [map_sum, Derivation.map_smul, rowAction_X, Finset.smul_sum, smul_smul, pow_succ',
      Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

/-- A derivation acting on the second index commutes with the action on the variables. -/
theorem derivation_comm_rowAction_X [Fintype τ]
    (D : Derivation k (MvPolynomial (m × τ) k) (MvPolynomial (m × τ) k)) (N : Matrix τ τ k)
    (hD : ∀ z : m × τ, D (X z) = ∑ w, N w z.2 • X (z.1, w)) (A : Matrix m m k) (z : m × τ) :
    D (rowAction k m τ A (X z)) = rowAction k m τ A (D (X z)) := by
  simp only [rowAction_X, hD, map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

end GarsideBaxter.FiniteGeneration
