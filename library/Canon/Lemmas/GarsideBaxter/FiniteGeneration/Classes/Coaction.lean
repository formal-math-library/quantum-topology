import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.ExpOperator
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The action on polynomials in several copies of a representation

An algebra `H` mapping to the convolution algebra of a commutative bialgebra `O`, and a matrix
`g` over `O` with `Δ g = g ⊗ g` and `ε g = 1`, give an action of `H` on `k[x(i, u)]` for every
index type of `u`: substitute with `g` in the first index and evaluate the functional of an
element of `H` on the coefficients.  Primitive elements act by derivations, operators of matrices
in the second index commute with the action, and the powers `p ^ r` of the variables are fixed
when those of the entries of `g` are the entries of the identity matrix.

## Main definitions

* `GarsideBaxter.FiniteGeneration.MatrixCoaction`: the data.
* `GarsideBaxter.FiniteGeneration.MatrixCoaction.act`: the action.

## Main statements

* `MatrixCoaction.commute_act_expOp`: commutation with operators in the second index.
* `MatrixCoaction.act_of_hom`: compatibility with maps of the data.
-/

noncomputable section

open MvPolynomial TensorProduct Coalgebra WithConv
open scoped Kronecker

namespace GarsideBaxter.FiniteGeneration

open Substitution

/-- An algebra `H` mapping to the functionals on a commutative bialgebra `O`, with a matrix over
`O` that multiplies like a generic invertible matrix. -/
structure MatrixCoaction (k H O ι : Type*) [Field k] [Ring H] [Algebra k H] [CommRing O]
    [Bialgebra k O] [Fintype ι] [DecidableEq ι] where
  /-- The functional of an element. -/
  functional : H →ₐ[k] WithConv (O →ₗ[k] k)
  /-- The matrix. -/
  matrix : Matrix ι ι O
  /-- The coproduct of an entry. -/
  comul_matrix : ∀ i j, comul (R := k) (matrix i j) = ∑ l, matrix i l ⊗ₜ[k] matrix l j
  /-- The counit of an entry. -/
  counit_matrix : ∀ i j, counit (R := k) (matrix i j) = (1 : Matrix ι ι k) i j

namespace MatrixCoaction

variable {k H O ι : Type*} [Field k] [Ring H] [Algebra k H] [CommRing O] [Bialgebra k O]
  [Fintype ι] [DecidableEq ι] (c : MatrixCoaction k H O ι)
  (U : Type*) [Fintype U] [DecidableEq U]

/-- The matrix on the variables `x(i, u)`. -/
def variableMatrix : Matrix (ι × U) (ι × U) O :=
  c.matrix ⊗ₖ (1 : Matrix U U O)

omit [Fintype U] in
/-- The entries of the matrix on the variables. -/
theorem variableMatrix_apply (y x : ι × U) :
    c.variableMatrix U y x = if y.2 = x.2 then c.matrix y.1 x.1 else 0 := by
  rw [variableMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split <;> simp

omit [Fintype U] in
/-- The counit sends the matrix on the variables to the identity. -/
theorem map_counit_variableMatrix :
    (c.variableMatrix U).map (Bialgebra.counitAlgHom k O) = 1 := by
  ext y x
  rw [Matrix.map_apply, variableMatrix_apply, apply_ite (Bialgebra.counitAlgHom k O),
    Bialgebra.counitAlgHom_apply, c.counit_matrix, map_zero]
  by_cases h : y.2 = x.2 <;> by_cases h' : y.1 = x.1 <;>
    simp [h, h', Matrix.one_apply, Prod.ext_iff]

/-- The comultiplication of the matrix on the variables is the product. -/
theorem map_comul_variableMatrix :
    (c.variableMatrix U).map (Bialgebra.comulAlgHom k O) =
      (c.variableMatrix U).map (Algebra.TensorProduct.includeLeft : O →ₐ[k] O ⊗[k] O) *
        (c.variableMatrix U).map (Algebra.TensorProduct.includeRight : O →ₐ[k] O ⊗[k] O) := by
  ext y x
  rw [Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type, variableMatrix_apply,
    apply_ite (Bialgebra.comulAlgHom k O), Bialgebra.comulAlgHom_apply, c.comul_matrix, map_zero]
  simp only [Matrix.map_apply, variableMatrix_apply]
  by_cases h : y.2 = x.2
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single x.2]
    · simp [h]
    · intro u _ hu
      simp [hu]
    · simp
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u _ => ?_).symm
    by_cases hu : y.2 = u
    · simp [show u ≠ x.2 from fun e => h (hu.trans e)]
    · simp [hu]

/-- **The action on the polynomials.** -/
def act : H →ₐ[k] Module.End k (MvPolynomial (ι × U) k) :=
  AlgHom.ofLinearMap
    { toFun := fun h => op (c.variableMatrix U) (c.functional h).ofConv
      map_add' := fun a b => by rw [map_add, ← op_add]; rfl
      map_smul' := fun r a => by rw [map_smul, RingHom.id_apply, ← op_smul]; rfl }
    (by
      show op (c.variableMatrix U) (c.functional 1).ofConv = 1
      rw [map_one, ← op_one (k := k) (σ := ι × U), ← c.map_counit_variableMatrix U, op_map]
      rfl)
    fun a b => by
      show op (c.variableMatrix U) (c.functional (a * b)).ofConv =
        op (c.variableMatrix U) (c.functional a).ofConv *
          op (c.variableMatrix U) (c.functional b).ofConv
      rw [op_op, ← c.map_comul_variableMatrix U, op_map, map_mul]
      rfl

/-- The action is the operator of a functional. -/
theorem act_apply (h : H) :
    c.act U h = op (c.variableMatrix U) (c.functional h).ofConv :=
  rfl

/-- A variable is moved in the first index. -/
theorem act_X (h : H) (i : ι) (u : U) :
    c.act U h (X (i, u)) = ∑ j, c.functional h (c.matrix j i) • X (j, u) := by
  rw [act_apply, op_X, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single u]
  · rw [variableMatrix_apply, if_pos rfl, smul_eq_C_mul]
  · intro v _ hv
    rw [variableMatrix_apply, if_neg hv, map_zero, map_zero, zero_mul]
  · simp

/-- A matrix in the second index commutes with the matrix of the variables. -/
theorem commute_variableMatrix (N : Matrix U U k) :
    Commute (c.variableMatrix U)
      (((1 : Matrix ι ι k) ⊗ₖ N).map (algebraMap k O)) := by
  have e : ((1 : Matrix ι ι k) ⊗ₖ N).map (algebraMap k O) =
      (1 : Matrix ι ι O) ⊗ₖ N.map (algebraMap k O) := by
    ext y x
    simp [Matrix.one_apply, apply_ite (algebraMap k O)]
  rw [Commute, SemiconjBy, e, variableMatrix, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]

/-- **The action commutes with operators in the second index.** -/
theorem commute_act_expOp (p : ℕ) (N : Matrix U U k) (m : ℕ) (h : H) :
    Commute (c.act U h) (expOp p ((1 : Matrix ι ι k) ⊗ₖ N) m) :=
  commute_op_expOp p _ (c.commute_variableMatrix U N) _ m

/-- The action keeps weights of the second index. -/
theorem isWeightedHomogeneous_act {W : Type*} [AddCommMonoid W] (w : U → W) (h : H) {μ : W}
    {f : MvPolynomial (ι × U) k} (hf : IsWeightedHomogeneous (fun x : ι × U => w x.2) f μ) :
    IsWeightedHomogeneous (fun x : ι × U => w x.2) (c.act U h f) μ :=
  isWeightedHomogeneous_op _ (fun y x hyx => by
    rw [variableMatrix_apply] at hyx
    rw [show y.2 = x.2 from by_contra fun e => hyx (if_neg e)]) _ hf

/-- An element with primitive functional acts by a derivation. -/
theorem act_mul_of_primitive (h : H)
    (hh : ∀ a b, c.functional h (a * b) =
      c.functional h a * counit (R := k) b + counit (R := k) a * c.functional h b)
    (f f' : MvPolynomial (ι × U) k) :
    c.act U h (f * f') = f * c.act U h f' + f' * c.act U h f :=
  op_mul_of_derivation _ (Bialgebra.counitAlgHom k O) (c.map_counit_variableMatrix U) _ hh f f'

/-- A polynomial in the powers of exponent `m` of the variables is fixed by the substitution when
the entries of the matrix have trivial powers of that exponent. -/
theorem subst_eq_map (p n : ℕ) [Fact p.Prime] [CharP k p]
    (hg : ∀ i j, c.matrix i j ^ p ^ n = (1 : Matrix ι ι O) i j)
    (α : MvPolynomial (ι × U) k →ₐ[k] MvPolynomial (ι × U) k) (hα : ∀ x, α (X x) = X x ^ p ^ n)
    (f : MvPolynomial (ι × U) k) :
    subst (c.variableMatrix U) (α f) = MvPolynomial.map (algebraMap k O) (α f) := by
  have h : (subst (c.variableMatrix U)).comp α =
      (MvPolynomial.mapAlgHom (Algebra.ofId k O)).comp α := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rcases subsingleton_or_nontrivial O with hO | hO
    · exact Subsingleton.elim _ _
    have : CharP (MvPolynomial (ι × U) O) p :=
      charP_of_injective_algebraMap (algebraMap k (MvPolynomial (ι × U) O)).injective p
    simp only [AlgHom.comp_apply, hα, map_pow, subst_X, MvPolynomial.mapAlgHom_apply, map_X]
    rw [← iterateFrobenius_def, map_sum, Finset.sum_eq_single x]
    · rw [iterateFrobenius_def, mul_pow, ← C.map_pow, variableMatrix_apply, if_pos rfl, hg,
        Matrix.one_apply_eq, map_one, one_mul]
    · intro y _ hy
      rw [iterateFrobenius_def, mul_pow, ← C.map_pow, variableMatrix_apply]
      split_ifs with h
      · rw [hg, Matrix.one_apply_ne fun e => hy (Prod.ext e h), map_zero, zero_mul]
      · rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero, zero_mul]
    · simp
  exact DFunLike.congr_fun h f

/-- **Maps of the data**: the action of an image is the action of the element. -/
theorem act_of_hom {H' O' : Type*} [Ring H'] [Algebra k H'] [CommRing O'] [Bialgebra k O']
    (c' : MatrixCoaction k H' O' ι) (χ : H' →ₐ[k] H) (φ : O →ₐ[k] O')
    (hφ : c.matrix.map φ = c'.matrix)
    (hθ : ∀ h a, c.functional (χ h) a = c'.functional h (φ a)) (h : H') :
    c.act U (χ h) = c'.act U h := by
  have e : c'.variableMatrix U = (c.variableMatrix U).map φ := by
    ext y x
    rw [Matrix.map_apply, variableMatrix_apply, variableMatrix_apply, apply_ite φ, map_zero,
      ← hφ, Matrix.map_apply]
  rw [act_apply, act_apply, e, op_map]
  exact congrArg (op (c.variableMatrix U)) (LinearMap.ext fun a => hθ h a)

end MatrixCoaction

end GarsideBaxter.FiniteGeneration
