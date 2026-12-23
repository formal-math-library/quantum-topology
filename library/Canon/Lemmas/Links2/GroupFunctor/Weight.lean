/-
The one-dimensional representations of the multiplicative group.
-/
import Canon.Lemmas.Links2.GroupFunctor.PointAction
import Mathlib.Algebra.Polynomial.Laurent

/-!
# One-dimensional representations of the multiplicative group

The multiplicative group over a commutative ring `k` sends a `k`-algebra `R` to the group of the
units of `R`.  For every integer `n` it acts on `k` by `t ↦ t ^ n`.

* `Published2.GroupFunctor.unitsFunctor k`: the multiplicative group.
* `Published2.GroupFunctor.weight k n`: the representation on `k` in which `t` acts by `t ^ n`.
* `Published2.GroupFunctor.eq_zero_of_weightHom_comp`: a linear map that commutes with the actions
  of different weights is zero.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

noncomputable section

namespace Published2.GroupFunctor

variable (k : Type u) [CommRing k]

/-- The multiplicative group over `k`: the group functor of the units. -/
abbrev unitsFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map φ := GrpCat.ofHom (Units.map φ.hom)

/-- The action of a unit `t` of `R` on `R ⊗ k` by the scalar `t ^ n`. -/
def weightHom (n : ℤ) (R : Type u) [CommRing R] [Algebra k R] : Rˣ →* Module.End R (R ⊗[k] k) :=
  (algebraMap R (Module.End R (R ⊗[k] k))).toMonoidHom.comp
    ((Units.coeHom R).comp (zpowGroupHom n))

theorem weightHom_apply (n : ℤ) {R : Type u} [CommRing R] [Algebra k R] (t : Rˣ) (x : R ⊗[k] k) :
    weightHom k n R t x = ((t ^ n : Rˣ) : R) • x := rfl

theorem weightHom_one_tmul (n : ℤ) {R : Type u} [CommRing R] [Algebra k R] (t : Rˣ) (c : k) :
    weightHom k n R t (1 ⊗ₜ c) = ((t ^ n : Rˣ) : R) ⊗ₜ c := by
  rw [weightHom_apply, smul_tmul', smul_eq_mul, mul_one]

/-- The representation of the multiplicative group on `k` in which `t` acts by `t ^ n`. -/
def weight (n : ℤ) : AffineGroupScheme.Representation (unitsFunctor k) k :=
  representationOfEnd (G := unitsFunctor k) (fun R => weightHom k n R) fun {R S} φ (t : Rˣ) v => by
    change weightHom k n S (Units.map φ.hom.toMonoidHom t) (1 ⊗ₜ v) =
      φ.hom.toLinearMap.rTensor k (weightHom k n R t (1 ⊗ₜ v))
    rw [weightHom_one_tmul, weightHom_one_tmul, ← map_zpow]
    rfl

/-- The variable of the Laurent polynomials, a point of the multiplicative group. -/
def variablePoint : (LaurentPolynomial k)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; rfl,
    by rw [← LaurentPolynomial.T_add]; rfl⟩

theorem variablePoint_zpow (n : ℤ) :
    ((variablePoint k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
      LaurentPolynomial.T n := by
  have key : ∀ m : ℕ, ((variablePoint k ^ m : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
      LaurentPolynomial.T m := fun m => by
    rw [Units.val_pow_eq_pow_val]
    change LaurentPolynomial.T 1 ^ m = _
    rw [LaurentPolynomial.T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, key]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [key, ← LaurentPolynomial.T_add, add_neg_cancel]
    rfl

/-- A linear map of `k` that commutes with the actions of two different weights is zero. -/
theorem eq_zero_of_weightHom_comp {m n : ℤ} (hmn : m ≠ n) (f : k →ₗ[k] k)
    (h : ∀ (R : CommAlgCat.{u} k) (t : Rˣ),
      weightHom k n R t ∘ₗ f.baseChange R = f.baseChange R ∘ₗ weightHom k m R t) : f = 0 := by
  refine LinearMap.ext_ring ?_
  have h := LinearMap.congr_fun (h (CommAlgCat.of k (LaurentPolynomial k)) (variablePoint k))
    (1 ⊗ₜ (1 : k))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, weightHom_one_tmul,
    weightHom_one_tmul, LinearMap.baseChange_tmul, variablePoint_zpow, variablePoint_zpow] at h
  have h' := congrArg (fun p : LaurentPolynomial k => p.coeff n)
    (congrArg (TensorProduct.rid k (LaurentPolynomial k)) h)
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul] at h'
  simpa [hmn] using h'

end Published2.GroupFunctor
