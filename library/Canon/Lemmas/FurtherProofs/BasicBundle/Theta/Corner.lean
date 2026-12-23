/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LaurentSeries

/-!
# Corners of matrices of Laurent series

A complement of the power series in the Laurent series over `ℂ` is spanned by the series
`t ^ (-n - 1) - q n`, for power series `q n`.  A matrix of Laurent series over a `ℂ`-algebra acts on
the vectors of power series, followed by the projection along the complement.  The endomorphisms of
the vectors of power series that are the identity on those divisible by some `t ^ n` have a
determinant.

## Main definitions

* `BasicBundle.Theta.regularPart q`: the projection along the complement.
* `BasicBundle.Theta.corner q g`: the corner of a matrix of Laurent series.
* `BasicBundle.Theta.HasDet Z d`: the determinant of an endomorphism.
* `BasicBundle.Theta.wordCorner q w`: the corner of a product, divided by those of the factors.
-/

noncomputable section

open PowerSeries

namespace BasicBundle.Theta

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The negative coefficients of a Laurent series are finite in number. -/
theorem finite_support_negative (f : LaurentSeries R) (r : ℕ → R) :
    (Function.support fun n : ℕ => f.coeff (-(n : ℤ) - 1) * r n).Finite := by
  refine (Set.finite_lt_nat (-f.order).toNat).subset fun n hn => ?_
  by_contra h
  refine hn (mul_eq_zero_of_left (HahnSeries.coeff_eq_zero_of_lt_order ?_) _)
  change ¬n < _ at h
  omega

variable [Algebra ℂ R]

/-- **The regular part** of a Laurent series: its projection to the power series along the
complement spanned by the series `t ^ (-n - 1) - q n`. -/
def regularPart (q : ℕ → ℂ⟦X⟧) : LaurentSeries R →+ R⟦X⟧ where
  toFun f := PowerSeries.mk fun k =>
    f.coeff k + ∑ᶠ n : ℕ, f.coeff (-(n : ℤ) - 1) * algebraMap ℂ R (coeff k (q n))
  map_zero' := by
    ext k
    simp
  map_add' f g := by
    ext k
    simp only [coeff_mk, map_add, HahnSeries.coeff_add, add_mul]
    rw [finsum_add_distrib (finite_support_negative f _) (finite_support_negative g _)]
    ring

/-- The coefficients of the regular part. -/
theorem coeff_regularPart (q : ℕ → ℂ⟦X⟧) (f : LaurentSeries R) (k : ℕ) :
    coeff k (regularPart q f) =
      f.coeff k + ∑ᶠ n : ℕ, f.coeff (-(n : ℤ) - 1) * algebraMap ℂ R (coeff k (q n)) :=
  coeff_mk k fun k => f.coeff k + ∑ᶠ n : ℕ, f.coeff (-(n : ℤ) - 1) * algebraMap ℂ R (coeff k (q n))

/-- The regular part commutes with constants. -/
theorem regularPart_C_mul (q : ℕ → ℂ⟦X⟧) (r : R) (f : LaurentSeries R) :
    regularPart q (HahnSeries.C r * f) = r • regularPart q f := by
  ext k
  simp only [coeff_regularPart, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    map_smul, mul_add, mul_assoc]
  rw [mul_finsum' _ _ (finite_support_negative f _)]

/-- **The corner** of a matrix of Laurent series: the vectors of power series are multiplied by the
matrix and projected back. -/
def corner (q : ℕ → ℂ⟦X⟧) (g : Matrix ι ι (LaurentSeries R)) : Module.End R (ι → R⟦X⟧) where
  toFun v i := regularPart q (g.mulVec (fun j => (v j : LaurentSeries R)) i)
  map_add' v w := by
    ext1 i
    rw [Pi.add_apply, ← map_add, ← Pi.add_apply, ← Matrix.mulVec_add]
    refine congrArg (fun u => regularPart q (g.mulVec u i)) (funext fun j => ?_)
    exact map_add (HahnSeries.ofPowerSeries ℤ R) _ _
  map_smul' r v := by
    ext1 i
    rw [Pi.smul_apply, RingHom.id_apply, ← regularPart_C_mul]
    refine congrArg (regularPart q) ?_
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C]
    ring

variable [DecidableEq ι]

/-- The matrix of an endomorphism modulo `t ^ n`. -/
def truncation (n : ℕ) (Z : Module.End R (ι → R⟦X⟧)) : Matrix (ι × Fin n) (ι × Fin n) R :=
  Matrix.of fun p p' => coeff (p.2 : ℕ) (Z (Pi.single p'.1 (X ^ (p'.2 : ℕ))) p.1)

/-- **The determinant** of an endomorphism of the vectors of power series is `d`: it is the
determinant modulo every high power of `t`. -/
def HasDet (Z : Module.End R (ι → R⟦X⟧)) (d : R) : Prop :=
  ∃ N, ∀ n, N ≤ n → (truncation n Z).det = d

/-- The corner of a product of invertible matrices, divided by the corners of the factors: the
corners of the inverse matrices are applied first, that of the first factor before the others. -/
def wordCorner (q : ℕ → ℂ⟦X⟧) (w : List (Matrix ι ι (LaurentSeries R))ˣ) :
    Module.End R (ι → R⟦X⟧) :=
  corner q (w.prod : (Matrix ι ι (LaurentSeries R))ˣ) *
    (w.reverse.map fun g => corner q ((g⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R))).prod

end BasicBundle.Theta
