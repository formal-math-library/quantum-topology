/-
The operators on the complex forms of compact Kähler manifolds, on double complexes.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.SecondPage
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The operators of Hodge theory on a double complex

On the complex forms of a compact Kähler manifold there are the operator `∂`, the conjugation and
the rotation `R` by the number `e^i`, which acts on the forms of type `(a, b)` as `e^(i (a - b))`.

## Main definitions

* `FurtherNotions.WeightFiltration.HodgeOperators K`, with the conjugation
  `FurtherNotions.WeightFiltration.HodgeOperators.conjMap` on the cohomology.
-/

open Polynomial

noncomputable section

namespace FurtherNotions.WeightFiltration

universe v

/-- The number `e^i`. -/
def rotationNumber : ℂ := Complex.exp Complex.I

/-- The number `e^i` is not zero. -/
theorem rotationNumber_ne_zero : rotationNumber ≠ 0 := Complex.exp_ne_zero _

/-- The **operators of Hodge theory** on a complex double complex: the operator `∂`, the conjugation
and the rotation by the number `e^i`. -/
structure HodgeOperators (K : DoubleComplex.{0, v} ℂ) where
  /-- The operator `∂`. -/
  del : K.Ddc
  /-- The conjugation. -/
  conj : ∀ p q, K.X p q →ₛₗ[starRingEnd ℂ] K.X p q
  /-- The rotation. -/
  rot : ∀ p q, K.X p q →ₗ[ℂ] K.X p q
  conj_conj : ∀ p q x, conj p q (conj p q x) = x
  conj_d : ∀ p q x, conj p (q + 1) (K.d p q x) = K.d p q (conj p q x)
  conj_δ : ∀ p q x, conj (p + 1) q (K.δ p q x) = K.δ p q (conj p q x)
  /-- The conjugate of `∂` is `d - ∂`. -/
  conj_del : ∀ p q x, conj p (q + 1) (del.c p q x) = K.d p q (conj p q x) - del.c p q (conj p q x)
  rot_conj : ∀ p q x, rot p q (conj p q x) = conj p q (rot p q x)
  rot_δ : ∀ p q x, rot (p + 1) q (K.δ p q x) = K.δ p q (rot p q x)
  rot_del : ∀ p q x, rot p (q + 1) (del.c p q x) = rotationNumber • del.c p q (rot p q x)
  /-- The rotation acts on the forms of type `(a, q - a)` as `e^(i (2 a - q))`. -/
  aeval_rot : ∀ p q, aeval (rot p q) (∏ a ∈ Finset.range (q + 1),
    (X - C (rotationNumber ^ (2 * a) * (rotationNumber ^ q)⁻¹))) = 0

namespace HodgeOperators

variable {K : DoubleComplex.{0, v} ℂ} (O : HodgeOperators K)

/-- The conjugation of the families. -/
def conjTotal : K.Total →ₛₗ[starRingEnd ℂ] K.Total where
  toFun x p q := O.conj p q (x p q)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => LinearMap.map_smulₛₗ _ _ _

/-- The conjugation of the families commutes with the total differential. -/
theorem totalD_conjTotal (x : K.Total) : K.totalD (O.conjTotal x) = O.conjTotal (K.totalD x) :=
  funext fun p => funext fun q =>
    DoubleComplex.totalD_map (f := fun p q => (O.conj p q : K.X p q →+ K.X p q))
      (fun p q x => (O.conj_d p q x)) (fun p q x => O.conj_δ p q x) x p q

/-- The conjugate of a cocycle is a cocycle. -/
theorem conjTotal_mem_cocycles {n : ℕ} {x : K.Total} (hx : x ∈ K.cocycles n) :
    O.conjTotal x ∈ K.cocycles n :=
  ⟨fun p q h => (congrArg (O.conj p q) (hx.1 p q h)).trans (map_zero _),
    (O.totalD_conjTotal x).trans ((congrArg O.conjTotal hx.2).trans (map_zero _))⟩

/-- The **conjugation** of the cohomology. -/
def conjMap (n : ℕ) : K.Cohomology n →ₛₗ[starRingEnd ℂ] K.Cohomology n :=
  Submodule.mapQ _ _ (O.conjTotal.restrict fun _ hx => O.conjTotal_mem_cocycles hx) <| by
    rintro x ⟨y, hy, hxy⟩
    exact ⟨O.conjTotal y, fun p q h => (congrArg (O.conj p q) (hy p q h)).trans (map_zero _), by
      rw [totalD_conjTotal, hxy]
      rfl⟩

end HodgeOperators

end FurtherNotions.WeightFiltration
