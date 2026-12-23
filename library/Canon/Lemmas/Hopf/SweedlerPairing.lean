/-
The self-duality form of Sweedler's algebra.
-/
import Canon.Lemmas.Hopf.SweedlerForm

/-!
# The self-duality form of Sweedler's four-dimensional Hopf algebra

The form on `H₄` with the values `1`, `1`, `1`, `-1` at `(1, 1)`, `(1, g)`, `(g, 1)`, `(g, g)` and
`1`, `1`, `1`, `-1` at `(x, x)`, `(x, g x)`, `(g x, x)`, `(g x, g x)`, zero on the other pairs of
basis vectors, pairs `H₄` with itself.

* `Hopf.Sweedler.selfPairing`: the form.
* `Hopf.Sweedler.selfPairing_mul_left`, `selfPairing_mul_right`, `selfPairing_antipode`: it
  exchanges products with coproducts and makes the antipode self-adjoint.
-/

open TensorProduct Coalgebra

namespace Hopf.Sweedler

variable {R : Type*} [CommRing R]

variable (R) in
/-- The self-duality form. -/
noncomputable def selfPairing : Sweedler R →ₗ[R] Sweedler R →ₗ[R] R :=
  TensorProduct.curry (tensorCoeff (coeffOneLin + coeffGLin) coeffOneLin +
    tensorCoeff (coeffOneLin - coeffGLin) coeffGLin +
    (tensorCoeff (coeffXLin + coeffGXLin) coeffXLin +
      tensorCoeff (coeffXLin - coeffGXLin) coeffGXLin))

/-- The self-duality form is given in coordinates by its sixteen values. -/
@[simp] theorem selfPairing_apply (a b : Sweedler R) :
    selfPairing R a b = (a.coeffOne + a.coeffG) * b.coeffOne + (a.coeffOne - a.coeffG) * b.coeffG +
      ((a.coeffX + a.coeffGX) * b.coeffX + (a.coeffX - a.coeffGX) * b.coeffGX) := by
  simp [selfPairing]

/-- A product in the first argument. -/
theorem selfPairing_mul_left (g h l : Sweedler R) :
    selfPairing R (g * h) l =
      LinearMap.mul' R R (map (selfPairing R g) (selfPairing R h) (comul l)) := by
  induction l using induction_linear with
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | _ => (simp [Algebra.TensorProduct.one_def]; ring)

/-- A product in the second argument. -/
theorem selfPairing_mul_right (h g l : Sweedler R) :
    selfPairing R h (g * l) =
      LinearMap.mul' R R (map ((selfPairing R).flip g) ((selfPairing R).flip l) (comul h)) := by
  induction h using induction_linear with
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | _ => (simp [Algebra.TensorProduct.one_def]; ring)

/-- The antipode is self-adjoint. -/
theorem selfPairing_antipode (a b : Sweedler R) :
    selfPairing R (HopfAlgebra.antipode R a) b = selfPairing R a (HopfAlgebra.antipode R b) := by
  simp [antipode_apply]
  ring

end Hopf.Sweedler
