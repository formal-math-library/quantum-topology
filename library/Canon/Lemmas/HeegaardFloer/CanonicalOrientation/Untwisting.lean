/-
Complexes with a free action of a lattice and their quotients.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# From twisted to untwisted complexes

For a canonical system of orientations the complex `CF^∞` with totally twisted coefficients has the
homology `ℤ[U, U⁻¹]`.  It has a free action of the lattice `H¹(Y; ℤ)`, and the complex `CF^∞` of any
other system of orientations is its quotient, with signs.  Here this situation is described without
reference to diagrams.

## Main definitions

* `HeegaardFloer.Untwisting χ κ δ U d T`: the complex `d` is such a quotient of the complex `δ`.
* `HeegaardFloer.Kills d T a`: the polynomial `a` in `T` is zero on the homology of `d`.

This file contains definitions only.
-/

open Finsupp
open scoped Polynomial

noncomputable section

namespace HeegaardFloer

variable {V W : Type*} {b : ℕ}

/-- A complex `δ` on a basis `V`, on which `U` and, freely, the lattice `ℤ^b` act, and the complex
`d` on the orbits `W`, on which `T` acts as `U`.  The homology of `δ` is the group of Laurent
polynomials, `U` acting as the variable and `g` as its power `κ g`.  An element `v` of the basis
goes to its orbit times the sign `ε v`, and `g` changes the sign by the character `χ`. -/
structure Untwisting (χ : Multiplicative (Fin b → ℤ) →* ℤˣ) (κ : (Fin b → ℤ) →+ ℤ)
    (δ : Module.End ℤ (V →₀ ℤ)) (U : V → V) (d : Module.End ℤ (W →₀ ℤ)) (T : W → W) where
  /-- The action of the lattice. -/
  act : (Fin b → ℤ) → V → V
  /-- Zero acts as the identity. -/
  act_zero : act 0 = id
  /-- Sums act as composites. -/
  act_add : ∀ g g', act (g + g') = act g ∘ act g'
  /-- The action is free. -/
  free : ∀ g v, act g v = v → g = 0
  /-- The action commutes with `U`. -/
  act_U : ∀ g, act g ∘ U = U ∘ act g
  /-- The square of the differential is zero. -/
  square : δ ∘ₗ δ = 0
  /-- The differential commutes with the action. -/
  differential_act : ∀ g x, δ (mapDomain (act g) x) = mapDomain (act g) (δ x)
  /-- The differential commutes with `U`. -/
  differential_U : ∀ x, δ (mapDomain U x) = mapDomain U (δ x)
  /-- The class of a cycle, a Laurent polynomial. -/
  value : LinearMap.ker δ →ₗ[ℤ] (ℤ →₀ ℤ)
  /-- Every Laurent polynomial is the class of a cycle. -/
  value_surjective : Function.Surjective value
  /-- The class is zero exactly for boundaries. -/
  value_eq_zero : ∀ x, value x = 0 ↔ (x : V →₀ ℤ) ∈ LinearMap.range δ
  /-- `U` acts as the variable. -/
  value_U : ∀ x y : LinearMap.ker δ, (y : V →₀ ℤ) = mapDomain U (x : V →₀ ℤ) →
    value y = mapDomain (· + 1) (value x)
  /-- The lattice acts by powers of the variable. -/
  value_act : ∀ g, ∀ x y : LinearMap.ker δ, (y : V →₀ ℤ) = mapDomain (act g) (x : V →₀ ℤ) →
    value y = mapDomain (· + κ g) (value x)
  /-- The orbit. -/
  orbit : V → W
  /-- All of `W` are orbits. -/
  orbit_surjective : Function.Surjective orbit
  /-- The elements of an orbit. -/
  orbit_eq : ∀ v v', orbit v = orbit v' ↔ ∃ g, v' = act g v
  /-- `U` acts on the orbits as `T`. -/
  orbit_U : ∀ v, orbit (U v) = T (orbit v)
  /-- The sign of an element of the basis. -/
  sign : V → ℤˣ
  /-- The lattice changes the signs by the character. -/
  sign_act : ∀ g v, sign (act g v) = χ (.ofAdd g) * sign v
  /-- `U` keeps the signs. -/
  sign_U : ∀ v, sign (U v) = sign v
  /-- The differential on the orbits. -/
  differential_orbit : ∀ v, d (single (orbit v) (sign v : ℤ)) =
    (δ (single v 1)).sum fun u n => single (orbit u) (n * sign u)

/-- The polynomial `a` in `T` is zero on the homology of `d`. -/
def Kills (d : Module.End ℤ (W →₀ ℤ)) (T : W → W) (a : ℤ[X]) : Prop :=
  ∀ x, d x = 0 → Polynomial.aeval (lmapDomain ℤ ℤ T) a x ∈ LinearMap.range d

end HeegaardFloer

end
