/-
Data of finite Cartan type with a given braiding matrix, and those of the quantum groups.
-/
import Canon.Published3.Hopf.CartanTypeDatum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring

/-!
# Data with a given braiding matrix

Every matrix of units that satisfies the Cartan condition for a Cartan matrix of finite type is the
braiding matrix of a datum of finite Cartan type over the root lattice.  For the matrix
`v ^ (i · j)` this is the datum of the quantum group.

## Main definitions

* `Published3.Links.CartanType.ofBraiding`: the datum with a given braiding matrix.
* `Published3.Links.CartanType.quantumGroupDatum`: the datum of a quantum group.
* `Published3.Links.CartanType.rationalDatum`: the datum of the quantum group at `v = 2`.
-/

namespace Published3.Links.CartanType

open _root_.QuantumGroup

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The character of the root lattice with the value `q i j` at the simple root `αᵢ`. -/
def rootCharacter (q : I → I → kˣ) (j : I) : Multiplicative (I → ℤ) →* kˣ where
  toFun w := ∏ i, q i j ^ w.toAdd i
  map_one' := by simp
  map_mul' w w' := by simp [zpow_add, Finset.prod_mul_distrib]

theorem rootCharacter_single (q : I → I → kˣ) (i j : I) :
    rootCharacter q j (.ofAdd (Pi.single i 1)) = q i j := by
  change ∏ l, q l j ^ (Pi.single i 1 : I → ℤ) l = q i j
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same, zpow_one]

/-- The datum over the root lattice with the braiding matrix `q`. -/
def ofBraiding (hC : C.IsFiniteType) (q : I → I → kˣ) (h1 : ∀ i, q i i ≠ 1)
    (hq : CartanCondition q C.cartan) : CartanTypeDatum k (Multiplicative (I → ℤ)) C where
  g i := .ofAdd (Pi.single i 1)
  χ := rootCharacter q
  isFiniteType := hC
  ne_one i := by rw [rootCharacter_single]; exact h1 i
  cartan i j := by
    simp only [DiagonalDatum.braiding, rootCharacter_single]
    exact hq i j

@[simp] theorem braiding_ofBraiding (hC : C.IsFiniteType) (q : I → I → kˣ) (h1 : ∀ i, q i i ≠ 1)
    (hq : CartanCondition q C.cartan) : (ofBraiding hC q h1 hq).braiding = q :=
  funext₂ (rootCharacter_single q)

omit [Fintype I] [DecidableEq I] in
/-- The matrix `v ^ (i · j)` satisfies the Cartan condition. -/
theorem cartanCondition_pairing (v : kˣ) :
    CartanCondition (fun i j => v ^ C.pairing i j) C.cartan := fun i j => by
  rw [← zpow_add, ← zpow_mul, CartanDatum.pairing, CartanDatum.pairing, CartanDatum.pairing,
    C.cartan_diag, ← C.symm i j]
  congr 1
  ring

/-- The **datum of a quantum group**, for a Cartan datum of finite type and a unit `v` with
`v ^ (i · i) ≠ 1` for all `i`. -/
def quantumGroupDatum (hC : C.IsFiniteType) (v : kˣ) (hv : ∀ i, v ^ C.pairing i i ≠ 1) :
    CartanTypeDatum k (Multiplicative (I → ℤ)) C :=
  ofBraiding hC (fun i j => v ^ C.pairing i j) hv (cartanCondition_pairing v)

omit [DecidableEq I] [Fintype I] in
theorem two_zpow_pairing_ne_one (i : I) :
    Units.mk0 (2 : ℚ) two_ne_zero ^ C.pairing i i ≠ 1 := fun h => by
  have h1 := congrArg Units.val h
  rw [Units.val_zpow_eq_zpow_val, CartanDatum.pairing, C.cartan_diag, zpow_mul, zpow_natCast,
    Units.val_mk0, Units.val_one, zpow_two, ← pow_two] at h1
  exact absurd h1 (one_lt_pow₀ (one_lt_pow₀ one_lt_two (C.d_pos i).ne') two_ne_zero).ne'

/-- The datum of the quantum group at `v = 2`, over the rational numbers. -/
def rationalDatum (hC : C.IsFiniteType) : CartanTypeDatum ℚ (Multiplicative (I → ℤ)) C :=
  quantumGroupDatum hC (Units.mk0 2 two_ne_zero) two_zpow_pairing_ne_one

end Published3.Links.CartanType
