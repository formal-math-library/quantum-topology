/-
Invertible and non-invertible simple objects of three families of fusion categories: the
Tambara–Yamagami categories, the Fibonacci categories and `SU(2)₄`.
-/
import Canon.Lemmas.FSymbol.Invertible
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.FusionMat.SU2Four
import Canon.Lemmas.TambaraYamagami.Model

/-!
# Invertible simple objects of some fusion categories

* Tambara–Yamagami categories `TY(A, χ, τ)`: the objects `a ∈ A` are invertible
  (`TambaraYamagami.isInvertible_X_some`); the object `m` is invertible when `A` is trivial
  (`TambaraYamagami.isInvertible_X_none`) and is not invertible when `A` has at least two
  elements (`TambaraYamagami.not_isInvertible_X_none`).
* Fibonacci categories: the object `τ` is not invertible
  (`FSymbol.Fibonacci.Fib.not_isInvertible_obj_one`).
* `SU(2)₄`: the objects with the labels `1` and `2` (spins `1/2` and `1`) are not invertible
  (`FSymbol.SU2Four.Model.not_isInvertible_obj_one`, `not_isInvertible_obj_two`).
-/

open CategoryTheory MonoidalCategory TensorCat FSymbol

universe w x

namespace TambaraYamagami

variable {k : Type w} [Field k] {A : Type x} [CommGroup A] [Fintype A] [DecidableEq A]

/-- In a Tambara–Yamagami category the simple object of a group element `a` is invertible,
with inverse the object of `a⁻¹`. -/
theorem isInvertible_X_some (d : Datum k A) (a : A) :
    IsInvertible ((realization d).X (some a)) := by
  refine (realization d).isInvertible_X (e := some 1) (Iso.refl _) (s' := some a⁻¹) ?_ ?_ ?_ ?_
  · exact congrArg some (mul_inv_cancel a).symm
  · intro u hu
    exact hu.trans (congrArg some (mul_inv_cancel a))
  · exact congrArg some (inv_mul_cancel a).symm
  · intro u hu
    exact hu.trans (congrArg some (inv_mul_cancel a))

/-- In the Tambara–Yamagami category of a group with one element the object `m` is
invertible: its tensor square is the unit object. -/
theorem isInvertible_X_none (d : Datum k A) (hA : Fintype.card A = 1) :
    IsInvertible ((realization d).X none) := by
  have hs : ∀ a : A, a = 1 := fun a => (Fintype.card_le_one_iff.1 hA.le) a 1
  have h1 : fusion (A := A) none none (some 1) := Option.some_ne_none _
  have hu : ∀ u, fusion (A := A) none none u → u = some 1 := by
    rintro (_ | a) hu
    · exact absurd rfl hu
    · rw [hs a]
  exact (realization d).isInvertible_X (e := some 1) (Iso.refl _) (s' := none) h1 hu h1 hu

/-- In the Tambara–Yamagami category of a group with at least two elements the object `m` is
not invertible: its tensor square has a channel for each element of the group. -/
theorem not_isInvertible_X_none (d : Datum k A) (hA : 1 < Fintype.card A) :
    ¬ IsInvertible ((realization d).X none) := by
  obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card hA 1
  have := isFusion d
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (TY d).1)
  have := IsMultitensor.monoidalLinear (k := k) (C := (TY d).1)
  exact (realization d).not_isInvertible_X (s := none) (t := none) (u := some 1) (u' := some a)
    (Option.some_ne_none _) (Option.some_ne_none _) (fun h => ha (Option.some_injective _ h).symm)

end TambaraYamagami

namespace FSymbol.Fibonacci.Fib

variable {k : Type w} [Field k] (d : Datum k)

/-- In a Fibonacci category the object `τ` is not invertible: `τ ⊗ τ` has the two channels
`1` and `τ`. -/
theorem not_isInvertible_obj_one : ¬ IsInvertible (obj d 1) :=
  (realization d).not_isInvertible_X (s := 1) (t := 1) (u := 0) (u' := 1)
    (by decide) (by decide) (by decide)

end FSymbol.Fibonacci.Fib

namespace FSymbol.SU2Four.Model

/-- In `SU(2)₄` the object of spin `1/2` is not invertible: its tensor square has the two
channels of spins `0` and `1`. -/
theorem not_isInvertible_obj_one : ¬ IsInvertible (obj 1) :=
  realization.not_isInvertible_X (s := 1) (t := 1) (u := 0) (u' := 2)
    (by decide) (by decide) (by decide)

/-- In `SU(2)₄` the object of spin `1` is not invertible: its tensor square has the channels of
spins `0` and `1`. -/
theorem not_isInvertible_obj_two : ¬ IsInvertible (obj 2) :=
  realization.not_isInvertible_X (s := 2) (t := 2) (u := 0) (u' := 2)
    (by decide) (by decide) (by decide)

end FSymbol.SU2Four.Model
