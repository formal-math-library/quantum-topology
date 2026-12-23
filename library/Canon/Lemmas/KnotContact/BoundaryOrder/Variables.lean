/-
The variables `U / λ` and `U / μ` in the coefficients of the Legendrian algebra.
-/
import Canon.KnotContact.ConormalDGA
import Canon.Lemmas.NgDGA.Backwards

/-!
# The variables `U / λ` and `U / μ`

The boundary of a disc can be run in both directions.  The words of the negative chords for the two
directions are each other backwards, and the exponents of `λ`, `μ` and `U` for one direction are
those of `U / λ`, `U / μ` and `U` for the other.

* `Supplements.turnExponents`, `Supplements.turnVariables`: the change of the variables.
* `Supplements.turnWords`: the words read backwards, with the variables changed.
* `Supplements.reverseWords`: the words read backwards.
-/

noncomputable section

namespace Supplements

open KnotContact

/-- The exponents of `U / λ`, `U / μ` and `U` in the monomial with the exponents `m` of `λ`, `μ` and
`U`. -/
def turnExponents (m : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![-m 0, -m 1, m 2 + m 0 + m 1]

/-- The two changes are inverse to each other. -/
@[simp]
theorem turnExponents_turnExponents (m : Fin 3 → ℤ) : turnExponents (turnExponents m) = m := by
  ext i
  fin_cases i <;> simp [turnExponents, add_assoc]

/-- `λ` becomes `U / λ`, `μ` becomes `U / μ` and `U` stays. -/
def turnVariables : Coefficient →+* Coefficient :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := fun v : Fin 3 →₀ ℤ => Finsupp.equivFunOnFinite.symm (turnExponents v)
      map_zero' := by ext i; fin_cases i <;> simp [turnExponents]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [turnExponents] <;> ring }

/-- The change on monomials. -/
@[simp]
theorem turnVariables_single (m : Fin 3 → ℤ) (r : ℤ) :
    turnVariables (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm m) r) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (turnExponents m)) r := by
  simp [turnVariables, AddMonoidAlgebra.mapDomainRingHom]

/-- The change is an involution. -/
@[simp]
theorem turnVariables_turnVariables (x : Coefficient) : turnVariables (turnVariables x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    obtain ⟨m, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective v
    simp

variable {X : Type*}

/-- The words are read backwards, with `U / λ` and `U / μ` in place of `λ` and `μ`. -/
abbrev turnWords : FreeAlgebra Coefficient X →ₛₗ[turnVariables] FreeAlgebra Coefficient X :=
  backwards turnVariables

/-- Doing it twice gives the same element back. -/
@[simp]
theorem turnWords_turnWords (p : FreeAlgebra Coefficient X) : turnWords (turnWords p) = p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The words are read backwards. -/
abbrev reverseWords : FreeAlgebra Coefficient X →ₗ[Coefficient] FreeAlgebra Coefficient X :=
  backwards (RingHom.id Coefficient)

/-- Doing it twice gives the same element back. -/
@[simp]
theorem reverseWords_reverseWords (p : FreeAlgebra Coefficient X) :
    reverseWords (reverseWords p) = p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The words may be reversed before or after the change of the variables. -/
theorem turnWords_reverseWords (p : FreeAlgebra Coefficient X) :
    turnWords (reverseWords p) = reverseWords (turnWords p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end Supplements
