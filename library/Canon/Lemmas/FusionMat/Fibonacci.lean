/-
The Fibonacci categories: the matrix model on two labels with the Fibonacci fusion rules and
F-symbols.
-/
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Realization
import Canon.Lemmas.FSymbol.Fibonacci
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.FSymbol.Dual

/-!
# The Fibonacci categories

Over a field `k`, a solution `a` of `a² + a = 1` with a square root `b` gives F-symbols for the
Fibonacci fusion rules `τ ⊗ τ = 1 ⊕ τ` on the labels `0` (the unit) and `1` (the object `τ`):
the block `F^{τττ}_τ` is `[[a, b], [b, -a]]`, all other admissible entries are `1`. The matrix
model of `Canon.FusionMat.Monoidal` on these data is a fusion category with two simple objects.

* `FSymbol.Fibonacci.Datum k`: the parameters `(a, b)`.
* `FSymbol.Fibonacci.Fib d`: the category, with its linear and monoidal structure.
* `FSymbol.Fibonacci.Fib.realization d`: its two simple objects with the basis vectors of
  their fusion channels; it is unital, generates the category and has the F-symbols of `d`.
* `FSymbol.Fibonacci.Fib.isFusion d`: the category is a fusion category.
-/

universe v

namespace FSymbol.Fibonacci

open CategoryTheory MonoidalCategory Limits

/-- Parameters of a Fibonacci category over `k`: a solution `a` of `a² + a = 1` together with a
square root `b` of `a`. Over an algebraically closed field they describe all F-symbols for the
Fibonacci fusion rules that are invertible and normalised at the unit, up to gauge:
`FSymbol.Fibonacci.exists_datum_gauge_eq`. -/
structure Datum (k : Type v) [Field k] where
  /-- The entry `F^{τττ}_τ(1, 1)`. -/
  a : k
  /-- The entry `F^{τττ}_τ(1, τ)`. -/
  b : k
  b_mul_self : b * b = a
  a_mul_self_add : a * a + a = 1

variable {k : Type v} [Field k]

/-- The label `0` is a left unit for the Fibonacci fusion rules. -/
theorem fusion_zero_left (s u : Fin 2) : fusion 0 s u ↔ s = u := by
  revert s u
  decide

/-- The label `0` is a right unit for the Fibonacci fusion rules. -/
theorem fusion_zero_right (s u : Fin 2) : fusion s 0 u ↔ s = u := by
  revert s u
  decide

namespace Datum

variable (d : Datum k)

/-- The parameter `a` is not zero. -/
theorem a_ne_zero : d.a ≠ 0 := by
  intro h
  have := d.a_mul_self_add
  rw [h] at this
  simp at this

/-- The Fibonacci fusion rules and F-symbols satisfy the laws of a monoidal structure on the
matrix model, with the unit label `0`. -/
theorem coherent :
    FusionMat.Coherent fusion (fSymbol d.a d.b) (fSymbolInv d.a d.b) 0 :=
  ⟨supported _ _, pentagon _ _ d.b_mul_self d.a_mul_self_add,
    isInverse _ _ d.b_mul_self d.a_mul_self_add, normalized _ _, fusion_zero_left,
    fusion_zero_right⟩

end Datum

/-- The Fibonacci category with parameters `d`: the matrix model on the labels `0` (the unit
object) and `1` (the object `τ`), with the Fibonacci fusion rules and the F-symbols of `d`. -/
def Fib (_d : Datum k) : Type 1 :=
  FusionMat.Obj k (Fin 2)

namespace Fib

variable (d : Datum k)

noncomputable instance category : Category.{v} (Fib d) :=
  FusionMat.category

noncomputable instance preadditive : Preadditive (Fib d) :=
  FusionMat.preadditive

noncomputable instance linear : Linear k (Fib d) :=
  FusionMat.linear

noncomputable instance monoidalCategory : MonoidalCategory (Fib d) :=
  FusionMat.monoidalCategory fusion (fSymbol d.a d.b) (fSymbolInv d.a d.b) 0 d.coherent

instance monoidalPreadditiveB : MonoidalPreadditive (Fib d) :=
  FusionMat.monoidalPreadditiveB _ _ _ _ d.coherent

instance monoidalLinear : MonoidalLinear k (Fib d) :=
  FusionMat.monoidalLinear _ _ _ _ d.coherent

instance hasFiniteBiproducts : HasFiniteBiproducts (Fib d) :=
  FusionMat.hasFiniteBiproducts

/-- The simple object of the Fibonacci category with the label `s`: the unit object for `s = 0`
and the object `τ` for `s = 1`. -/
def obj (s : Fin 2) : Fib d :=
  FusionMat.unitObj s

/-- The realisation of the Fibonacci fusion rules in the Fibonacci category by its two simple
objects and the basis vectors of their fusion channels. -/
noncomputable def realization : Realization k (Fib d) fusion :=
  FusionMat.realization d.coherent

/-- The objects of the realisation are the two simple objects. -/
theorem realization_X (s : Fin 2) : (realization d).X s = obj d s :=
  rfl

/-- The F-symbols of the Fibonacci category in the bases of its fusion channels are the
F-symbols of its parameters. -/
theorem realization_fSymbol : (realization d).fSymbol = fSymbol d.a d.b :=
  FusionMat.realization_fSymbol d.coherent

/-- The realisation of the fusion rules in the Fibonacci category is unital. -/
theorem realization_isUnital : (realization d).IsUnital 0 (Iso.refl _) :=
  FusionMat.realization_isUnital d.coherent

/-- Every object of the Fibonacci category is a finite direct sum of copies of its two simple
objects. -/
theorem realization_generates : (realization d).Generates :=
  FusionMat.realization_generates d.coherent

/-- The Fibonacci category is rigid: each of its two simple objects is dual to itself. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory (Fib d)) := by
  have hinv : IsInverse fusion (realization d).fSymbol (fSymbolInv d.a d.b) :=
    (realization_fSymbol d) ▸ isInverse _ _ d.b_mul_self d.a_mul_self_add
  have hG : ∀ s : Fin 2, (realization d).fSymbolInv s s s s 0 0 = fSymbolInv d.a d.b s s s s 0 0 := by
    intro s
    apply (realization d).fSymbol_isInverse.eq_of_isInverse hinv <;> fin_cases s <;>
      simp [fusion]
  refine (realization d).nonempty_rigidCategory (realization_isUnital d)
    (realization_generates d) id Function.surjective_id (fun s => if s = 1 then d.a⁻¹ else 1)
    ?_ ?_
  · intro s
    rw [realization_fSymbol]
    fin_cases s <;> simp [fSymbol, fusion, d.a_ne_zero]
  · intro s
    rw [id, hG s]
    fin_cases s <;> simp [fSymbolInv, fSymbol, fusion, d.a_ne_zero]

/-- The Fibonacci category is a fusion category. -/
theorem isFusion : TensorCat.IsFusion k (Fib d) :=
  (realization d).isFusion (Iso.refl _) (realization_generates d) (nonempty_rigidCategory d)

end Fib

end FSymbol.Fibonacci
