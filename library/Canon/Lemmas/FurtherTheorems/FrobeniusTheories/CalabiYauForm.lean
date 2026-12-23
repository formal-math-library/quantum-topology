/-
The linear form of a Calabi–Yau object of the Morita bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.SerreForm

/-!
# The linear form of a Calabi–Yau object of the Morita bicategory

A Calabi–Yau object of the Morita bicategory is an algebra `A` with duality data and a
trivialisation of its Serre automorphism. The trivialisation gives a symmetric linear form on `A`,
and the Morita context of a 1-cell of Calabi–Yau objects is compatible with the two forms.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.form P`: the linear form of the Calabi–Yau object `P`.

## Main statements

* `FurtherTheorems.FrobeniusTheories.isCompatible_form`: 1-cells of Calabi–Yau objects preserve the
  forms.
-/

universe u

open CategoryTheory Bicategory SymMonBicat Morita Morita.Alg2

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- The algebra of a Calabi–Yau object of the Morita bicategory. -/
def alg (P : (symMonBicat k).CalabiYauObject) : Alg2.{u} k :=
  P.dual.pair.left

/-- The linear form on the algebra of a Calabi–Yau object of the Morita bicategory. -/
def form (P : (symMonBicat k).CalabiYauObject) : (alg P).carrier →ₗ[k] k :=
  trivForm (A := alg P) (A' := P.dual.pair.right) (R := P.dual.evR) (E := P.dual.pair.ev)
    P.dual.adj P.triv

theorem form_mul_comm (P : (symMonBicat k).CalabiYauObject) (x y : (alg P).carrier) :
    form P (x * y) = form P (y * x) :=
  trivForm_mul_comm (A := alg P) (A' := P.dual.pair.right) (R := P.dual.evR) (E := P.dual.pair.ev)
    P.dual.adj P.triv x y

/-- The Morita context of a 1-cell of Calabi–Yau objects is compatible with the forms. -/
theorem isCompatible_form {P Q : (symMonBicat k).CalabiYauObject} (c : Context (alg P) (alg Q))
    (h : P.IsCompatible Q c.N) : c.IsCompatible (form P) (form Q) := by
  obtain ⟨hf, h⟩ := h
  obtain ⟨T⟩ := AdjointDualPair.nonempty_transportAlong (D := P.dual) (D' := Q.dual) hf
  rw [← T.serreNaturality_eq_serreNaturalityIso hf] at h
  refine Context.isCompatible_of_pairing (form_mul_comm Q) fun m₀ m => ?_
  exact trivForm_pairing (A' := P.dual.pair.right) (B' := Q.dual.pair.right)
    (R := P.dual.evR) (E := P.dual.pair.ev) (R' := Q.dual.evR) (E' := Q.dual.pair.ev) (g := T.right)
    c P.dual.adj Q.dual.adj T.evIso T.evRIso T.mate P.triv Q.triv h m₀ m

end FurtherTheorems.FrobeniusTheories
