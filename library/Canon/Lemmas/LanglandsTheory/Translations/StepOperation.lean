import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# The operations of successive steps at one label

The convolution of `p + 1` steps with one label as an operation, and its part at the output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.Translations.stepsOperation p`: the operation.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all)

namespace LanglandsTheory.Translations

/-- **The convolution of `p + 1` steps with one label.** -/
abbrev stepsOperation (p : ℕ) : FactorisationOperation.{u + 1} :=
  ⟨steps (p + 1), steps 1, stepsMap (all (p + 1)) (surjective_all p), (0 : Fin 1)⟩

/-- Its output is of Hecke kind. -/
theorem isHecke_stepsOperation (p : ℕ) :
    (FactorisationOperation.colour (stepsOperation.{u} p)).isHecke = true :=
  rfl

/-- The part at the output is of Hecke kind. -/
theorem isHecke_outputPart (p : ℕ) :
    (FactorisationOperation.colour (Hecke.outputPart (stepsOperation.{u} p))).isHecke = true :=
  rfl

instance (p : ℕ) : Subsingleton (FactorisationOperation.Label (stepsOperation.{u} p)) :=
  inferInstanceAs (Subsingleton (Fin 1))

instance (p : ℕ) :
    Subsingleton (FactorisationOperation.Label (Hecke.outputPart (stepsOperation.{u} p))) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- Every input is a step. -/
theorem heckeInputs_stepsOperation (p : ℕ) :
    FactorisationOperation.heckeInputs (stepsOperation.{u} p) = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨rfl, rfl⟩

/-- Steps precede later ones. -/
theorem precedes_stepsOperation {p : ℕ} {a b : Fin (p + 1)} (h : a < b) :
    FactorisationOperation.Precedes (stepsOperation.{u} p) a b :=
  ⟨(0 : Fin 1), rfl, rfl, h⟩

end LanglandsTheory.Translations

end
