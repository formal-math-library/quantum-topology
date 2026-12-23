import Canon.Lemmas.InfinityCat.Operators.Monoidal

/-!
# Selections of lifts in a category of operators

A morphism over a given pointed map has that map as its selection, and a morphism into a tuple
lies over a map as soon as the selections of its components are right.

## Main results

* `InfinityCat.Operators.selection_of_isHomLift`: the selection of a lift.
* `InfinityCat.Operators.isHomLift_of_components`: the map below a morphism into a tuple.
-/

universe w u v

open CategoryTheory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- The selection of an operation over `φ` is `φ`. -/
theorem selection_of_isHomLift {a : E} {x : Colour P} {R : FinPtd.{w}}
    {φ : R ⟶ FinPtd.of.{w} 1} (f : a ⟶ x.1) (hf : P.IsHomLift φ f) :
    selection f = eqToHom (IsHomLift.domain_eq P φ f) ≫ φ := by
  simp [selection, IsHomLift.fac' P φ f]

/-- An operation with selection `φ` lies over `φ`. -/
theorem isHomLift_of_selection {a : E} {x : Colour P} {R : FinPtd.{w}}
    {φ : R ⟶ FinPtd.of.{w} 1} (f : a ⟶ x.1) (ha : P.obj a = R)
    (hf : selection f = eqToHom ha ≫ φ) : P.IsHomLift φ f := by
  refine IsHomLift.of_fac' P φ f ha x.2 ?_
  rw [← cancel_mono (eqToHom x.2)]
  simpa [selection] using hf

/-- A morphism into a tuple lies over `φ` if its components select the points that `φ` sends to
their places. -/
theorem isHomLift_of_components {n : ℕ} {a : E} {x : Fin n → Colour P} {π : ∀ i, a ⟶ (x i).1}
    (hπ : IsOperatorTuple P π) (ha : P.obj a = FinPtd.of n) {b : E} {R : FinPtd.{w}}
    (hb : P.obj b = R) {φ : R ⟶ FinPtd.of.{w} n} (h : b ⟶ a)
    (hh : ∀ i, selection (h ≫ π i) = eqToHom hb ≫ φ ≫ FinPtd.rho.{w} n i) :
    P.IsHomLift φ h := by
  refine IsHomLift.of_fac' P φ h hb ha ?_
  rw [← cancel_mono (eqToHom ha)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine FinPtd.hom_ext_rho fun i => ?_
  have e := hh i
  rw [selection_comp, selection_proj hπ ha i] at e
  simpa [Category.assoc] using e

end Operators

end InfinityCat
