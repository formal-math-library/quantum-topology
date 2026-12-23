import Canon.Lemmas.Links3.Frobenius.Objects
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Basic
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Genus
import Canon.Published3.Frobenius.Handle
import Canon.Published3.Frobenius.Pairing

/-!
# Handles, pairings and transposes of Frobenius objects

An object with a monoid and a comonoid structure that satisfy the two Frobenius equations
(`Canon.IsFrobeniusObj`) is a Frobenius object in the sense of `CategoryTheory.FrobeniusObj`. Its
handle, its states of higher genus and its self-duality are the same in both settings, and so are
the transposes of the homomorphisms of Frobenius algebras.

## Main results

In the namespace `Published3.Links.FrobeniusHandle`:

* `handle_eq`, `genusState_eq`: handles and states of genus `g`.
* `exactPairing_eq`: the self-duality.
* `transpose_eq`: the transpose of a homomorphism.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Published3.Links.FrobeniusHandle

universe v u

section Object

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoid and comonoid structure with the two Frobenius equations as a Frobenius object. -/
abbrev frobeniusObj (X : C) [MonObj X] [ComonObj X] [Canon.IsFrobeniusObj X] : FrobeniusObj X where
  mul_comul := (Canon.IsFrobeniusObj.comul_left_mul X).symm
  mul_comul' := (Canon.IsFrobeniusObj.comul_right_mul X).symm

variable (X : C) [MonObj X] [ComonObj X] [Canon.IsFrobeniusObj X]

/-- **Handles.** The two handles of a Frobenius object are the same. -/
theorem handle_eq :
    letI := frobeniusObj X
    Canon.handle X = Frobenius.handle X :=
  rfl

/-- **States of genus `g`.** The unit followed by `g` handles is the state of genus `g`. -/
theorem genusState_eq (g : ℕ) :
    letI := frobeniusObj X
    Canon.genusState X g = Frobenius.genusState X g := by
  induction g with
  | zero => rfl
  | succ g ih => exact congrArg (· ≫ Canon.handle X) ih

/-- **Self-duality.** The coevaluation of the self-duality of a Frobenius object is its copairing,
and the evaluation is its pairing. -/
theorem exactPairing_eq :
    letI := frobeniusObj X
    letI := Canon.IsFrobeniusObj.exactPairing X
    η_ X X = Frobenius.copairing X ∧ ε_ X X = Frobenius.pairing X :=
  ⟨rfl, rfl⟩

end Object

/-- **Transposes.** The transpose of a homomorphism of Frobenius algebras, with the homomorphism in
the first argument of the pairing, is its transpose with the homomorphism in the second argument:
both are the inverse. -/
theorem transpose_eq {k : Type u} [CommRing k] {A B : Canon.FrobeniusAlgebra k} (f : A ⟶ B) :
    letI := frobeniusObj A.X
    letI := frobeniusObj B.X
    Canon.FrobeniusAlgebra.transpose f = Frobenius.transpose f.hom := by
  let := frobeniusObj A.X
  let := frobeniusObj B.X
  have hp : (f.hom ⊗ₘ f.hom) ≫ Frobenius.pairing B.X = Frobenius.pairing A.X := by
    rw [Frobenius.pairing, ← IsMonHom.mul_hom_assoc, IsComonHom.hom_counit]
    rfl
  have e : f.hom ▷ (A.X ⊗ A.X) ≫ B.X ◁ f.hom ▷ A.X ≫ (α_ B.X B.X A.X).inv =
      (α_ A.X A.X A.X).inv ≫ (f.hom ⊗ₘ f.hom) ▷ A.X := by
    simp [tensorHom_def]
  have h : f.hom ≫ Frobenius.transpose f.hom = 𝟙 A.X := by
    rw [Frobenius.transpose, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      reassoc_of% e, ← comp_whiskerRight_assoc, hp]
    have z := Frobenius.zigzag_right A.X
    rw [Frobenius.copairing, Frobenius.pairing, reassoc_of% z]
    simp
  rw [← Category.comp_id (Canon.FrobeniusAlgebra.transpose f), ← h, ← Category.assoc,
    Canon.FrobeniusAlgebra.transpose_comp, Category.id_comp]

end Published3.Links.FrobeniusHandle
