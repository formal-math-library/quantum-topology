/-
Opposite marks.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.MarkedBraiding

/-!
# Opposite marks

Let `R` be a restriction of a linear monoidal bicategory in which every mark has an opposite one, so
that every 1-morphism between marked objects is the sum of an even one, which belongs to the class,
and of an odd one, which belongs to it for the opposite mark of its target. A half-braiding past
marked objects whose components at opposite marks are identified extends to all 1-morphisms.

## Main definitions

* `FurtherProofs.EmergentFermions.Restriction.Parity`: opposite marks.
* `FurtherProofs.EmergentFermions.MarkedBraiding.OddFamily`: the identified components.
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] [∀ a b : M, Preadditive (a ⟶ b)]
  {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- **Opposite marks.** Every mark has opposite ones. A 1-morphism between marked objects is the sum
of one of the class and of one that belongs to it for an opposite mark of its target. -/
structure Restriction.Parity (R : Restriction.{x} MC) where
  /-- Two marks of an object are opposite. -/
  Opposite {y : M} : R.Mark y → R.Mark y → Prop
  exists_opposite {y : M} (s : R.Mark y) : ∃ s', Opposite s s'
  symm {y : M} {s s' : R.Mark y} : Opposite s s' → Opposite s' s
  mem {y z : M} {s s' : R.Mark y} {t t' : R.Mark z} {f : y ⟶ z} : Opposite s s' → Opposite t t' →
    R.Mem s t f → R.Mem s' t' f
  tensor_left {y z : M} {s s' : R.Mark y} (h : Opposite s s') (t : R.Mark z) :
    Opposite (R.tensorMark s t) (R.tensorMark s' t)
  tensor_right {y z : M} (s : R.Mark y) {t t' : R.Mark z} (h : Opposite t t') :
    Opposite (R.tensorMark s t) (R.tensorMark s t')
  exists_parts {y z : M} (s : R.Mark y) {t t' : R.Mark z} (h : Opposite t t') (f : y ⟶ z) :
    ∃ (f₀ f₁ : y ⟶ z) (i₀ : f₀ ⟶ f) (p₀ : f ⟶ f₀) (i₁ : f₁ ⟶ f) (p₁ : f ⟶ f₁),
      R.Mem s t f₀ ∧ R.Mem s t' f₁ ∧ p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 f
  eq_zero {y z : M} {s : R.Mark y} {t t' : R.Mark z} {f g : y ⟶ z} : Opposite t t' →
    R.Mem s t f → R.Mem s t' g → ∀ η : f ⟶ g, η = 0

namespace MarkedBraiding

variable {a : M} (B : MarkedBraiding R a)

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- 2-morphisms between the components of a half-braiding at different marks of two objects are
**pasted** to one at their tensor product when the monoidality cells commute with them. -/
def IsPasted {y z : M} {s s' : R.Mark y} {t t' : R.Mark z} (η : B.app s ⟶ B.app s')
    (θ : B.app t ⟶ B.app t') (ι : B.app (R.tensorMark s t) ⟶ B.app (R.tensorMark s' t')) : Prop :=
  MC.assocApp a y z ◁ ι ▷ MC.assocApp y z a ≫ (B.monoidality s' t').hom =
    (B.monoidality s t).hom ≫ rightMap₂ η z ▷ _ ≫ _ ◁ _ ◁ leftMap₂ y θ

/-- **Identified components at opposite marks**, naturally and compatibly with tensor products. -/
structure OddFamily (P : R.Parity) where
  /-- The identifications. -/
  iso {y : M} {s s' : R.Mark y} : P.Opposite s s' → (B.app s ≅ B.app s')
  iso_symm {y : M} {s s' : R.Mark y} (h : P.Opposite s s') : (iso h).symm = iso (P.symm h)
  naturality {y z : M} {s s' : R.Mark y} {t t' : R.Mark z} (hs : P.Opposite s s')
    (ht : P.Opposite t t') {f : y ⟶ z} (hf : R.Mem s t f) :
    SquareComm (B.square hf) (B.square (P.mem hs ht hf)) (iso hs).hom (iso ht).hom
  monoidality_left {y z : M} {s s' : R.Mark y} (h : P.Opposite s s') (t : R.Mark z) :
    B.IsPasted (iso h).hom (𝟙 (B.app t)) (iso (P.tensor_left h t)).hom
  monoidality_right {y z : M} (s : R.Mark y) {t t' : R.Mark z} (h : P.Opposite t t') :
    B.IsPasted (𝟙 (B.app s)) (iso h).hom (iso (P.tensor_right s h)).hom

section Unit

variable {P : R.Parity} {u : R.Mark MC.tensorUnit.unit} (hu : P.Opposite R.unitMark u)
  (ν : B.app R.unitMark ⟶ B.app u) {y : M} {s s' : R.Mark y} (h : P.Opposite s s')
  (e : B.app s ⟶ B.app s')

/-- A 2-morphism `ν` between the components at the two marks of the unit, tensored with an object on
the right and **carried along the left unitor**. -/
def IsCarriedLeft : Prop :=
  ∃ l : B.app (R.tensorMark R.unitMark s) ⟶ B.app (R.tensorMark u s), B.IsPasted ν (𝟙 _) l ∧
    SquareComm (B.square (R.left_mem s)) (B.square (P.mem (P.tensor_left hu s) h (R.left_mem s))) l
      e

/-- A 2-morphism `ν` between the components at the two marks of the unit, tensored with an object on
the left and **carried along the right unitor**. -/
def IsCarriedRight : Prop :=
  ∃ r : B.app (R.tensorMark s R.unitMark) ⟶ B.app (R.tensorMark s u), B.IsPasted (𝟙 _) ν r ∧
    SquareComm (B.square (R.right_mem s)) (B.square (P.mem (P.tensor_right s hu) h (R.right_mem s)))
      r e

end Unit

variable {B}

/-- Squares at all 1-morphisms **extend** an odd family when those at the identities between
opposite marks are its identifications. -/
def Squares.Extends {P : R.Parity} (q : B.Squares) (ν : B.OddFamily P) : Prop :=
  ∀ {y : M} {s s' : R.Mark y} (h : P.Opposite s s'),
    SquareComm (q.square s s (𝟙 y)) (q.square s' s (𝟙 y)) (ν.iso h).hom (𝟙 (B.app s))

end MarkedBraiding

end FurtherProofs.EmergentFermions

end
