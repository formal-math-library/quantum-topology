/-
Numbered coverings of a category, and the points of the spectrum over a free model.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FreeModel
import Mathlib.CategoryTheory.Elements

/-!
# Numbered coverings of a free model of the spectrum

A functor to the groupoid of the finite sets `{0, …, n}` is a covering of its source by numbered
finite sets. For a braided functor `E ⥤ F` the points of `Spec F` over a free model of `Spec E` are
such a covering.

## Main definitions

* `FurtherProofs.MultifusionClassification.Numbers`: the finite sets `{0, …, n}`.
* `FurtherProofs.MultifusionClassification.coveringMap`: the projection of a numbered covering, as
  a map of superspaces.
* `FurtherProofs.MultifusionClassification.Numbering`: the points of `Spec F` over a free model of
  `Spec E`, numbered.
-/

universe v u w

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

/-- The finite sets `{0, …, n}` and their bijections. -/
@[ext]
structure Numbers where
  /-- The last element. -/
  last : ℕ

namespace Numbers

instance : Groupoid Numbers where
  Hom S T := Fin (S.last + 1) ≃ Fin (T.last + 1)
  id _ := Equiv.refl _
  comp f g := f.trans g
  inv f := f.symm
  inv_comp f := f.symm_trans_self
  comp_inv f := f.self_trans_symm

/-- The elements. -/
def elements : Numbers ⥤ Type where
  obj S := Fin (S.last + 1)
  map f := ↾(Equiv.toFun f)

end Numbers

section Covering

variable {Q : Type w} [Category.{v} Q] (τ : IdInvolution Q) (s : Q ⥤ Numbers)
  (hs : ∀ q, s.map (τ.app q) = 𝟙 (s.obj q))

/-- The involution of a covering by numbered finite sets. -/
def coveringInvolution : IdInvolution (s ⋙ Numbers.elements).Elements where
  app x := ⟨τ.app x.1, congrArg (fun f : s.obj x.1 ⟶ s.obj x.1 => Equiv.toFun f x.2) (hs x.1)⟩
  naturality f := Subtype.ext (τ.naturality f.1)
  square x := Subtype.ext (τ.square x.1)

/-- The projection of a covering, as a map of superspaces. -/
noncomputable def coveringMap : (coveringInvolution τ s hs).superspace ⟶ τ.superspace :=
  IdInvolution.superspaceMap (CategoryOfElements.π (s ⋙ Numbers.elements)) fun _ => rfl

end Covering

/-- A small category in the universe of the spaces. -/
structure Lifted (P : Type u) : Type (u + 1) where
  /-- The object. -/
  down : P

instance (P : Type u) [SmallCategory P] : Category.{max 1 u} (Lifted P) where
  Hom X Y := ULift.{max 1 u} (X.down ⟶ Y.down)
  id X := ⟨𝟙 X.down⟩
  comp f g := ⟨f.down ≫ g.down⟩

/-- The functor back. -/
def lowered (P : Type u) [SmallCategory P] : Lifted P ⥤ P where
  obj X := X.down
  map f := f.down

/-- An involution in the universe of the spaces. -/
def liftedInvolution {P : Type u} [SmallCategory P] (τ : IdInvolution P) :
    IdInvolution (Lifted P) where
  app X := ⟨τ.app X.down⟩
  naturality f := ULift.ext _ _ (τ.naturality f.down)
  square X := ULift.ext _ _ (τ.square X.down)

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] (π : E ⥤ F) [π.Braided] [π.Additive] [π.Linear k]

/-- The points of `Spec F` over a model of `Spec E`, numbered. -/
structure Numbering (P : FreeModel k E) where
  /-- The numbers of the points in the fibres. -/
  sheets : P.Obj ⥤ Numbers
  /-- The parity does not move the points. -/
  map_parity (p : P.Obj) : sheets.map (P.parity.app p) = 𝟙 (sheets.obj p)
  /-- The points. -/
  point {p : P.Obj} (i : Fin ((sheets.obj p).last + 1)) :
    CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) (P.fiber.obj p)
  /-- They are different. -/
  eq_of_hom {p : P.Obj} {i j : Fin ((sheets.obj p).last + 1)} (f : point i ⟶ point j) : i = j
  /-- They are all the points. -/
  exists_hom {p : P.Obj} (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π)
    (P.fiber.obj p)) : ∃ i, Nonempty (x ⟶ point i)
  /-- They are natural. -/
  nonempty_map {p q : P.Obj} (f : p ⟶ q) (i : Fin ((sheets.obj p).last + 1)) :
    Nonempty ((CostructuredArrow.map (P.fiber.map f)).obj (point i) ⟶
      point (Equiv.toFun (sheets.map f) i))

/-- The involution of the points over a model. -/
abbrev Numbering.involution {P : FreeModel k E} (N : Numbering π P) :
    IdInvolution ((lowered P.Obj ⋙ N.sheets) ⋙ Numbers.elements).Elements :=
  coveringInvolution (liftedInvolution P.parity) (lowered P.Obj ⋙ N.sheets)
    fun q => N.map_parity q.down

end FurtherProofs.MultifusionClassification
