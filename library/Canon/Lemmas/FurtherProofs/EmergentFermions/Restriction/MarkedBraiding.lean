/-
Half-braidings past marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Squares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Full

/-!
# Half-braidings past marked objects

Let `R` be a restriction of a monoidal bicategory `C`. An object `a` of `C` has a half-braiding past
the marked objects when it passes them, naturally for the 1-morphisms of the class and compatibly
with tensor products. All cells and laws are in `C`. For a marked object `a` these are the
half-braidings of `a` among marked objects.

## Main definitions

* `FurtherProofs.EmergentFermions.MarkedBraiding`: half-braidings past marked objects.
* `FurtherProofs.EmergentFermions.MarkedBraiding.ofHalfBraiding` and
  `FurtherProofs.EmergentFermions.MarkedBraiding.halfBraiding`: half-braidings among marked
  objects.
* `FurtherProofs.EmergentFermions.MarkedBraiding.Extension`: extensions to all 1-morphisms.
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

section Cocycle

variable {S : TensorAssociator M} (π : Pentagonator S) {a x y z : M}
  {hx : S.tensorObj a x ⟶ S.tensorObj x a} {hy : S.tensorObj a y ⟶ S.tensorObj y a}
  {hz : S.tensorObj a z ⟶ S.tensorObj z a}
  {hxy : S.tensorObj a (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) a}
  {hyz : S.tensorObj a (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) a}
  {hl : S.tensorObj a (S.tensorObj (S.tensorObj x y) z) ⟶
    S.tensorObj (S.tensorObj (S.tensorObj x y) z) a}
  {hr : S.tensorObj a (S.tensorObj x (S.tensorObj y z)) ⟶
    S.tensorObj (S.tensorObj x (S.tensorObj y z)) a}

/-- The first side of the cocycle law for single components and cells of a half-braiding. -/
def cocycleLeft
    (n : S.tensorHom (𝟙 a) (S.assocApp x y z) ≫ hr ≅ hl ≫ S.tensorHom (S.assocApp x y z) (𝟙 a))
    (r : S.assocApp a x (S.tensorObj y z) ≫ hr ≫ S.assocApp x (S.tensorObj y z) a ≅
      S.tensorHom hx (𝟙 (S.tensorObj y z)) ≫ S.assocApp x a (S.tensorObj y z) ≫
        S.tensorHom (𝟙 x) hyz) :
    S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z ≫ hl ≫
        S.assocApp (S.tensorObj x y) z a ≫ S.assocApp x y (S.tensorObj z a) ⟶
      S.tensorHom (S.tensorHom hx (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z) ≫
        S.assocApp x (S.tensorObj a y) z ≫ S.tensorHom (𝟙 x) (S.assocApp a y z) ≫
        S.tensorHom (𝟙 x) hyz ≫ S.tensorHom (𝟙 x) (S.assocApp y z a) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z ≫ hl) ◁
      (π.app x y z a).inv ⊗≫
    ((S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z) ◁ n.inv) ▷
      (S.assocApp x (S.tensorObj y z) a ≫ S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫
    (π.app a x y z).hom ▷ (hr ≫
      S.assocApp x (S.tensorObj y z) a ≫ S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫
    (S.assocApp (S.tensorObj a x) y z ◁ r.hom) ▷ S.tensorHom (𝟙 x) (S.assocApp y z a) ⊗≫
    (S.assocNat hx (𝟙 y) (𝟙 z) ≪≫ whiskerLeftIso _
        (S.tensorHomIso (Iso.refl hx) (S.tensorIdIso y z))).inv ▷
      (S.assocApp x a (S.tensorObj y z) ≫ S.tensorHom (𝟙 x) hyz ≫
        S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫
    (S.tensorHom (S.tensorHom hx (𝟙 y)) (𝟙 z) ◁ (π.app x a y z).inv) ▷
      (S.tensorHom (𝟙 x) hyz ≫ S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫ 𝟙 _

/-- The second side of the cocycle law for single components and cells of a half-braiding. -/
def cocycleRight
    (rxy : S.assocApp a x y ≫ hxy ≫ S.assocApp x y a ≅
      S.tensorHom hx (𝟙 y) ≫ S.assocApp x a y ≫ S.tensorHom (𝟙 x) hy)
    (ryz : S.assocApp a y z ≫ hyz ≫ S.assocApp y z a ≅
      S.tensorHom hy (𝟙 z) ≫ S.assocApp y a z ≫ S.tensorHom (𝟙 y) hz)
    (rl : S.assocApp a (S.tensorObj x y) z ≫ hl ≫ S.assocApp (S.tensorObj x y) z a ≅
      S.tensorHom hxy (𝟙 z) ≫ S.assocApp (S.tensorObj x y) a z ≫
        S.tensorHom (𝟙 (S.tensorObj x y)) hz) :
    S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z ≫ hl ≫
        S.assocApp (S.tensorObj x y) z a ≫ S.assocApp x y (S.tensorObj z a) ⟶
      S.tensorHom (S.tensorHom hx (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z) ≫
        S.assocApp x (S.tensorObj a y) z ≫ S.tensorHom (𝟙 x) (S.assocApp a y z) ≫
        S.tensorHom (𝟙 x) hyz ≫ S.tensorHom (𝟙 x) (S.assocApp y z a) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocApp a x y) (𝟙 z) ◁ rl.hom) ▷ S.assocApp x y (S.tensorObj z a) ⊗≫
    (S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.tensorHom hxy (𝟙 z) ≫
        S.assocApp (S.tensorObj x y) a z) ◁
      (whiskerRightIso (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl hz)) _ ≪≫
        S.assocNat (𝟙 x) (𝟙 y) hz).hom ⊗≫
    ((S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.tensorHom hxy (𝟙 z)) ◁
        (π.app x y a z).inv) ▷ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) hz) ⊗≫
    (S.tensorRightIso3 rxy z).hom ▷
      (S.assocApp x (S.tensorObj y a) z ≫ S.tensorHom (𝟙 x) (S.assocApp y a z) ≫
        S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) hz)) ⊗≫
    ((S.tensorHom (S.tensorHom hx (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z)) ◁
        (S.assocNat (𝟙 x) hy (𝟙 z)).hom) ▷
      (S.tensorHom (𝟙 x) (S.assocApp y a z) ≫ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) hz)) ⊗≫
    (S.tensorHom (S.tensorHom hx (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z) ≫
        S.assocApp x (S.tensorObj a y) z) ◁ (S.tensorLeftIso3 x ryz.symm).hom ⊗≫ 𝟙 _

end Cocycle

variable {MC : MonoidalBicategory M}

open Restriction

/-- A **half-braiding past marked objects**: an object passes the marked objects, naturally for the
1-morphisms of the class and compatibly with tensor products. -/
structure MarkedBraiding (R : Restriction.{x} MC) (a : M) where
  /-- The components. -/
  app {y : M} (s : R.Mark y) : MC.tensorObj a y ⟶ MC.tensorObj y a
  exists_equivalence {y : M} (s : R.Mark y) :
    ∃ e : Bicategory.Equivalence (MC.tensorObj a y) (MC.tensorObj y a), e.hom = app s
  /-- The squares at the 1-morphisms of the class. -/
  square {y z : M} {s : R.Mark y} {t : R.Mark z} {f : y ⟶ z} (hf : R.Mem s t f) :
    MC.tensorHom (𝟙 a) f ≫ app t ≅ app s ≫ MC.tensorHom f (𝟙 a)
  naturality {y z : M} {s : R.Mark y} {t : R.Mark z} {f g : y ⟶ z} (hf : R.Mem s t f)
    (hg : R.Mem s t g) (η : f ⟶ g) :
    LegsComm (square hf) (square hg) (leftMap₂ a η) (rightMap₂ η a)
  comp {y z z' : M} {s : R.Mark y} {t : R.Mark z} {r : R.Mark z'} {f : y ⟶ z} {g : z ⟶ z'}
    (hf : R.Mem s t f) (hg : R.Mem t r g) :
    LegsComm (sqVPaste (square hf) (square hg)) (square (R.comp_mem hf hg)) (leftComp a f g).inv
      (rightComp f g a).inv
  /-- The monoidality cells. -/
  monoidality {y z : M} (s : R.Mark y) (t : R.Mark z) :
    MC.assocApp a y z ≫ app (R.tensorMark s t) ≫ MC.assocApp y z a ≅
      MC.tensorHom (app s) (𝟙 z) ≫ MC.assocApp y a z ≫ MC.tensorHom (𝟙 y) (app t)
  monoidality_naturality {y y' z z' : M} {s : R.Mark y} {s' : R.Mark y'} {t : R.Mark z}
    {t' : R.Mark z'} {f : y ⟶ y'} {g : z ⟶ z'} (hf : R.Mem s s' f) (hg : R.Mem t t' g) :
    SquareComm
      (pasteNat (MC.assocNat (𝟙 a) f g)
        (pasteNat (square (R.tensor_mem hf hg)) (MC.assocNat f g (𝟙 a))))
      (pasteNat (MC.tensorNat (square hf) (idNat g))
        (pasteNat (MC.assocNat f (𝟙 a) g) (MC.tensorNat (idNat f) (square hg))))
      (monoidality s t).hom (monoidality s' t').hom
  cocycle {y z z' : M} (s : R.Mark y) (t : R.Mark z) (r : R.Mark z') :
    cocycleLeft MC.pentagonator (square (R.assoc_mem s t r)) (monoidality s (R.tensorMark t r)) =
      cocycleRight MC.pentagonator (monoidality s t) (monoidality t r)
        (monoidality (R.tensorMark s t) r)

variable {R : Restriction.{x} MC}

/-- An equivalence among marked objects is one below. -/
def Restriction.belowEquivalence {X Y : R.Obj} (e : Bicategory.Equivalence X Y) :
    Bicategory.Equivalence X.obj Y.obj where
  hom := Hom.hom e.hom
  inv := Hom.hom e.inv
  unit := isoBelow e.unit
  counit := isoBelow e.counit
  left_triangle := Iso.ext (congrArg (fun η => Cell.val η.hom) e.left_triangle)

namespace MarkedBraiding

/-- A half-braiding among marked objects is one past them. -/
def ofHalfBraiding {X : R.Obj} (h : TwoHalfBraiding R.monoidal X) : MarkedBraiding R X.obj where
  app {y} s := Hom.hom (h.app ⟨y, s⟩)
  exists_equivalence {y} s := by
    obtain ⟨e, he⟩ := h.isEquivalence ⟨y, s⟩
    exact ⟨belowEquivalence (R := R) e, congrArg Hom.hom he⟩
  square {y z} {s t f} hf := isoBelow (h.squares (x := ⟨y, s⟩) (x' := ⟨z, t⟩) ⟨f, hf⟩)
  naturality {y z} {s t f g} hf hg η := congrArg Cell.val
    (h.braid.naturality_naturality (a := ⟨y, s⟩) (b := ⟨z, t⟩) (f := ⟨f, hf⟩) (g := ⟨g, hg⟩) ⟨η⟩)
  comp {y z z'} {s t r f g} hf hg := congrArg Cell.val
    (h.braid.naturality_sqVPaste (a := ⟨y, s⟩) (b := ⟨z, t⟩) (c := ⟨z', r⟩) ⟨f, hf⟩ ⟨g, hg⟩)
  monoidality {y z} s t := isoBelow (h.monoidality ⟨y, s⟩ ⟨z, t⟩)
  monoidality_naturality {y y' z z'} {s s' t t' f g} hf hg := congrArg Cell.val
    (h.monoidality_naturality (x := ⟨y, s⟩) (x' := ⟨y', s'⟩) (y := ⟨z, t⟩) (y' := ⟨z', t'⟩)
      ⟨f, hf⟩ ⟨g, hg⟩)
  cocycle {y z z'} s t r := congrArg Cell.val (h.cocycle ⟨y, s⟩ ⟨z, t⟩ ⟨z', r⟩)

variable {a : M} (B : MarkedBraiding R a)

/-- A half-braiding of a marked object past marked objects, by 1-morphisms of the class, is one
among marked objects. -/
def halfBraiding (r : R.Mark a)
    (hB : ∀ {y : M} (s : R.Mark y), R.Mem (R.tensorMark r s) (R.tensorMark s r) (B.app s))
    (hB' : ∀ {y : M} (s : R.Mark y) (e : Bicategory.Equivalence (MC.tensorObj a y)
      (MC.tensorObj y a)), e.hom = B.app s → R.Mem (R.tensorMark s r) (R.tensorMark r s) e.inv) :
    TwoHalfBraiding R.monoidal ⟨a, r⟩ where
  braid := transOfSquares (F := tensorLeftBy R.monoidal.toTensorAssociator ⟨a, r⟩)
    (G := tensorRightBy R.monoidal.toTensorAssociator ⟨a, r⟩)
    (fun Y => ⟨B.app Y.mark, hB Y.mark⟩) (fun f => iso (B.square (Hom.mem f)))
    (fun {_ _ f g} η => Cell.ext (B.naturality (Hom.mem f) (Hom.mem g) (Cell.val η)))
    (fun f g => Cell.ext (B.comp (Hom.mem f) (Hom.mem g)))
  isEquivalence Y := by
    obtain ⟨e, he⟩ := B.exists_equivalence Y.mark
    exact ⟨R.equivalence (X := R.tensor.obj (⟨a, r⟩, Y)) (Y := R.tensor.obj (Y, ⟨a, r⟩)) e
      (he ▸ hB Y.mark) (hB' Y.mark e he), Hom.ext he⟩
  monoidality Y Z := iso (B.monoidality Y.mark Z.mark)
  monoidality_naturality f g := Cell.ext (B.monoidality_naturality (Hom.mem f) (Hom.mem g))
  cocycle Y Z W := Cell.ext (B.cocycle Y.mark Z.mark W.mark)

/-- Squares at **all** 1-morphisms between marked objects that extend those of a half-braiding,
natural and multiplicative. -/
structure Squares where
  /-- The squares. -/
  square {y z : M} (s : R.Mark y) (t : R.Mark z) (f : y ⟶ z) :
    MC.tensorHom (𝟙 a) f ≫ B.app t ≅ B.app s ≫ MC.tensorHom f (𝟙 a)
  square_eq {y z : M} {s : R.Mark y} {t : R.Mark z} {f : y ⟶ z} (hf : R.Mem s t f) :
    square s t f = B.square hf
  naturality {y z : M} (s : R.Mark y) (t : R.Mark z) {f g : y ⟶ z} (η : f ⟶ g) :
    LegsComm (square s t f) (square s t g) (leftMap₂ a η) (rightMap₂ η a)
  comp {y z z' : M} (s : R.Mark y) (t : R.Mark z) (r : R.Mark z') (f : y ⟶ z) (g : z ⟶ z') :
    LegsComm (sqVPaste (square s t f) (square t r g)) (square s r (f ≫ g)) (leftComp a f g).inv
      (rightComp f g a).inv

/-- An **extension of a half-braiding past marked objects to all 1-morphisms** between them. -/
structure Extension extends B.Squares where
  monoidality_naturality {y y' z z' : M} (s : R.Mark y) (s' : R.Mark y') (t : R.Mark z)
    (t' : R.Mark z') (f : y ⟶ y') (g : z ⟶ z') :
    SquareComm
      (pasteNat (MC.assocNat (𝟙 a) f g) (pasteNat
        (square (R.tensorMark s t) (R.tensorMark s' t') (MC.tensorHom f g))
          (MC.assocNat f g (𝟙 a))))
      (pasteNat (MC.tensorNat (square s s' f) (idNat g))
        (pasteNat (MC.assocNat f (𝟙 a) g) (MC.tensorNat (idNat f) (square t t' g))))
      (B.monoidality s t).hom (B.monoidality s' t').hom

variable {B}

/-- The extended half-braiding. -/
def Extension.full (q : B.Extension) : MarkedBraiding R.full a where
  app {y} s := B.app (y := y) s
  exists_equivalence s := B.exists_equivalence s
  square {y z s t f} _ := q.square (y := y) (z := z) s t f
  naturality _ _ η := q.naturality _ _ η
  comp _ _ := q.comp _ _ _ _ _
  monoidality s t := B.monoidality s t
  monoidality_naturality _ _ := q.monoidality_naturality _ _ _ _ _ _
  cocycle {y z z'} s t r := by
    have h := B.cocycle (y := y) (z := z) (z' := z') s t r
    rw [← q.square_eq] at h
    exact h

end MarkedBraiding

end FurtherProofs.EmergentFermions

end
