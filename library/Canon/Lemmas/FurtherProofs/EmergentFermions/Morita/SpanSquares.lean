/-
Squares between the images of two pseudofunctors.
-/
import Canon.Lemmas.Bicategory.OverNatural

/-!
# Squares between the images of two pseudofunctors

For pseudofunctors `P` and `F` to one bicategory and a 1-morphism from a value of `P` to a value of
`F` at either end, a 1-morphism `p` of the source of `P` and a 1-morphism `p'` of that of `F` may be
joined by a square `P p ≫ e' ≅ e ≫ F p'`. Such squares compose, and 2-morphisms of the two sources
that commute with them are closed under the operations of a bicategory. The laws of a transformation
between composites of `P` and `F` are statements of this kind.

* `CategoryTheory.Pseudofunctor.idSpan`, `CategoryTheory.Pseudofunctor.compSpan`: identities and
  composites.
* `CategoryTheory.Pseudofunctor.SpanCell`: pairs of 2-morphisms that commute with two squares.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open CategoryTheory.Pseudofunctor (OverCell)

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] (P : A ⥤ᵖ D) (F : B ⥤ᵖ D)
  {X Y Z W : A} {X' Y' Z' W' : B} {e : P.obj X ⟶ F.obj X'} {e' : P.obj Y ⟶ F.obj Y'}
  {e'' : P.obj Z ⟶ F.obj Z'} {e₃ : P.obj W ⟶ F.obj W'}

/-- The images of the 2-morphisms `s` and `t` commute with two squares. -/
def SpanCell {p q : X ⟶ Y} {p' q' : X' ⟶ Y'} (n : P.map p ≫ e' ≅ e ≫ F.map p')
    (m : P.map q ≫ e' ≅ e ≫ F.map q') (s : p ⟶ q) (t : p' ⟶ q') : Prop :=
  F.OverCell n m (P.map₂ s) t

/-- The square at identities. -/
def idSpan (e : P.obj X ⟶ F.obj X') : P.map (𝟙 X) ≫ e ≅ e ≫ F.map (𝟙 X') :=
  whiskerRightIso (P.mapId X) e ≪≫ F.idOver e

/-- The square at composites. -/
def compSpan {p : X ⟶ Y} {p' : X' ⟶ Y'} {q : Y ⟶ Z} {q' : Y' ⟶ Z'}
    (n : P.map p ≫ e' ≅ e ≫ F.map p') (m : P.map q ≫ e'' ≅ e' ≫ F.map q') :
    P.map (p ≫ q) ≫ e'' ≅ e ≫ F.map (p' ≫ q') :=
  whiskerRightIso (P.mapComp p q) e'' ≪≫ F.compOver n m

variable {P F}

/-- An isomorphism commutes with a square and the one along it. -/
theorem overCell_whiskerRightIso {z w : D} {x y : B} {a : z ⟶ F.obj x} {b : w ⟶ F.obj y}
    {u v : z ⟶ w} {p : x ⟶ y} (i : u ≅ v) (n : v ≫ b ≅ a ≫ F.map p) :
    F.OverCell (whiskerRightIso i b ≪≫ n) n i.hom (𝟙 p) := by
  simp [OverCell, LegsComm]

/-- The composition constraint commutes with the square at composites. -/
theorem overCell_compSpan {p : X ⟶ Y} {p' : X' ⟶ Y'} {q : Y ⟶ Z} {q' : Y' ⟶ Z'}
    (n : P.map p ≫ e' ≅ e ≫ F.map p') (m : P.map q ≫ e'' ≅ e' ≫ F.map q') :
    F.OverCell (compSpan P F n m) (F.compOver n m) (P.mapComp p q).hom (𝟙 _) :=
  overCell_whiskerRightIso (P.mapComp p q) (F.compOver n m)

/-- The unit constraint commutes with the square at identities. -/
theorem overCell_idSpan (e : P.obj X ⟶ F.obj X') :
    F.OverCell (idSpan P F e) (F.idOver e) (P.mapId X).hom (𝟙 _) :=
  overCell_whiskerRightIso (P.mapId X) (F.idOver e)

/-- The 2-morphisms to the square at identities. -/
theorem spanCell_idSpan_iff {p : X ⟶ X} {p' : X' ⟶ X'} {n : P.map p ≫ e ≅ e ≫ F.map p'}
    {s : p ⟶ 𝟙 X} {t : p' ⟶ 𝟙 X'} : SpanCell P F n (idSpan P F e) s t ↔
      LegsComm n (unitSquare e) (P.map₂ s ≫ (P.mapId X).hom) (F.map₂ t ≫ (F.mapId X').hom) := by
  rw [SpanCell, OverCell, LegsComm, LegsComm, ← cancel_mono (e ◁ (F.mapId X').hom)]
  simp [idSpan, idOver, unitSquare]

/-- The 2-morphisms to the square at composites. -/
theorem spanCell_compSpan_iff {o : X ⟶ Z} {o' : X' ⟶ Z'} {l : P.map o ≫ e'' ≅ e ≫ F.map o'}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {q : Y ⟶ Z} {q' : Y' ⟶ Z'}
    {n : P.map p ≫ e' ≅ e ≫ F.map p'} {m : P.map q ≫ e'' ≅ e' ≫ F.map q'} {s : o ⟶ p ≫ q}
    {t : o' ⟶ p' ≫ q'} : SpanCell P F l (compSpan P F n m) s t ↔ LegsComm l (sqVPaste n m)
      (P.map₂ s ≫ (P.mapComp p q).hom) (F.map₂ t ≫ (F.mapComp p' q').hom) := by
  rw [SpanCell, OverCell, LegsComm, LegsComm, ← cancel_mono (e ◁ (F.mapComp p' q').hom)]
  simp [compSpan, compOver]

namespace SpanCell

variable {p q r : X ⟶ Y} {p' q' r' : X' ⟶ Y'} {n : P.map p ≫ e' ≅ e ≫ F.map p'}
  {m : P.map q ≫ e' ≅ e ≫ F.map q'} {l : P.map r ≫ e' ≅ e ≫ F.map r'}

/-- The condition only depends on the values of the 2-morphisms. -/
theorem of_eq {s s' : p ⟶ q} {t t' : p' ⟶ q'} (h : SpanCell P F n m s t) (hs : s = s')
    (ht : t = t') : SpanCell P F n m s' t' :=
  hs ▸ ht ▸ h

/-- Composites. -/
theorem comp {s : p ⟶ q} {t : p' ⟶ q'} {s' : q ⟶ r} {t' : q' ⟶ r'}
    (h : SpanCell P F n m s t) (h' : SpanCell P F m l s' t') :
    SpanCell P F n l (s ≫ s') (t ≫ t') :=
  (OverCell.comp h h').of_eq (P.map₂_comp s s').symm rfl

/-- Inverses. -/
theorem inv {s : p ≅ q} {t : p' ≅ q'} (h : SpanCell P F n m s.hom t.hom) :
    SpanCell P F m n s.inv t.inv :=
  OverCell.inv (t := P.map₂Iso s) h

/-- Whiskering on the left. -/
theorem whiskerLeft {o : Z ⟶ X} {o' : Z' ⟶ X'} (k : P.map o ≫ e ≅ e'' ≫ F.map o') {s : p ⟶ q}
    {t : p' ⟶ q'} (h : SpanCell P F n m s t) :
    SpanCell P F (compSpan P F k n) (compSpan P F k m) (o ◁ s) (o' ◁ t) :=
  LegsComm.of_eq (OverCell.comp (overCell_compSpan k n) (OverCell.comp (OverCell.whiskerLeft k h)
    (OverCell.inv (t := P.mapComp o q) (s := Iso.refl _) (overCell_compSpan k m))))
    (P.map₂_whisker_left o s).symm (congrArg F.map₂ (by simp))

/-- Whiskering on the right. -/
theorem whiskerRight {o : Y ⟶ Z} {o' : Y' ⟶ Z'} {s : p ⟶ q} {t : p' ⟶ q'}
    (h : SpanCell P F n m s t) (k : P.map o ≫ e'' ≅ e' ≫ F.map o') :
    SpanCell P F (compSpan P F n k) (compSpan P F m k) (s ▷ o) (t ▷ o') :=
  LegsComm.of_eq (OverCell.comp (overCell_compSpan n k) (OverCell.comp (OverCell.whiskerRight h k)
    (OverCell.inv (t := P.mapComp q o) (s := Iso.refl _) (overCell_compSpan m k))))
    (P.map₂_whisker_right s o).symm (congrArg F.map₂ (by simp))

/-- The associators. -/
theorem associator_hom {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ W} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'}
    {c' : Z' ⟶ W'} (n : P.map a ≫ e' ≅ e ≫ F.map a') (m : P.map b ≫ e'' ≅ e' ≫ F.map b')
    (l : P.map c ≫ e₃ ≅ e'' ≫ F.map c') :
    SpanCell P F (compSpan P F (compSpan P F n m) l) (compSpan P F n (compSpan P F m l))
      (α_ a b c).hom (α_ a' b' c').hom :=
  LegsComm.of_eq (OverCell.comp (overCell_compSpan _ l)
    (OverCell.comp (OverCell.whiskerRight (overCell_compSpan n m) l)
      (OverCell.comp (OverCell.associator_hom n m l)
        (OverCell.comp (OverCell.whiskerLeft n
            (OverCell.inv (t := P.mapComp b c) (s := Iso.refl _) (overCell_compSpan m l)))
          (OverCell.inv (t := P.mapComp a (b ≫ c)) (s := Iso.refl _)
            (overCell_compSpan n (compSpan P F m l)))))))
    (P.map₂_associator a b c).symm (congrArg F.map₂ (by simp))

/-- The inverse associators. -/
theorem associator_inv {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ W} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'}
    {c' : Z' ⟶ W'} (n : P.map a ≫ e' ≅ e ≫ F.map a') (m : P.map b ≫ e'' ≅ e' ≫ F.map b')
    (l : P.map c ≫ e₃ ≅ e'' ≫ F.map c') :
    SpanCell P F (compSpan P F n (compSpan P F m l)) (compSpan P F (compSpan P F n m) l)
      (α_ a b c).inv (α_ a' b' c').inv :=
  inv (associator_hom n m l)

/-- The left unitors. -/
theorem leftUnitor_hom (n : P.map p ≫ e' ≅ e ≫ F.map p') :
    SpanCell P F (compSpan P F (idSpan P F e) n) n (λ_ p).hom (λ_ p').hom :=
  LegsComm.of_eq (OverCell.comp (overCell_compSpan _ n)
    (OverCell.comp (OverCell.whiskerRight (overCell_idSpan e) n) (OverCell.leftUnitor_hom n)))
    (P.map₂_left_unitor p).symm (congrArg F.map₂ (by simp))

/-- Commuting pastings of two squares. -/
theorem of_legsComm {V : A} {V' : B} {d : P.obj V ⟶ F.obj V'} {a : X ⟶ Y} {b : Y ⟶ Z}
    {a₁ : X ⟶ V} {b₁ : V ⟶ Z} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} {a₁' : X' ⟶ V'} {b₁' : V' ⟶ Z'}
    {n : P.map a ≫ e' ≅ e ≫ F.map a'} {m : P.map b ≫ e'' ≅ e' ≫ F.map b'}
    {n₁ : P.map a₁ ≫ d ≅ e ≫ F.map a₁'} {m₁ : P.map b₁ ≫ e'' ≅ d ≫ F.map b₁'}
    {s : a ≫ b ⟶ a₁ ≫ b₁} {t : a' ≫ b' ⟶ a₁' ≫ b₁'}
    (h : LegsComm (sqVPaste n m) (sqVPaste n₁ m₁)
      ((P.mapComp a b).inv ≫ P.map₂ s ≫ (P.mapComp a₁ b₁).hom)
      ((F.mapComp a' b').inv ≫ F.map₂ t ≫ (F.mapComp a₁' b₁').hom)) :
    SpanCell P F (compSpan P F n m) (compSpan P F n₁ m₁) s t :=
  LegsComm.of_eq (OverCell.comp (overCell_compSpan n m) (OverCell.comp (OverCell.of_legsComm h rfl)
    (OverCell.inv (t := P.mapComp a₁ b₁) (s := Iso.refl _) (overCell_compSpan n₁ m₁))))
    (by simp) (congrArg F.map₂ (by simp))

end SpanCell

end CategoryTheory.Pseudofunctor
