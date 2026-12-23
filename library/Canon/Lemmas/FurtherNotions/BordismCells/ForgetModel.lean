/-
Models in a bicategory of bordisms, read in the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.DerivedCells

/-!
# Models in a bicategory of bordisms, read in the bordism bicategory

Let the cells of a symmetric monoidal bicategory `M` be bordisms (`BordismB.MonoidalCells`), and let
`φ` be a model of a presentation in `M`.  The manifolds, bordisms and classes of its values are a
model of the same presentation in `BordismB.BordismBicat m`, and the value of every paragraph in
`M` is read as its value there.  Generators may form types of any size, so this holds for the
presentation of `M` by all its cells.

## Main definitions

* `FurtherNotions.BordismCells.sentenceCmp`: the bordism of the value of a sentence is its value.
* `FurtherNotions.BordismCells.forgetModel`: the model in the bordism bicategory.

## Main results

* `FurtherNotions.BordismCells.forwards_paragraph`: the class of the value of a paragraph is its value.
-/

universe u

open CategoryTheory Bicategory BordismB
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherNotions.BordismCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {G₀ : Type u} (o : G₀ → M.carrier)

include K in
/-- The manifold of the value of a word is the value of the word in the bordism bicategory. -/
theorem obj_evalWord :
    ∀ w : FreeMonoidalCategory G₀,
      obj (M.evalWord o w) = (BordismBicat m).evalWord (fun x => obj (o x)) w
  | .of _ => rfl
  | .unit => K.obj_unit_eq
  | .tensor a b => K.obj_tensor_eq (obj_evalWord a) (obj_evalWord b)

/-- The bordism of the value of a structure symbol is its value in the bordism bicategory. -/
def symbolCmp : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b),
    K.bord (obj_evalWord K o a) (obj_evalWord K o b) (M.evalSymbolHom o x) ≅
      (BordismBicat m).evalSymbolHom (fun x => obj (o x)) x
  | _, _, .id a => K.idIso (obj_evalWord K o a)
  | _, _, .assoc a b c =>
      K.assocCmp (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
  | _, _, .leftUnitor a => K.leftUnitorCmp (obj_evalWord K o a)
  | _, _, .rightUnitor a => K.rightUnitorInvCmp (obj_evalWord K o a)
  | _, _, .braid a b => K.braidCmp (obj_evalWord K o a) (obj_evalWord K o b)

/-- The bordism of the value of the formal inverse of a structure symbol is its value in the bordism
bicategory. -/
def symbolInvCmp : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b),
    K.bord (obj_evalWord K o b) (obj_evalWord K o a) (M.evalSymbolInv o (fun _ => 𝟙 _) x) ≅
      (BordismBicat m).evalSymbolInv (fun x => obj (o x)) (fun _ => 𝟙 _) x
  | _, _, .id a => K.idIso (obj_evalWord K o a)
  | _, _, .assoc a b c =>
      K.assocInvCmp (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
  | _, _, .leftUnitor a => K.leftUnitorInvCmp (obj_evalWord K o a)
  | _, _, .rightUnitor a => K.rightUnitorCmp (obj_evalWord K o a)
  | _, _, .braid a b => K.braidInvCmp (obj_evalWord K o a) (obj_evalWord K o b)

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (v : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord o a ⟶ M.evalWord o b))

/-- The value of a generating 1-morphism in the bordism bicategory: the bordism of its value. -/
abbrev genHom {a b : FreeMonoidalCategory G₀} (e : G₁ a b) :
    (BordismBicat m).evalWord (fun x => obj (o x)) a ⟶
      (BordismBicat m).evalWord (fun x => obj (o x)) b :=
  K.bord (obj_evalWord K o a) (obj_evalWord K o b) (v e)

/-- The bordism of the value of a sentence is its value in the bordism bicategory. -/
def sentenceCmp : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    K.bord (obj_evalWord K o a) (obj_evalWord K o b) (M.evalSentence o v f) ≅
      (BordismBicat m).evalSentence (fun x => obj (o x)) (fun e => genHom K o v e) f
  | _, _, .word (.gen _) => Iso.refl _
  | _, _, .word (.sym x) => symbolCmp K o x
  | _, _, .word (.symInv x) => symbolInvCmp K o x
  | _, _, .comp f g => K.compCmp (sentenceCmp g) (sentenceCmp f)
  | _, _, .tensor f g => K.tensorCmp (sentenceCmp f) (sentenceCmp g)

/-- The value of every symbol of Table 2.5 is read as its value in the bordism bicategory. -/
theorem forwards_evalSymbol₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g),
    K.Forwards (obj_evalWord K o a) (obj_evalWord K o b) (sentenceCmp K o v f)
      (sentenceCmp K o v g) (M.evalSymbol₂ o v x).hom
      ((BordismBicat m).evalSymbol₂ (fun x => obj (o x)) (fun e => genHom K o v e) x).hom
  | _, _, _, _, .id _ => .id _
  | _, _, _, _, .assocComp _ _ _ => (MonoidalCells.Forwards.associator K _ _ _).inv
  | _, _, _, _, .rightUnitComp _ => MonoidalCells.Forwards.leftUnitor K _
  | _, _, _, _, .leftUnitComp _ => MonoidalCells.Forwards.rightUnitor K _
  | _, _, _, _, .unit (.id a) =>
      (MonoidalCells.Forwards.id _).comp
        (MonoidalCells.Forwards.leftUnitor K (K.idIso (obj_evalWord K o a))).inv
  | _, _, _, _, .unit (.assoc a b c) =>
      K.forwards_assocUnit (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
  | _, _, _, _, .unit (.leftUnitor a) => K.forwards_leftUnitorUnit (obj_evalWord K o a)
  | _, _, _, _, .unit (.rightUnitor a) => (K.forwards_rightUnitorCounit (obj_evalWord K o a)).inv
  | _, _, _, _, .unit (.braid a b) =>
      K.forwards_braidUnit (obj_evalWord K o a) (obj_evalWord K o b)
  | _, _, _, _, .counit (.id a) =>
      (MonoidalCells.Forwards.rightUnitor K (K.idIso (obj_evalWord K o a))).comp (.id _)
  | _, _, _, _, .counit (.assoc a b c) =>
      K.forwards_assocCounit (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
  | _, _, _, _, .counit (.leftUnitor a) => K.forwards_leftUnitorCounit (obj_evalWord K o a)
  | _, _, _, _, .counit (.rightUnitor a) => (K.forwards_rightUnitorUnit (obj_evalWord K o a)).inv
  | _, _, _, _, .counit (.braid a b) =>
      K.forwards_braidCounit (obj_evalWord K o a) (obj_evalWord K o b)
  | _, _, _, _, .tensorator _ _ _ _ => MonoidalCells.Forwards.tensorator K _ _ _ _
  | _, _, _, _, .tensorUnit a a' =>
      (K.forwards_tensorIdIso (obj_evalWord K o a) (obj_evalWord K o a')).inv
  | _, _, _, _, .assocNat _ _ _ => (MonoidalCells.Forwards.assocNat K _ _ _).inv
  | _, _, _, _, .leftUnitNat _ => (MonoidalCells.Forwards.leftUnitorNat K _).inv
  | _, _, _, _, .rightUnitNat _ => (MonoidalCells.Forwards.rightUnitorInvNat K _).inv
  | _, _, _, _, .braidNat _ _ => (MonoidalCells.Forwards.braidingNat K _ _).inv
  | _, _, _, _, .pentagonator a b c d =>
      K.forwards_pentagonator (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
        (obj_evalWord K o d)
  | _, _, _, _, .middleUnitor a b =>
      K.forwards_middleUnitorIso (obj_evalWord K o a) (obj_evalWord K o b)
  | _, _, _, _, .leftUnitor₂ a b =>
      (K.forwards_twoUnitors (obj_evalWord K o a) (obj_evalWord K o b)).1.inv
  | _, _, _, _, .rightUnitor₂ a b =>
      K.forwards_rightUnitorIso₂ (obj_evalWord K o a) (obj_evalWord K o b)
  | _, _, _, _, .hexR a b c =>
      K.forwards_hexR (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
  | _, _, _, _, .hexS a b c =>
      K.forwards_hexS (obj_evalWord K o a) (obj_evalWord K o b) (obj_evalWord K o c)
  | _, _, _, _, .syllepsis a b =>
      (K.forwards_fullTwistIso (obj_evalWord K o a) (obj_evalWord K o b)).inv

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b →
    Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence o v f ⟶ M.evalSentence o v g))

/-- The value of a generating 2-morphism in the bordism bicategory: the class of its value. -/
abbrev genCell {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g) :
    (BordismBicat m).evalSentence (fun x => obj (o x)) (fun e => genHom K o v e) f ⟶
      (BordismBicat m).evalSentence (fun x => obj (o x)) (fun e => genHom K o v e) g :=
  (sentenceCmp K o v f).inv ≫ K.forget (obj_evalWord K o a) (obj_evalWord K o b) (t e) ≫
    (sentenceCmp K o v g).hom

mutual
/-- The value of every paragraph is read as its value in the bordism bicategory. -/
theorem forwards_evalParagraph : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    K.Forwards (obj_evalWord K o a) (obj_evalWord K o b) (sentenceCmp K o v f)
      (sentenceCmp K o v g) (M.evalParagraph o v t p)
      ((BordismBicat m).evalParagraph (fun x => obj (o x)) (fun e => genHom K o v e)
        (fun e => genCell K o v t e) p)
  | _, _, _, _, .single x => forwards_evalAtom x
  | _, _, _, _, .cons x p => (forwards_evalParagraph p).comp (forwards_evalAtom x)

/-- The value of every paragraph that is not a concatenation is read as its value. -/
theorem forwards_evalAtom : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
    K.Forwards (obj_evalWord K o a) (obj_evalWord K o b) (sentenceCmp K o v f)
      (sentenceCmp K o v g) (M.evalAtomOf o (fun _ => 𝟙 _) v (fun x => M.evalSymbol₂ o v x) t x)
      ((BordismBicat m).evalAtomOf (fun x => obj (o x)) (fun _ => 𝟙 _) (fun e => genHom K o v e)
        (fun x => (BordismBicat m).evalSymbol₂ (fun x => obj (o x)) (fun e => genHom K o v e) x)
        (fun e => genCell K o v t e) x)
  | _, _, _, _, .word (.gen _) => ((sentenceCmp K o v _).hom_inv_id_assoc _).symm
  | _, _, _, _, .word (.sym x) => forwards_evalSymbol₂ K o v x
  | _, _, _, _, .word (.symInv x) => (forwards_evalSymbol₂ K o v x).inv
  | _, _, _, _, .hcomp p p' => (forwards_evalParagraph p').hcomp (forwards_evalParagraph p)
  | _, _, _, _, .tensor p p' => (forwards_evalParagraph p).tensor (forwards_evalParagraph p')
end

variable {Q : SymmetricMonoidalPresentation.{u}} (φ : Q.Model M)

/-- The manifolds, bordisms and classes of the values of a model in `M` are a model in the bordism
bicategory. -/
def forgetModel : Q.Model (BordismBicat m) where
  obj x := obj (φ.obj x)
  hom e := genHom K φ.obj φ.hom e
  hom₂ e := genCell K φ.obj φ.hom φ.hom₂ e
  rel_eq r s h := (forwards_evalParagraph K φ.obj φ.hom φ.hom₂ r).unique
    (φ.rel_eq r s h ▸ forwards_evalParagraph K φ.obj φ.hom φ.hom₂ s)

/-- The class of the value of a paragraph in `M` is its value in the bordism bicategory. -/
theorem forwards_paragraph {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
    (p : Paragraph Q.gen₂ f g) :
    K.Forwards (obj_evalWord K φ.obj a) (obj_evalWord K φ.obj b) (sentenceCmp K φ.obj φ.hom f)
      (sentenceCmp K φ.obj φ.hom g) (φ.paragraph p) ((forgetModel K φ).paragraph p) :=
  forwards_evalParagraph K φ.obj φ.hom φ.hom₂ p

end FurtherNotions.BordismCells
