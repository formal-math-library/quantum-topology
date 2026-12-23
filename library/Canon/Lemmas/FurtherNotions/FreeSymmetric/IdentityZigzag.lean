/-
The zigzag of the formal inverse of an identity symbol.
-/
import Canon.Lemmas.Bicategory.ParagraphWeight
import Canon.Lemmas.BordismPresentation.Presentation.Classification.ParagraphTransfer
import Canon.Lemmas.FurtherNotions.FreeSymmetric.AdjointInverses

/-!
# The zigzag of the formal inverse of an identity symbol

The formal inverse `I_u*` of an identity symbol has a unit and a counit among the symbols of
Table 2.5, and they compose to a paragraph from `I_u` to itself, the zigzag of `I_u*`.

* `Paragraph.idZigzag`: the zigzag. Its value is the identity in every model
  (`SymmetricMonoidalPresentation.Model.paragraph_idZigzag`).
* `SymMonBicat.evalParagraphOf_idZigzag_eq_id_iff`: if `I_u*` is read as any 1-cell `j u` with an
  invertible unit and counit, the zigzag has the value of the identity exactly when these satisfy
  the triangle identity.
* `IntegerModel.exists_val_idZigzag_eq`: without the triangle identity it can have every value.
* `SymmetricMonoidalHomomorphism.IsEquivalentTo.leftZigzagIso_eq`: if the identity homomorphism of
  a symmetric monoidal bicategory is equivalent to one that takes the zigzag of `j` to an identity,
  then the unit and counit of `j` satisfy the triangle identity.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

/-- An invertible unit and counit between `j` and the identity satisfy the triangle identity exactly
when `𝟙 ≅ 𝟙 ≫ j ≅ j ≅ j ≫ 𝟙 ≅ 𝟙` is the identity. -/
theorem leftZigzagIso_eq_iff {B : Type*} [Bicategory B] {a : B} {j : a ⟶ a} (η : 𝟙 a ≅ 𝟙 a ≫ j)
    (ε : j ≫ 𝟙 a ≅ 𝟙 a) :
    leftZigzagIso η ε = λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm ↔
      η.hom ≫ (λ_ j).hom ≫ (ρ_ j).inv ≫ ε.hom = 𝟙 (𝟙 a) := by
  have h : (leftZigzagIso η ε).hom = (λ_ (𝟙 a)).hom ≫
      (η.hom ≫ (λ_ j).hom ≫ (ρ_ j).inv ≫ ε.hom) ≫ (ρ_ (𝟙 a)).inv := by
    rw [leftZigzagIso_hom, leftZigzag]
    bicategory
  rw [Iso.ext_iff, h, Iso.trans_hom, Iso.symm_hom, cancel_epi,
    ← cancel_mono (ρ_ (𝟙 a)).inv, Category.id_comp]

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

variable (G₂) in
/-- The zigzag `I_u → I_u* ∘ I_u → I_u* → I_u ∘ I_u* → I_u` of the formal inverse of an identity
symbol. -/
def Paragraph.idZigzag (a : FreeMonoidalCategory G₀) :
    Paragraph G₂ (.word (.sym (.id a))) (.word (.sym (.id a))) :=
  .cons (.word (.sym (.counit (.id a)))) <|
    .cons (.word (.symInv (.leftUnitComp (.word (.symInv (.id a)))))) <|
      .cons (.word (.sym (.rightUnitComp (.word (.symInv (.id a)))))) <|
        .single (.word (.sym (.unit (.id a))))

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
  {j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a}
  (η : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a) ≫ j a)
  (ε : ∀ a : FreeMonoidalCategory G₀, j a ≫ 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a))
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

/-- The value of the zigzag of an identity symbol. -/
theorem evalParagraphOf_idZigzag (a : FreeMonoidalCategory G₀) :
    N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t (Paragraph.idZigzag G₂ a) =
      (η a).hom ≫ (λ_ (j a)).hom ≫ (ρ_ (j a)).inv ≫ (ε a).hom := by
  simp only [Paragraph.idZigzag, evalParagraphOf, evalAtomOf, Category.assoc]
  rfl

/-- The zigzag has the value of the identity exactly when the unit and the counit satisfy the
triangle identity. -/
theorem evalParagraphOf_idZigzag_eq_id_iff (a : FreeMonoidalCategory G₀) :
    N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t (Paragraph.idZigzag G₂ a) = 𝟙 _ ↔
      leftZigzagIso (η a) (ε a) = λ_ (𝟙 _) ≪≫ (ρ_ (𝟙 _)).symm := by
  rw [evalParagraphOf_idZigzag, leftZigzagIso_eq_iff]
  rfl

end SymMonBicat

/-- The zigzag of an identity symbol has the value of the identity in every model. -/
theorem SymmetricMonoidalPresentation.Model.paragraph_idZigzag
    {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)
    (a : FreeMonoidalCategory P.gen₀) : φ.paragraph (Paragraph.idZigzag P.gen₂ a) = 𝟙 _ := by
  refine (N.evalParagraphOf_congr φ.obj (fun _ => 𝟙 _) φ.hom φ.hom₂
    (N.evalSymbol₂Adj_unitor φ.obj φ.hom) _).symm.trans ((N.evalParagraphOf_idZigzag ..).trans ?_)
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rfl

/-- Without the triangle identity the zigzag of an identity symbol can have every value: in the
symmetric monoidal bicategory of integers the identity is its own inverse with counits of every
value. -/
theorem IntegerModel.exists_val_idZigzag_eq (o : G₀ → GModel.{u})
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
      (intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o b)) (n : ℤ) :
    ∃ (η : ∀ a, 𝟙 (intSym.{u}.evalWord o a) ≅ 𝟙 (intSym.{u}.evalWord o a) ≫ 𝟙 _)
      (ε : ∀ a, 𝟙 (intSym.{u}.evalWord o a) ≫ 𝟙 _ ≅ 𝟙 (intSym.{u}.evalWord o a)),
      ∀ (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
        (intSym.{u}.evalSentenceWith o (fun _ => 𝟙 _) m f ⟶
          intSym.{u}.evalSentenceWith o (fun _ => 𝟙 _) m g)) (a : FreeMonoidalCategory G₀),
        val (intSym.{u}.evalParagraphOf o (fun _ => 𝟙 _) m (intSym.{u}.evalSymbol₂Adj o η ε m) t
          (Paragraph.idZigzag G₂ a)) = n := by
  refine ⟨fun a => (λ_ _).symm, fun a => ρ_ _ ≪≫ isoOfInt rfl n, fun t a => ?_⟩
  rw [SymMonBicat.evalParagraphOf_idZigzag, Iso.symm_hom, Iso.trans_hom, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc]
  rfl

/-- If a homomorphism `K` equivalent to the identity of a symmetric monoidal bicategory takes the
zigzag of an inverse `j` of an identity 1-cell to an identity, then the unit and counit of `j`
satisfy the triangle identity. -/
theorem SymmetricMonoidalHomomorphism.IsEquivalentTo.leftZigzagIso_eq {F : SymMonBicat.{w, v, u₁}}
    {K : SymmetricMonoidalHomomorphism F F} (h : K.IsEquivalentTo (SymMonBicat.idHom F))
    {x : F.carrier} {j : x ⟶ x} (η : 𝟙 x ≅ 𝟙 x ≫ j) (ε : j ≫ 𝟙 x ≅ 𝟙 x)
    (hK : K.map₂ (η.hom ≫ (λ_ j).hom ≫ (ρ_ j).inv ≫ ε.hom) = 𝟙 _) :
    leftZigzagIso η ε = λ_ (𝟙 x) ≪≫ (ρ_ (𝟙 x)).symm :=
  (leftZigzagIso_eq_iff η ε).2 <| BordismPresentation.Classification.map₂_eq_of_isEquivalentTo h _ _
    (hK.trans (K.map₂_id _).symm)

end CategoryTheory.Bicategory
