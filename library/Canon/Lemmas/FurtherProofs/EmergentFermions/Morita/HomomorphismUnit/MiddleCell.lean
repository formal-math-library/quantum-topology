/-
The cells under the middle 2-unitors along a comparison of tensor products.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.Bicategory.TransformationCubes

/-!
# The cell under a middle 2-unitor

Let `F` be a homomorphism between monoidal bicategories with a comparison `χ` of tensor products,
natural associativity cells `ω` and a 1-cell `ι : 1 ⟶ F 1`. The middle 2-unitor of the source lies
over exactly one cell from `a′, 1 ⊗ (ι ⊗ 1, χ, F l)` to `(1 ⊗ ι, χ, F r) ⊗ 1`, and these cells are
natural. No unit cells of `F` are used.

* `CategoryTheory.Bicategory.TensorComparison.middleCell`: the cell.
* `CategoryTheory.Bicategory.TensorComparison.middleCell_squareComm`: its naturality.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {F : M ⥤ᵖ M'}

section Compose

variable {z w x z' w' x' : M'} {X Y Z X' Y' Z' : M} {e : z ⟶ F.obj X} {f : w ⟶ F.obj Y}
  {g : x ⟶ F.obj Z} {e' : z' ⟶ F.obj X'} {f' : w' ⟶ F.obj Y'} {g' : x' ⟶ F.obj Z'}
  {u : z ⟶ w} {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z} {u' : z' ⟶ w'} {v' : w' ⟶ x'} {p' : X' ⟶ Y'}
  {q' : Y' ⟶ Z'} {a : z ⟶ z'} {b : w ⟶ w'} {c : x ⟶ x'} {a₀ : X ⟶ X'} {b₀ : Y ⟶ Y'} {c₀ : Z ⟶ Z'}
  {n : u ≫ f ≅ e ≫ F.map p} {m : v ≫ g ≅ f ≫ F.map q} {n' : u' ≫ f' ≅ e' ≫ F.map p'}
  {m' : v' ≫ g' ≅ f' ≫ F.map q'} {U₁ : a ≫ u' ≅ u ≫ b} {U₂ : b ≫ v' ≅ v ≫ c}
  {E : a ≫ e' ≅ e ≫ F.map a₀} {E₁ : b ≫ f' ≅ f ≫ F.map b₀} {E₂ : c ≫ g' ≅ g ≫ F.map c₀}
  {P : a₀ ≫ p' ≅ p ≫ b₀} {Q : b₀ ≫ q' ≅ q ≫ c₀}

/-- Composites of natural squares are natural. -/
theorem compOver_cube
    (h : SquareComm (pasteNat U₁ E₁) (pasteNat E (F.mapSquare P)) n.hom n'.hom)
    (h' : SquareComm (pasteNat U₂ E₂) (pasteNat E₁ (F.mapSquare Q)) m.hom m'.hom) :
    SquareComm (pasteNat (pasteNat U₁ U₂) E₂) (pasteNat E (F.mapSquare (pasteNat P Q)))
      (F.compOver n m).hom (F.compOver n' m').hom :=
  (SquareComm.stack h h').comp
    ((SquareComm.inv _ _ (SquareComm.mapComp_hom F P Q)).whiskerLeft E)

/-- Cells over natural cells between natural squares are natural. -/
theorem squareComm_of_over {u₂ : z ⟶ w} {u₂' : z' ⟶ w'} {p₂ : X ⟶ Y} {p₂' : X' ⟶ Y'}
    {n₂ : u₂ ≫ f ≅ e ≫ F.map p₂} {n₂' : u₂' ≫ f' ≅ e' ≫ F.map p₂'} {U₃ : a ≫ u₂' ≅ u₂ ≫ b}
    {P₂ : a₀ ≫ p₂' ≅ p₂ ≫ b₀} (hf : Bicategory.IsEquivalence f') {t : u ⟶ u₂} {t' : u' ⟶ u₂'}
    {s : p ⟶ p₂} {s' : p' ⟶ p₂'} (ht : F.OverCell n n₂ t s) (ht' : F.OverCell n' n₂' t' s')
    (h : SquareComm (pasteNat U₁ E₁) (pasteNat E (F.mapSquare P)) n.hom n'.hom)
    (h₂ : SquareComm (pasteNat U₃ E₁) (pasteNat E (F.mapSquare P₂)) n₂.hom n₂'.hom)
    (hs : SquareComm P P₂ s s') : SquareComm U₁ U₃ t t' := by
  obtain ⟨r, ⟨η⟩, -⟩ := hf
  refine SquareComm.of_whiskerRight E₁ η.symm ?_
  have e₁ : t ▷ f = n.hom ≫ e ◁ F.map₂ s ≫ n₂.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact ht
  have e₂ : t' ▷ f' = n'.hom ≫ e' ◁ F.map₂ s' ≫ n₂'.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact ht'
  rw [e₁, e₂]
  exact h.comp (((SquareComm.map F hs).whiskerLeft E).comp (SquareComm.inv _ _ h₂))

end Compose

variable (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

section Tensor

variable {P₀ P₁ Q₀ Q₁ P₀' P₁' Q₀' Q₁' : M'} {A A₂ B B₂ A' A₂' B' B₂' : M} {f : A ⟶ A₂}
  {g : B ⟶ B₂} {f' : A' ⟶ A₂'} {g' : B' ⟶ B₂'} {k : A ⟶ A'} {k₂ : A₂ ⟶ A₂'} {l : B ⟶ B'}
  {l₂ : B₂ ⟶ B₂'} {p : P₀ ⟶ P₁} {q : Q₀ ⟶ Q₁} {X : P₀ ⟶ F.obj A} {X₂ : P₁ ⟶ F.obj A₂}
  {Y : Q₀ ⟶ F.obj B} {Y₂ : Q₁ ⟶ F.obj B₂} {p' : P₀' ⟶ P₁'} {q' : Q₀' ⟶ Q₁'}
  {X' : P₀' ⟶ F.obj A'} {X₂' : P₁' ⟶ F.obj A₂'} {Y' : Q₀' ⟶ F.obj B'} {Y₂' : Q₁' ⟶ F.obj B₂'}
  {m₀ : P₀ ⟶ P₀'} {m₁ : P₁ ⟶ P₁'} {n₀ : Q₀ ⟶ Q₀'} {n₁ : Q₁ ⟶ Q₁'}
  {A₁ : m₀ ≫ p' ≅ p ≫ m₁} {A₃ : n₀ ≫ q' ≅ q ≫ n₁} {L₁ : m₀ ≫ X' ≅ X ≫ F.map k}
  {R₁ : m₁ ≫ X₂' ≅ X₂ ≫ F.map k₂} {L₂ : n₀ ≫ Y' ≅ Y ≫ F.map l} {R₂ : n₁ ≫ Y₂' ≅ Y₂ ≫ F.map l₂}
  {Q₂ : k ≫ f' ≅ f ≫ k₂} {Q₃ : l ≫ g' ≅ g ≫ l₂} {σ : p ≫ X₂ ≅ X ≫ F.map f}
  {σ' : p' ≫ X₂' ≅ X' ≫ F.map f'} {τ : q ≫ Y₂ ≅ Y ≫ F.map g} {τ' : q' ≫ Y₂' ≅ Y' ≫ F.map g'}

/-- Tensors of natural squares are natural. -/
theorem tensorSquare_cube
    (hσ : SquareComm (pasteNat A₁ R₁) (pasteNat L₁ (F.mapSquare Q₂)) σ.hom σ'.hom)
    (hτ : SquareComm (pasteNat A₃ R₂) (pasteNat L₂ (F.mapSquare Q₃)) τ.hom τ'.hom) :
    SquareComm (pasteNat (S'.tensorNat A₁ A₃) (pasteNat (S'.tensorNat R₁ R₂) (χNat χ k₂ l₂)))
      (pasteNat (pasteNat (S'.tensorNat L₁ L₂) (χNat χ k l)) (F.mapSquare (S.tensorNat Q₂ Q₃)))
      (pasteNat (S'.tensorNat σ τ) (χNat χ f g)).hom
      (pasteNat (S'.tensorNat σ' τ') (χNat χ f' g')).hom :=
  (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((S'.tensorator_squareComm A₁ R₁ A₃ R₂).comp <|
      (S'.tensorNat_squareComm hσ hτ).comp <|
        SquareComm.inv _ _ (S'.tensorator_squareComm L₁ (F.mapSquare Q₂) L₂
          (F.mapSquare Q₃))) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    ((χNat_squareComm χ Q₂ Q₃).whiskerLeft _).comp (SquareComm.associator_inv _ _ _)

end Tensor

variable (ι : U'.unit ⟶ F.obj U.unit) (ω : ∀ A B C, AssocCell χ A B C)

/-- The square of `ω_{A,1,B}` along `ι`. -/
def middleSquare (A B : M) :
    S'.assocApp (F.obj A) U'.unit (F.obj B) ≫
        S'.tensorHom (𝟙 (F.obj A)) (S'.tensorHom ι (𝟙 (F.obj B)) ≫ χApp χ U.unit B) ≫
          χApp χ A (S.tensorObj U.unit B) ≅
      (S'.tensorHom (S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit) (𝟙 (F.obj B)) ≫
          χApp χ (S.tensorObj A U.unit) B) ≫ F.map (S.assocApp A U.unit B) :=
  conjSquare (pasteNat (S'.assocNat (𝟙 (F.obj A)) ι (𝟙 (F.obj B))).symm
      ((ω A U.unit B).symm ≪≫ (α_ _ _ _).symm))
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (Iso.refl _) (ρ_ _)) _)
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (ρ_ _) (Iso.refl _)) _)

/-- The square of `ω_{A,1,B}` is natural. -/
theorem middleSquare_cube (hω : AssocCellNatural χ ω) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    SquareComm
      (pasteNat (S'.assocNat (F.map f) (𝟙 U'.unit) (F.map g))
        (pasteNat (S'.tensorNat (idNat (F.map f))
          (pasteNat (S'.tensorNat (F.idOver ι) (idNat (F.map g))) (χNat χ (𝟙 U.unit) g)))
          (χNat χ f (S.tensorHom (𝟙 U.unit) g))))
      (pasteNat
        (pasteNat (S'.tensorNat
          (pasteNat (S'.tensorNat (idNat (F.map f)) (F.idOver ι)) (χNat χ f (𝟙 U.unit)))
          (idNat (F.map g))) (χNat χ (S.tensorHom f (𝟙 U.unit)) g))
        (F.mapSquare (S.assocNat f (𝟙 U.unit) g)))
      (middleSquare χ ι ω A B).hom (middleSquare χ ι ω A' B').hom :=
  ((S'.assocNat_inv_squareComm (idNat (F.map f)) (F.idOver ι) (idNat (F.map g))).pasteNat_cube
    (w₁ := (S'.assocNat (𝟙 (F.obj A)) ι (𝟙 (F.obj B))).symm)
    (w₁' := (S'.assocNat (𝟙 (F.obj A')) ι (𝟙 (F.obj B'))).symm)
    ((SquareComm.inv _ _ (hω f (𝟙 U.unit) g)).comp (SquareComm.associator_inv _ _ _))).congr_cube
    ((SquareComm.associator_inv _ _ _).comp <|
      SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
        (S'.tensorNat_squareComm (SquareComm.rightUnitor_hom _) (SquareComm.refl _))) _)
    ((SquareComm.associator_inv _ _ _).comp <|
      SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
        (S'.tensorNat_squareComm (SquareComm.refl _) (SquareComm.rightUnitor_hom _))) _)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)

/-- The 1-cell `ι ⊗ 1, χ, F l`, at which a left unit cell ends. -/
abbrev leftEdge (B : M) : S'.tensorObj U'.unit (F.obj B) ⟶ F.obj B :=
  S'.tensorHom ι (𝟙 (F.obj B)) ≫ χApp χ U.unit B ≫ F.map (U.lApp B)

/-- The 1-cell `1 ⊗ ι, χ, F r`, at which a right unit cell starts. -/
abbrev rightEdge (A : M) : S'.tensorObj (F.obj A) U'.unit ⟶ F.obj A :=
  S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit ≫ F.map (U.rApp A)

/-- The naturality squares of `ι ⊗ 1, χ, F l`. -/
abbrev leftEdgeNat {B B' : M} (g : B ⟶ B') :
    S'.tensorHom (𝟙 U'.unit) (F.map g) ≫ leftEdge χ ι B' ≅ leftEdge χ ι B ≫ F.map g :=
  pasteNat (S'.tensorNat (F.idOver ι) (idNat (F.map g)))
    (pasteNat (χNat χ (𝟙 U.unit) g) (F.mapSquare (U.lNat g)))

/-- The naturality squares of `1 ⊗ ι, χ, F r`. -/
abbrev rightEdgeNat {A A' : M} (f : A ⟶ A') :
    S'.tensorHom (F.map f) (𝟙 U'.unit) ≫ rightEdge χ ι A' ≅ rightEdge χ ι A ≫ F.map f :=
  pasteNat (S'.tensorNat (idNat (F.map f)) (F.idOver ι))
    (pasteNat (χNat χ f (𝟙 U.unit)) (F.mapSquare (U.rNat f)))

/-- The square of the path `a′, 1 ⊗ (ι ⊗ 1, χ, F l)`. -/
def middleSource (A B : M) :
    (S'.assocApp (F.obj A) U'.unit (F.obj B) ≫ S'.tensorHom (𝟙 (F.obj A)) (leftEdge χ ι B)) ≫
        S'.tensorHom (𝟙 (F.obj A)) (𝟙 (F.obj B)) ≫ χApp χ A B ≅
      (S'.tensorHom (S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit) (𝟙 (F.obj B)) ≫
          χApp χ (S.tensorObj A U.unit) B) ≫
        F.map (S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B)) :=
  F.compOver (middleSquare χ ι ω A B)
    (pasteNat (S'.tensorNat (whiskerLeftIso (𝟙 (F.obj A)) (F.mapId A).symm)
      (ρ_ (leftEdge χ ι B) ≪≫ (α_ _ _ _).symm)) (χNat χ (𝟙 A) (U.lApp B)))

/-- The square of `(1 ⊗ ι, χ, F r) ⊗ 1`. -/
def middleTarget (A B : M) :
    S'.tensorHom (rightEdge χ ι A) (𝟙 (F.obj B)) ≫
        S'.tensorHom (𝟙 (F.obj A)) (𝟙 (F.obj B)) ≫ χApp χ A B ≅
      (S'.tensorHom (S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit) (𝟙 (F.obj B)) ≫
          χApp χ (S.tensorObj A U.unit) B) ≫ F.map (S.tensorHom (U.rApp A) (𝟙 B)) :=
  pasteNat (S'.tensorNat (ρ_ (rightEdge χ ι A) ≪≫ (α_ _ _ _).symm)
    (whiskerLeftIso (𝟙 (F.obj B)) (F.mapId B).symm)) (χNat χ (U.rApp A) (𝟙 B))

/-- The identity squares are natural. -/
theorem idSquare_cube {A A' : M} (f : A ⟶ A') :
    SquareComm (pasteNat (idNat (F.map f)) (idNat (F.map f)))
      (pasteNat (idNat (F.map f)) (F.mapSquare (idNat f)))
      (whiskerLeftIso (𝟙 (F.obj A)) (F.mapId A).symm).hom
      (whiskerLeftIso (𝟙 (F.obj A')) (F.mapId A').symm).hom :=
  (SquareComm.inv _ _ (SquareComm.mapId_hom F f)).whiskerLeft _

/-- The squares of the paths `a′, 1 ⊗ (ι ⊗ 1, χ, F l)` are natural. -/
theorem middleSource_cube (hω : AssocCellNatural χ ω) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    SquareComm
      (pasteNat (pasteNat (S'.assocNat (F.map f) (𝟙 U'.unit) (F.map g))
          (S'.tensorNat (idNat (F.map f)) (leftEdgeNat χ ι g)))
        (pasteNat (S'.tensorNat (idNat (F.map f)) (idNat (F.map g))) (χNat χ f g)))
      (pasteNat
        (pasteNat (S'.tensorNat
          (pasteNat (S'.tensorNat (idNat (F.map f)) (F.idOver ι)) (χNat χ f (𝟙 U.unit)))
          (idNat (F.map g))) (χNat χ (S.tensorHom f (𝟙 U.unit)) g))
        (F.mapSquare (pasteNat (S.assocNat f (𝟙 U.unit) g)
          (S.tensorNat (idNat f) (U.lNat g)))))
      (middleSource χ ι ω A B).hom (middleSource χ ι ω A' B').hom :=
  compOver_cube (middleSquare_cube χ ι ω hω f g) (tensorSquare_cube χ (idSquare_cube f)
    ((SquareComm.rightUnitor_hom _).comp (SquareComm.associator_inv _ _ _)))

/-- The squares of `(1 ⊗ ι, χ, F r) ⊗ 1` are natural. -/
theorem middleTarget_cube {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    SquareComm
      (pasteNat (S'.tensorNat (rightEdgeNat χ ι f) (idNat (F.map g)))
        (pasteNat (S'.tensorNat (idNat (F.map f)) (idNat (F.map g))) (χNat χ f g)))
      (pasteNat
        (pasteNat (S'.tensorNat
          (pasteNat (S'.tensorNat (idNat (F.map f)) (F.idOver ι)) (χNat χ f (𝟙 U.unit)))
          (idNat (F.map g))) (χNat χ (S.tensorHom f (𝟙 U.unit)) g))
        (F.mapSquare (S.tensorNat (U.rNat f) (idNat g))))
      (middleTarget χ ι A B).hom (middleTarget χ ι A' B').hom :=
  tensorSquare_cube χ ((SquareComm.rightUnitor_hom _).comp (SquareComm.associator_inv _ _ _))
    (idSquare_cube g)

variable {χ} (hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ A B)) (ν : TwoUnitors U)

include hχ in
/-- The tensor of two identities, followed by `χ`, is an equivalence. -/
theorem isEquivalence_idEnd (A B : M) :
    Bicategory.IsEquivalence (S'.tensorHom (𝟙 (F.obj A)) (𝟙 (F.obj B)) ≫ χApp χ A B) :=
  (SymBicatGeneral.isEquivalence_tensorHom S' (IsEquivalence.id _) (IsEquivalence.id _)).comp
    (hχ A B)

/-- The cell under the middle 2-unitor of the source. -/
noncomputable def middleCell (A B : M) :
    S'.assocApp (F.obj A) U'.unit (F.obj B) ≫ S'.tensorHom (𝟙 (F.obj A)) (leftEdge χ ι B) ≅
      S'.tensorHom (rightEdge χ ι A) (𝟙 (F.obj B)) :=
  Pseudofunctor.under₂Iso (isEquivalence_idEnd hχ A B) (middleSource χ ι ω A B)
    (middleTarget χ ι A B) (ν.middleApp A B)

/-- The middle 2-unitor lies over the cell. -/
theorem overCell_middleCell (A B : M) :
    F.OverCell (middleSource χ ι ω A B) (middleTarget χ ι A B) (middleCell ι ω hχ ν A B).hom
      (ν.middleApp A B).hom :=
  Pseudofunctor.overCell_under₂ (isEquivalence_idEnd hχ A B) _ _ _

/-- The cells under the middle 2-unitors are natural. -/
theorem middleCell_squareComm (hω : AssocCellNatural χ ω) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    SquareComm
      (pasteNat (S'.assocNat (F.map f) (𝟙 U'.unit) (F.map g))
        (S'.tensorNat (idNat (F.map f)) (leftEdgeNat χ ι g)))
      (S'.tensorNat (rightEdgeNat χ ι f) (idNat (F.map g))) (middleCell ι ω hχ ν A B).hom
      (middleCell ι ω hχ ν A' B').hom :=
  squareComm_of_over (isEquivalence_idEnd hχ A' B') (overCell_middleCell ι ω hχ ν A B)
    (overCell_middleCell ι ω hχ ν A' B') (middleSource_cube χ ι ω hω f g)
    (middleTarget_cube χ ι f g) (ν.middle_naturality f g)

end CategoryTheory.Bicategory.TensorComparison
