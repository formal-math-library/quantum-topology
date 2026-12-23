/-
Images of odd pairs along composite monoidal homomorphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair

/-!
# Images of odd pairs along composites

The squares of an image of an image are pasted from those of the two images. This is compatible with
tensor products of half-braidings and with cells over 1-morphisms. So the images of the images of an
odd pair are its images along the composite.

## Main results

* `FurtherProofs.EmergentFermions.tensorBraidSquares_composite`
* `FurtherProofs.EmergentFermions.OddCells.IsImage.comp`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open SymBicatComp (compMonoidal)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {S₀ : TensorAssociator A} {S : TensorAssociator B}
  {S' : TensorAssociator D} {U₀ : TensorUnit S₀} {U : TensorUnit S} {U' : TensorUnit S'}
  {J : MonoidalHomomorphismData U₀ U} {H : MonoidalHomomorphismData U U'}

section Ends

variable {p q r : D} {p₁ q₁ r₁ : B} {p₀ q₀ r₀ : A} {i : p ⟶ H.obj p₁} {j : q ⟶ H.obj q₁}
  {k : r ⟶ H.obj r₁} {i₁ : p₁ ⟶ J.obj p₀} {j₁ : q₁ ⟶ J.obj q₀} {k₁ : r₁ ⟶ J.obj r₀}
  {i' : p ⟶ H.obj (J.obj p₀)} {j' : q ⟶ H.obj (J.obj q₀)} {k' : r ⟶ H.obj (J.obj r₀)}
  (e : i ≫ H.map i₁ ≅ i') (d : j ≫ H.map j₁ ≅ j') (c : k ≫ H.map k₁ ≅ k')

/-- The transported square of inverse associators of a composite. -/
theorem compωInvSquareAt :
    SquareComm (pasteNat (ωInvSquareAt i j k) (H.mapSquare (ωInvSquareAt i₁ j₁ k₁)))
      (ωInvSquareAt (H := compMonoidal J H) i' j' k')
      (compTensorEnd e (compTensorEnd d c)).hom (compTensorEnd (compTensorEnd e d) c).hom := by
  unfold ωInvSquareAt Pseudofunctor.mateOver
  rw [Pseudofunctor.mapSquare_mateSquare]
  exact SquareComm.pasteNat_mateSquare _ _
    (H.toPseudofunctor.mapAdjunction (S.assocAdjunction p₁ q₁ r₁)).left_triangle
    (J.toPseudofunctor.mapUnitIso_comp H.toPseudofunctor (S₀.assocUnitIso p₀ q₀ r₀)).symm _
    (compωSquareAt J H e d c)

end Ends

section Squares

variable {a c : B} {b d : A} {z y : D} {X : BraidFamily S a} {X' : BraidFamily S c}
  {Y : BraidFamily S₀ b} {Y' : BraidFamily S₀ d} {Z : BraidFamily S' z} {Z' : BraidFamily S' y}
  {e : z ⟶ H.obj a} {e' : y ⟶ H.obj c} {e₁ : a ⟶ J.obj b} {e₁' : c ⟶ J.obj d}
  {e₂ : z ⟶ H.obj (J.obj b)} {e₂' : y ⟶ H.obj (J.obj d)} {ε : e ≫ H.map e₁ ≅ e₂}
  {ε' : e' ≫ H.map e₁' ≅ e₂'} {sq : BraidSquares H e X Z} {sq' : BraidSquares H e' X' Z'}
  {sq₁ : BraidSquares J e₁ Y X} {sq₁' : BraidSquares J e₁' Y' X'}
  {sq₂ : BraidSquares (compMonoidal J H) e₂ Y Z} {sq₂' : BraidSquares (compMonoidal J H) e₂' Y' Z'}
  {w : D} {x : B} {v : A} {k : w ⟶ H.obj x} {k₁ : x ⟶ J.obj v} {k₂ : w ⟶ H.obj (J.obj v)}
  {κ : k ≫ H.map k₁ ≅ k₂}
  (h : SquareComm (pasteNat (sq k) (H.mapSquare (sq₁ k₁))) (sq₂ k₂) (compTensorEnd ε κ).hom
    (compTensorEnd κ ε).hom)
  (h' : SquareComm (pasteNat (sq' k) (H.mapSquare (sq₁' k₁))) (sq₂' k₂) (compTensorEnd ε' κ).hom
    (compTensorEnd κ ε').hom)

include h h'

/-- The squares of composite half-braidings are pasted if those of the factors are. -/
theorem tensorBraidSquares_composite :
    SquareComm (pasteNat (tensorBraidSquares sq sq' k)
        (H.mapSquare (tensorBraidSquares sq₁ sq₁' k₁)))
      (tensorBraidSquares sq₂ sq₂' k₂) (compTensorEnd (compTensorEnd ε ε') κ).hom
      (compTensorEnd κ (compTensorEnd ε ε')).hom :=
  Pseudofunctor.compOver_composite (compωSquareAt J H ε ε' κ) <|
    Pseudofunctor.compOver_composite
      (compTensorSquare (Pseudofunctor.idOver_composite ε) h') <|
    Pseudofunctor.compOver_composite (compωInvSquareAt ε κ ε') <|
    Pseudofunctor.compOver_composite (compTensorSquare h (Pseudofunctor.idOver_composite ε'))
      (compωSquareAt J H κ ε ε')

/-- Cells over cells along two homomorphisms lie over one another along the composite. -/
theorem overCell_cell_composite {f : z ⟶ y} {p : a ⟶ c} {q : b ⟶ d} {n : f ≫ e' ≅ e ≫ H.map p}
    {n₁ : p ≫ e₁' ≅ e₁ ≫ J.map q} {n₂ : f ≫ e₂' ≅ e₂ ≫ (compMonoidal J H).map q}
    (hn : SquareComm (pasteNat n (H.mapSquare n₁)) n₂ ε.hom ε'.hom) {γ : CellAt Z Z' f w}
    {γ₁ : CellAt X X' p x} {γ₂ : CellAt Y Y' q v}
    (hγ : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare n (H.toPseudofunctor.idOver k)) (sq' k))
      (H.toPseudofunctor.compOver (sq k) (H.tensorSquare (H.toPseudofunctor.idOver k) n))
      γ.hom γ₁.hom)
    (hγ₁ : J.toPseudofunctor.OverCell
      (J.toPseudofunctor.compOver (J.tensorSquare n₁ (J.toPseudofunctor.idOver k₁)) (sq₁' k₁))
      (J.toPseudofunctor.compOver (sq₁ k₁) (J.tensorSquare (J.toPseudofunctor.idOver k₁) n₁))
      γ₁.hom γ₂.hom) :
    (compMonoidal J H).toPseudofunctor.OverCell
      ((compMonoidal J H).toPseudofunctor.compOver ((compMonoidal J H).tensorSquare n₂
        ((compMonoidal J H).toPseudofunctor.idOver k₂)) (sq₂' k₂))
      ((compMonoidal J H).toPseudofunctor.compOver (sq₂ k₂) ((compMonoidal J H).tensorSquare
        ((compMonoidal J H).toPseudofunctor.idOver k₂) n₂))
      γ.hom γ₂.hom :=
  .composite
    (Pseudofunctor.compOver_composite (compTensorSquare hn (Pseudofunctor.idOver_composite κ)) h')
    (Pseudofunctor.compOver_composite h (compTensorSquare (Pseudofunctor.idOver_composite κ) hn))
    hγ hγ₁

end Squares

namespace BraidingCells.ImageData

variable {a b c : B} {a₀ b₀ c₀ : A} {x y z : D} {Y₁ : BraidingCells S₀ a₀} {Y₂ : BraidingCells S₀ b₀}
  {Y₃ : BraidingCells S₀ c₀} {X₁ : BraidingCells S a} {X₂ : BraidingCells S b}
  {X₃ : BraidingCells S c} {Z₁ : BraidingCells S' x} {Z₂ : BraidingCells S' y}
  {Z₃ : BraidingCells S' z}

/-- The squares of an image of an image. -/
def comp (E : Y₁.ImageData J X₁) (E' : X₁.ImageData H Z₁) : Y₁.ImageData (compMonoidal J H) Z₁ where
  hom := E'.hom ≫ H.map E.hom
  isEquivalence := E'.isEquivalence.comp
    (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor E.isEquivalence)
  squares := (Under.ofNatural E.natural E.monoidal).compSquares E'.squares
  natural := (Under.ofNatural E.natural E.monoidal).squaresNatural_compSquares E'.natural
  monoidal :=
    (Under.ofNatural E.natural E.monoidal).squaresMonoidal_compSquares E'.natural E'.monoidal

/-- The squares are pasted. -/
theorem comp_squares (E : Y₁.ImageData J X₁) (E' : X₁.ImageData H Z₁) {w : D} {v : A}
    (k : w ⟶ H.obj (J.obj v)) :
    SquareComm (pasteNat (E'.squares k) (H.mapSquare (E.squares (𝟙 _)))) ((E.comp E').squares k)
      (compTensorEnd (Iso.refl _) (endId H k)).hom (compTensorEnd (endId H k) (Iso.refl _)).hom :=
  conjSquare_squareComm _ _ _

/-- Images of the cells of a product along composites. -/
theorem exists_cellsOver_comp {E₁ : Y₁.ImageData J X₁} {E₂ : Y₂.ImageData J X₂}
    {E₃ : Y₃.ImageData J X₃} {F₁ : X₁.ImageData H Z₁} {F₂ : X₂.ImageData H Z₂}
    {F₃ : X₃.ImageData H Z₃} {f : S'.tensorObj x y ⟶ z} {p : S.tensorObj a b ⟶ c}
    {q : S₀.tensorObj a₀ b₀ ⟶ c₀} {n : p ≫ E₃.hom ≅ J.tensorEnd E₁.hom E₂.hom ≫ J.map q}
    {n' : f ≫ F₃.hom ≅ H.tensorEnd F₁.hom F₂.hom ≫ H.map p}
    {γ : CellOver S₀ (tensorFamily Y₁.app Y₂.app) Y₃.app q}
    {γ' : CellOver S (tensorFamily X₁.app X₂.app) X₃.app p}
    {γ'' : CellOver S' (tensorFamily Z₁.app Z₂.app) Z₃.app f}
    (h : CellsOver (tensorBraidSquares E₁.squares E₂.squares) E₃.squares n γ γ')
    (h' : CellsOver (tensorBraidSquares F₁.squares F₂.squares) F₃.squares n' γ' γ'') :
    ∃ m : f ≫ (E₃.comp F₃).hom ≅ (compMonoidal J H).tensorEnd (E₁.comp F₁).hom (E₂.comp F₂).hom ≫
        (compMonoidal J H).map q,
      CellsOver (tensorBraidSquares (E₁.comp F₁).squares (E₂.comp F₂).squares) (E₃.comp F₃).squares
        m γ γ'' :=
  ⟨conjSquare (pasteNat n' (H.mapSquare n)) (compTensorEnd (Iso.refl _) (Iso.refl _)) (Iso.refl _),
    fun _ _ k hk => overCell_cell_composite
      (tensorBraidSquares_composite (E₁.comp_squares F₁ k) (E₂.comp_squares F₂ k))
      (E₃.comp_squares F₃ k) (conjSquare_squareComm _ _ _) (h' k hk) (h _ (.id _))⟩

end BraidingCells.ImageData

/-- **Images of odd pairs along composites.** -/
theorem OddCells.IsImage.comp {Y : OddCells S₀} {X : OddCells S} {Z : OddCells S'}
    (h : Y.IsImage J X) (h' : X.IsImage H Z) : Y.IsImage (compMonoidal J H) Z := by
  obtain ⟨E, F, na, nm, nl, ha, hm, hl⟩ := h
  obtain ⟨E', F', na', nm', nl', ha', hm', hl'⟩ := h'
  obtain ⟨na, ha⟩ := BraidingCells.ImageData.exists_cellsOver_comp ha ha'
  obtain ⟨nm, hm⟩ := BraidingCells.ImageData.exists_cellsOver_comp hm hm'
  exact ⟨E.comp E', F.comp F', na, nm, pasteNat nl' (H.mapSquare nl), ha, hm,
    fun _ _ k hk => overCell_cell_composite (F.comp_squares F' k) (F.comp_squares F' k)
      (SquareComm.refl _) (hl' k hk) (hl _ (.id _))⟩

end FurtherProofs.EmergentFermions
