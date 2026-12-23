/-
Cells of half-braidings under given cells along a monoidal homomorphism whose image covers.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PullHom
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.Push
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# Cells under given cells, from objects that cover

Let `H` be a monoidal homomorphism that is an equivalence on every category of 1-cells, and let the
objects of the target be covered by the images of objects. Let half-braidings of the target lie over
half-braidings of the source. A morphism between the latter is the image of one between the former,
and 2-morphisms over compatible ones are compatible.

## Main definitions and results

* `FurtherProofs.EmergentFermions.CellAtOver`: single cells that lie over one another. Those under
  commuting and pasted cells are so too (`CellAtOver.cellsCommute`, `CellAtOver.cellsPaste`).
* `FurtherProofs.EmergentFermions.exists_cellsOver_of_cover`: the cells of the target.
* `FurtherProofs.EmergentFermions.cellCompatible_of_cover`: 2-morphisms under compatible ones are
  compatible.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Unique

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {S : TensorAssociator D} {a a' : D}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {R : ∀ x y, MonoidalityCell S h x y}
  {R' : ∀ x y, MonoidalityCell S h' x y} {f : a ⟶ a'} {x y : D}

/-- The pasted cell is unique. -/
theorem CellsPaste.unique {γ : CellAt h h' f x} {δ : CellAt h h' f y}
    {ε ε' : CellAt h h' f (S.tensorObj x y)} (hε : CellsPaste R R' γ δ ε)
    (hε' : CellsPaste R R' γ δ ε') : ε = ε' := by
  have hα (b c d : D) : Bicategory.IsEquivalence (S.assocApp b c d) :=
    isEquivalence_app S.associator ((b, c), d)
  have h₁ := (cancel_mono _).1 (hε.symm.trans hε')
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    cancel_epi] at h₁
  have h₂ := SymBicatGeneral.whiskerLeft_injective_of_isEquivalence (hα a x y) _ _
    ((cancel_mono _).1 h₁)
  have h₃ := (hα x y a').whiskerRight_injective ((cancel_mono _).1 ((cancel_epi _).1 h₂))
  exact Iso.ext ((cancel_mono _).1 ((cancel_epi _).1 h₃))

end Unique

section Over

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {P P' : D} {X X' : B} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'} {hD' : BraidFamily S' P'}
  {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'} {f : P ⟶ P'} {p : X ⟶ X'}
  {nf : f ≫ e' ≅ e ≫ H.map p}

variable (sq sq' nf) in
/-- A cell at one object lies under a cell at one object, as in `CellsOver`. -/
def CellAtOver {z : D} {x : B} (i : z ⟶ H.obj x) (c : CellAt hD hD' f z) (d : CellAt hA hA' p x) :
    Prop :=
  H.toPseudofunctor.OverCell
    (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i)) (sq' i))
    (H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf))
    c.hom d.hom

/-- Cells under pasted cells are pasted. -/
theorem CellAtOver.cellsPaste (he' : Bicategory.IsEquivalence e')
    {RA : ∀ x y, MonoidalityCell S hA x y} {RA' : ∀ x y, MonoidalityCell S hA' x y}
    {RD : ∀ z w, MonoidalityCell S' hD z w} {RD' : ∀ z w, MonoidalityCell S' hD' z w}
    (hR : SquaresMonoidal sq RA RD) (hR' : SquaresMonoidal sq' RA' RD') {z w : D} {x y : B}
    {i : z ⟶ H.obj x} {j : w ⟶ H.obj y} (hi : Bicategory.IsEquivalence i)
    (hj : Bicategory.IsEquivalence j) {c : CellAt hD hD' f z} {c' : CellAt hD hD' f w}
    {c'' : CellAt hD hD' f (S'.tensorObj z w)} {d : CellAt hA hA' p x} {d' : CellAt hA hA' p y}
    {d'' : CellAt hA hA' p (S.tensorObj x y)} (h : CellAtOver sq sq' nf i c d)
    (h' : CellAtOver sq sq' nf j c' d') (h'' : CellAtOver sq sq' nf (H.tensorEnd i j) c'' d'')
    (hd : CellsPaste RA RA' d d' d'') : CellsPaste RD RD' c c' c'' :=
  Pseudofunctor.OverCell.unique_under (isEquivalence_tensorEnd hi (isEquivalence_tensorEnd hj he'))
    (((hR' i j hi hj).whiskerLeft _).comp <| Pseudofunctor.OverCell.pasteNat
      (overCell_tensorNat h (Pseudofunctor.OverCell.idNat _)) <| Pseudofunctor.OverCell.pasteNat
        (overCell_assocNat _ nf _) <| overCell_tensorNat (Pseudofunctor.OverCell.idNat _) h')
    ((Pseudofunctor.OverCell.pasteNat (overCell_assocNat nf _ _) <|
      Pseudofunctor.OverCell.pasteNat (((overCell_tensor (Pseudofunctor.OverCell.refl _)
        overCell_tensorIdIso).whiskerRight _).comp <| h''.comp ((overCell_tensor
          overCell_tensorIdIso_inv (Pseudofunctor.OverCell.refl _)).whiskerLeft _))
        (overCell_assocNat _ _ nf)).comp ((hR i j hi hj).whiskerRight _)) hd

/-- Cells under commuting cells commute. -/
theorem CellAtOver.cellsCommute (he' : Bicategory.IsEquivalence e') {nA : FamilySquares S hA}
    {nA' : FamilySquares S hA'} {nD : FamilySquares S' hD} {nD' : FamilySquares S' hD'}
    (hn : SquaresNatural sq nA nD) (hn' : SquaresNatural sq' nA' nD') {z w : D} {x y : B}
    {i : z ⟶ H.obj x} {j : w ⟶ H.obj y} (hi : Bicategory.IsEquivalence i)
    (hj : Bicategory.IsEquivalence j) {u : z ⟶ w} {g : x ⟶ y} (n : u ≫ j ≅ i ≫ H.map g)
    {c : CellAt hD hD' f z} {c' : CellAt hD hD' f w} {d : CellAt hA hA' p x}
    {d' : CellAt hA hA' p y} (h : CellAtOver sq sq' nf i c d) (h' : CellAtOver sq sq' nf j c' d')
    (hd : CellsCommute nA nA' g d d') : CellsCommute nD nD' u c c' :=
  Pseudofunctor.OverCell.unique_under (isEquivalence_tensorEnd hj he')
    (overCell_cellNatLeft nf n hn hi h') (overCell_cellNatRight nf n hn' hi h) hd

variable (sq sq' nf) in
/-- There is a cell under a given one. -/
theorem exists_cellAtOver (he' : Bicategory.IsEquivalence e') {z : D} {x : B} {i : z ⟶ H.obj x}
    (hi : Bicategory.IsEquivalence i) (d : CellAt hA hA' p x) :
    ∃ c, CellAtOver sq sq' nf i c d :=
  ⟨Pseudofunctor.under₂Iso (isEquivalence_tensorEnd hi he') _ _ d,
    Pseudofunctor.overCell_under₂ (isEquivalence_tensorEnd hi he') _ _ _⟩

end Over

section Cover

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}
  {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
  [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k)
  (hH : ∀ z : D, ∃ c : ObjectCover H.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
  {P P' : D} {X X' : B} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  (he' : Bicategory.IsEquivalence e') {h : TwoHalfBraiding MD P} {h' : TwoHalfBraiding MD P'}
  {hA : BraidFamily MB.toTensorAssociator X} {hA' : BraidFamily MB.toTensorAssociator X'}
  {nA : FamilySquares MB.toTensorAssociator hA} {nA' : FamilySquares MB.toTensorAssociator hA'}
  {sq : BraidSquares H e hA h.app} {sq' : BraidSquares H e' hA' h'.app}
  (hn : SquaresNatural sq nA h.squares) (hn' : SquaresNatural sq' nA' h'.squares)
  {f : P ⟶ P'} {p : X ⟶ X'} (nf : f ≫ e' ≅ e ≫ H.map p)

include hD hH he' hn hn' in
/-- **Natural and monoidal cells under given ones**, if the images of objects cover all objects. -/
theorem exists_cellsOver_of_cover [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
    {RA' : ∀ x y, MonoidalityCell MB.toTensorAssociator hA' x y}
    (hm : SquaresMonoidal sq RA h.monoidality) (hm' : SquaresMonoidal sq' RA' h'.monoidality)
    {γ : CellOver MB.toTensorAssociator hA hA' p}
    (hγ : CellNatural nA nA' γ) (hγ' : CellMonoidal RA RA' γ) :
    ∃ δ : CellOver MD.toTensorAssociator h.app h'.app f,
      CellNatural h.squares h'.squares δ ∧ CellMonoidal h.monoidality h'.monoidality δ ∧
        CellsOver sq sq' nf γ δ := by
  choose q hq using fun x => exists_cellAtOver sq sq' nf he' (.id (H.obj x)) (γ x)
  have hp {z : D} {x : B} {i : z ⟶ H.obj x} (hi : Bicategory.IsEquivalence i)
      {c : CellAt h.app h'.app f z} (hc : CellAtOver sq sq' nf i c (γ x)) :
      CellsCommute h.squares h'.squares i c (q x) :=
    hc.cellsCommute he' hn hn' hi (.id _) (whiskerLeftIso i (H.mapId x).symm) (hq x)
      (hγ (𝟙 x))
  have hu {x y : B} (u : H.obj x ⟶ H.obj y) : CellsCommute h.squares h'.squares u (q x) (q y) := by
    obtain ⟨g, ⟨n⟩⟩ := H.toPseudofunctor.exists_over (.id (H.obj x)) u (𝟙 (H.obj y))
    exact (hq x).cellsCommute he' hn hn' (.id _) (.id _) n (hq y) (hγ g)
  obtain ⟨δ, hδ, hδ', hδq⟩ := exists_cells_of_cover k hD hH (X := ⟨P, h⟩) (X' := ⟨P', h'⟩)
    (T := MB.tensorObj) (fun a b => H.tensorEnd (𝟙 (H.obj a)) (𝟙 (H.obj b)))
    (fun a b => isEquivalence_tensorEnd (.id _) (.id _)) q hu
    fun a b r hr => by
      obtain ⟨r', hr'⟩ := exists_cellAtOver sq sq' nf he'
        (isEquivalence_tensorEnd (.id (H.obj a)) (.id (H.obj b)))
        (γ (MB.tensorObj a b))
      have h₁ := (hq a).cellsPaste he' hm hm' (.id _) (.id _) (hq b) hr' (hγ' a b)
      rw [hr.unique h₁]
      exact hp (isEquivalence_tensorEnd (.id _) (.id _)) hr'
  refine ⟨δ, hδ, hδ', fun z x i hi => ?_⟩
  obtain ⟨r, hr⟩ := exists_cellAtOver sq sq' nf he' hi (γ x)
  have h₁ : CellsCommute h.squares h'.squares i (δ z) (q x) := hδq x ▸ hδ i
  have h₂ := (cancel_epi _).1 (h₁.symm.trans (hp hi hr))
  have h₃ := (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator hi
    (.id P')).whiskerRight_injective h₂
  exact h₃ ▸ hr

variable {nf} {g : P ⟶ P'} {q : X ⟶ X'} {ng : g ≫ e' ≅ e ≫ H.map q}

include hD hH he' in
/-- **2-morphisms under compatible ones are compatible**, if the images of objects cover all
objects. -/
theorem cellCompatible_of_cover {γ : CellOver MB.toTensorAssociator hA hA' p}
    {δ : CellOver MB.toTensorAssociator hA hA' q}
    {γ' : CellOver MD.toTensorAssociator h.app h'.app f}
    {δ' : CellOver MD.toTensorAssociator h.app h'.app g}
    (hγ : CellsOver sq sq' nf γ γ') (hδ : CellsOver sq sq' ng δ δ')
    (hγ' : CellNatural h.squares h'.squares γ') (hδ' : CellNatural h.squares h'.squares δ')
    {t : f ⟶ g} {s : p ⟶ q} (hts : H.toPseudofunctor.OverCell nf ng t s)
    (hc : CellCompatible γ δ s) : CellCompatible γ' δ' t :=
  cellCompatible_of_points k hD hH (X := ⟨P, h⟩) (X' := ⟨P', h'⟩) hγ' hδ' fun x =>
    Pseudofunctor.OverCell.unique_under (isEquivalence_tensorEnd (.id _) he')
      (((overCell_rightMap₂ hts _).whiskerRight _).comp (hδ _ (.id _)))
      ((hγ _ (.id _)).comp ((overCell_leftMap₂ hts _).whiskerLeft _)) (hc x)

end Cover

end FurtherProofs.EmergentFermions
