/-
The marked data of a presented fusion 2-category present its marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PairComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PairLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PresentationMarks
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationOfHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ProductImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsAlongComposite

/-!
# Presentations of marked objects

Let a fermion datum present a fusion 2-category whose unit has a fermion. Then the marked datum
presents the objects with marks over the fermion. The odd object is the image of the deck element,
with its products, and the marks, as cells of the fermion at the odd object, are the bits.

## Main results

* `FurtherProofs.EmergentFermions.exists_markedPresentation`
* `FurtherProofs.EmergentFermions.exists_markedPresentation_marks`: with the marks.
* `FurtherProofs.EmergentFermions.exists_markedPresentation_pair`: with the odd pair.
-/

universe x w w₁ v₀ v₁ v u₀ u₁ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Homomorphisms to marked objects are linear if they are so below. -/
theorem Restriction.MonoidalLifts.locallyLinear {k : Type*} [Field k] {A : Type u₁}
    [Bicategory.{w₁, v₁} A] {C : Type u} [Bicategory.{w, v} C] [∀ a b : A, Preadditive (a ⟶ b)]
    [∀ a b : A, Linear k (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    {MA : MonoidalBicategory A} {MC : MonoidalBicategory C} {R : Restriction.{x} MC}
    {K : MonoidalHomomorphism MA MC} {m : ∀ z, R.Mark (K.obj z)} (hK : R.MonoidalLifts K m)
    (h : K.toPseudofunctor.LocallyLinear k) : hK.pseudofunctor.LocallyLinear k :=
  ⟨fun η θ => Restriction.Cell.ext (h.map₂_add η θ),
    fun r η => Restriction.Cell.ext (h.map₂_smul r η)⟩

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

section Marks

variable {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}

section Presented

variable {p : d.Presentation P MD}
  {q : ∀ (k : d.group) (_ : ZMod 2), (marked μ).Mark (p.functor.obj ⟨k⟩)}
  (hq : ∀ k l b b' (f : (⟨k⟩ : FermionDelooping F d.involution) ⟶ ⟨l⟩),
    (marked μ).Mem (q k b) (q l b') (p.functor.map f) ↔
      F.HasCharge (b + b') (StepDelooping.Hom.obj f))
  (hL : (marked μ).MonoidalLifts p.markedHomomorphism fun g => q g.elt.elt g.elt.bit)

include hq

omit [TensorCat.IsFusion ℂ M] in
/-- The marked data present all 1-morphisms of marked objects. -/
theorem isEquivalence_mapFunctor_presentedMarks (hd : d.IsNormal)
    (g h : FermionDelooping F d.marked.involution) :
    (hL.homomorphism.mapFunctor g h).IsEquivalence :=
  have := p.isEquivalence_mapFunctor
  let G := p.functor.mapFunctor ⟨d.markedProj g.elt⟩ ⟨d.markedProj h.elt⟩
  { faithful := ⟨fun hη => G.map_injective (congrArg Restriction.Cell.val hη)⟩
    full := ⟨fun θ => by
      obtain ⟨η, hη⟩ := G.map_surjective (Restriction.Cell.val θ)
      exact ⟨η, Restriction.Cell.ext hη⟩⟩
    essSurj := ⟨fun f => by
      obtain ⟨f', ⟨i⟩⟩ := exists_map_iso_of_mem hq hd f.mem
      exact ⟨f', ⟨Restriction.iso i⟩⟩⟩ }

/-- The marked data present all simple marked objects. -/
theorem exists_equivalence_presentedMarks (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD)
    {X : (marked μ).Obj} (hX : Simple (𝟙 X)) :
    ∃ x, Nonempty (Bicategory.Equivalence X (hL.homomorphism.obj x)) := by
  obtain ⟨⟨k⟩, ⟨e⟩⟩ := p.exists_equivalence X.obj ((simple_id_marked_iff hD).1 hX)
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  obtain ⟨κ, hκ, he⟩ := exists_isInvolutive_of_isEquivalence
    (⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩ : Bicategory.IsEquivalence e'.hom) X.mark.2
  obtain ⟨b, hb⟩ := exists_eq_presentedMark hq hF hD ⟨κ, hκ⟩
  have he' : (marked μ).Mem (q k b) X.mark e'.hom := hb ▸ he
  exact ⟨⟨⟨k, b⟩⟩, ⟨(marked μ).equivalence (X := X) (Y := hL.homomorphism.obj ⟨⟨k, b⟩⟩) e
    (CellsCommute.inv he') he'⟩⟩

end Presented

end Marks

omit [TensorCat.IsFusion ℂ M] in
/-- The homomorphism of the marked data is linear. -/
theorem FermionDatum.Presentation.locallyLinear_markedHomomorphism (p : d.Presentation P MD) :
    p.markedHomomorphism.toPseudofunctor.LocallyLinear ℂ :=
  have := p.locallyLinear
  ⟨fun _ _ => p.locallyLinear.map₂_add _ _, fun _ _ => p.locallyLinear.map₂_smul _ _⟩

omit [TensorCat.IsFusion ℂ M] in
/-- The images along a monoidal homomorphism that presents its target are those along the
presentation. -/
theorem FermionDatum.Presentation.exists_isImage {H : MonoidalHomomorphism (d.monoidal P) MD}
    (h : ∀ x y, (H.mapFunctor x y).IsEquivalence) (hl : H.toPseudofunctor.LocallyLinear ℂ)
    (hs : ∀ X : D, Simple (𝟙 X) → ∃ x, Nonempty (Bicategory.Equivalence X (H.obj x)))
    {X : OddCells (d.monoidal P).toTensorAssociator} {Z : OddCells MD.toTensorAssociator}
    (hX : X.IsImage H.toMonoidalHomomorphismData Z) :
    ∃ q : d.Presentation P MD, X.IsImage q.homomorphism.toMonoidalHomomorphismData Z := by
  obtain ⟨I, J, na, nm, nl, hX⟩ := hX
  exact ⟨.ofHomomorphism H h hl hs, ⟨I.1, I.2, I.3, I.4, I.5⟩, ⟨J.1, J.2, J.3, J.4, J.5⟩, na, nm,
    nl, hX⟩

open FermionDelooping

/-- The unit has a strict half-braiding. -/
theorem FermionDatum.isTrivialAt_one_marked (hd : d.cochain.IsNormal) :
    d.marked.cochain.IsTrivialAt 1 where
  comm k := by rw [one_mul, mul_one]
  left _ _ := hd.one_left _ _
  middle _ _ := hd.one_middle _ _
  right _ _ := hd.one_right _ _

/-- The odd pair of the deck transformation of a marked datum. -/
def FermionDatum.deckPair (P : LineCrossing F) (hd : d.cochain.IsNormal)
    [InverseLines P d.marked.cochain] :
    OddCells (d.marked.monoidal P).toTensorAssociator :=
  strictPair P (FermionDatum.isTrivialAt_one_marked hd) (FermionDatum.isTrivialAt_deck hd)
    d.deck.mul_self BitExtension.bit

/-- **The marked data present the marked objects, and the marks are the bits.** The odd pair is the
image of the deck transformation. -/
theorem exists_markedPresentation_cells (hF : F.IsIsing) (hd : d.IsNormal)
    [InverseLines P d.marked.cochain] (hD : IsFusionTwoCategory ℂ MD) (p : d.Presentation P MD)
    {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
    (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) :
    ∃ q : d.marked.Presentation P (marked μ).monoidal, (FermionDatum.deckPair P hd.cochain).IsImage
      q.homomorphism.toMonoidalHomomorphismData (markedCells μ hD.isLinear hs) := by
  have := hD.simple_unit
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  obtain ⟨_⟩ := nonempty_inverseLines P d.cochain
  have h₁ := hd.cochain.isTrivialAt_one
  obtain ⟨E, n, hE⟩ := exists_imageData_unitBraided hF hd p U
  obtain ⟨nf⟩ := p.nonempty_over_loop hF E.isEquivalence μ hs
  obtain ⟨q, hc, hq, hq'⟩ := exists_presentedMarks_over hF hd p μ E.isEquivalence E.natural
    E.monoidal nf
  have hL := monoidalLifts_presentedMarks hq hd hq'
  let G : d.marked.Hom d := d.pullbackHom d.marked.ne_one d.markedProj rfl
  obtain ⟨I₀, _, c₀, v₀⟩ := G.exists_imageData_strictCells P
    (FermionDatum.isTrivialAt_one_marked hd.cochain) h₁ hF rfl rfl (fun _ => rfl)
    fun _ _ => one_mul 1
  obtain ⟨I, _, c, v⟩ := G.exists_imageData_strictCells P
    (FermionDatum.isTrivialAt_deck hd.cochain) h₁ hF rfl rfl (fun _ => rfl) fun _ _ => one_mul 1
  obtain ⟨na, ha⟩ := G.exists_cellsOver_strictMulCell P hF rfl rfl (one_mul d.deck.elt) (one_mul 1)
    c₀ c c v₀ v v
  obtain ⟨nm, hm⟩ := G.exists_cellsOver_strictMulCell P hF rfl rfl d.deck.mul_self (one_mul 1)
    c c c₀ v v v₀
  obtain ⟨na, ha⟩ := BraidingCells.ImageData.exists_cellsOver_comp ha hE
  obtain ⟨nm, hm⟩ := BraidingCells.ImageData.exists_cellsOver_comp hm hE
  obtain ⟨np⟩ := G.nonempty_over_loop hF I.isEquivalence
  have hm₀ : (marked μ).Mem (marked μ).unitMark (q 1 (d.cochain.twist 1 1)) (I₀.comp E).hom :=
    (hd.cochain.twist_one_left 1).symm ▸ mem_presentedMark_one hq hd hq' _
  have hu := FermionDatum.isTrivialAt_deck hd.cochain
  have hl (g : FermionDelooping F d.marked.involution) :
      CellAtOver (I.comp E).squares (I.comp E).squares
        (pasteNat nf (p.homomorphism.toMonoidalHomomorphismData.mapSquare np)) (𝟙 _)
        (q g.elt.elt g.elt.bit).1 (loopCell P hu BitExtension.bit g) :=
    (hc _ _).compSquares (.ofNatural I.natural I.monoidal)
      (G.cellAtOver_loopCell hF I.isEquivalence I.squares np (add_zero _).symm)
  have hγ (x : FermionDelooping F d.marked.involution) : CellsCommute (strictCells P hu).squares
      (strictCells P hu).squares (𝟙 x) (loopCell P hu BitExtension.bit x)
        (loopCell P hu BitExtension.bit x) :=
    (cellsCommute_loopCell_iff hu hF d.marked.ne_one (f := 𝟙 x) (Simple.not_isZero _)).2
      (CharTwo.add_self_eq_zero (BitExtension.bit x.elt) ▸ F.hasCharge_unit)
  exact FermionDatum.Presentation.exists_isImage
    (isEquivalence_mapFunctor_presentedMarks hq hL hd)
    (hL.locallyLinear p.locallyLinear_markedHomomorphism)
    (fun X hX => exists_equivalence_presentedMarks hq hL hF hD hX)
    (isImage_markedCells hD.isLinear hs hL (X := FermionDatum.deckPair P hd.cochain)
      (I₀ := I₀.comp E) (I := I.comp E) hm₀ (mem_presentedMark_deck hq hF hd hD hq' _) ha hm hγ hl)

/-- The odd pair of the marked objects in the centre is the image of the deck transformation. -/
theorem exists_markedPresentation_pair (hF : F.IsIsing) (hd : d.IsNormal)
    [InverseLines P d.marked.cochain] (hD : IsFusionTwoCategory ℂ MD) (p : d.Presentation P MD)
    {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
    (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj) (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))
    (L : TensorLaws (marked μ).monoidal) : ∃ q : d.marked.Presentation P (marked μ).monoidal,
      (FermionDatum.deckPair P hd.cochain).IsImage q.homomorphism.toMonoidalHomomorphismData
        (markedPair μ hD.isLinear hs L).cells :=
  exists_markedPresentation_cells hF hd hD p μ hs

/-- **The marked data present the marked objects.** The odd object is the image of the deck element,
and the fermion, with the marks as its cells, is that of the delooping with the bits as signs. -/
theorem exists_markedPresentation_marks (hF : F.IsIsing) (hd : d.IsNormal)
    (hu : d.marked.cochain.IsTrivialAt d.deck.elt) (hD : IsFusionTwoCategory ℂ MD)
    (p : d.Presentation P MD) {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
    (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) :
    ∃ (q : d.marked.Presentation P (marked μ).monoidal)
      (e : oddObject μ hD.isLinear ⟶ q.functor.obj ⟨d.deck.elt⟩)
      (sq : BraidSquares q.homomorphism.toMonoidalHomomorphismData e (strictCells P hu).app
        (oddBraided μ hD.isLinear).braiding.app)
      (nf : (oddMarkHom μ hD.isLinear hs).hom ≫ e ≅ e ≫ q.functor.map (loop F _)),
      Bicategory.IsEquivalence e ∧
      SquaresNatural sq (strictCells P hu).squares (oddBraided μ hD.isLinear).braiding.squares ∧
      SquaresMonoidal sq (strictCells P hu).monoidality
        (oddBraided μ hD.isLinear).braiding.monoidality ∧
      CellsOver sq sq nf (loopCell P hu BitExtension.bit) (oddMarkHom μ hD.isLinear hs).cell := by
  obtain ⟨_⟩ := nonempty_inverseLines P d.marked.cochain
  obtain ⟨q, -, I, -, -, nf, -, -, hl⟩ := exists_markedPresentation_cells hF hd hD p μ hs
  exact ⟨q, I.hom, I.squares, nf, I.isEquivalence, I.natural, I.monoidal, hl⟩

/-- **The marked data present the marked objects.** The odd object is the image of the deck
element. -/
theorem exists_markedPresentation (hF : F.IsIsing) (hd : d.IsNormal) (hD : IsFusionTwoCategory ℂ MD)
    (p : d.Presentation P MD) {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
    (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) :
    ∃ q : d.marked.Presentation P (marked μ).monoidal,
      (strictCells P (FermionDatum.isTrivialAt_deck hd.cochain)).IsImage
        q.homomorphism.toMonoidalHomomorphismData (oddBraided μ hD.isLinear).braiding.cells :=
  let ⟨q, e, sq, _, he, hn, hm, _⟩ := exists_markedPresentation_marks hF hd _ hD p μ hs
  ⟨q, e, sq, he, hn, hm⟩

end FurtherProofs.EmergentFermions
