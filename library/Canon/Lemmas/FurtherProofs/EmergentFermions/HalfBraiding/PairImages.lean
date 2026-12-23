/-
Images of odd pairs of the centre along monoidal biequivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SurjectiveImages

/-!
# Images of odd pairs

Half-braided objects have images along a monoidal biequivalence, and 1-morphisms between two of them
lie below 1-morphisms between their images. Hence odd pairs of the centre have images too.

## Main results

* `FurtherProofs.EmergentFermions.exists_imageData`
* `FurtherProofs.EmergentFermions.exists_hom_over`
* `FurtherProofs.EmergentFermions.OddPair.exists_isImage`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}

/-- **Half-braided objects have images** along monoidal biequivalences. -/
theorem exists_imageData {Φ : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
    (hΦ : Φ.toPseudofunctor.IsBiequivalence) (h : Φ.HTA1 MB MD) (X : HalfBraided MB) :
    ∃ Z : HalfBraided MD, Nonempty (X.braiding.cells.ImageData Φ Z.braiding.cells) := by
  have := hΦ.2
  choose o e using hΦ.1
  let E : Pseudofunctor.Ends Φ.toPseudofunctor (Pseudofunctor.id D) :=
    ⟨o, fun c => (e c).some.inv, fun c => ⟨_, ⟨(e c).some.counit.symm⟩, ⟨(e c).some.unit.symm⟩⟩⟩
  have hy := Bicategory.IsEquivalence.id (Φ.obj X.obj)
  exact ⟨⟨_, pushHalfBraiding E hy X.braiding h⟩, ⟨⟨_, hy, pushSquare E hy X.braiding,
    squaresNatural_push E hy X.braiding, squaresMonoidal_push E hy X.braiding⟩⟩⟩

/-- **1-morphisms of half-braided objects lie below some of their images.** -/
theorem exists_hom_over {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
    [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (hH : ∀ z : D, ∃ (x : B) (i : z ⟶ H.obj x), Bicategory.IsEquivalence i) {X X' : HalfBraided MB}
    {Z Z' : HalfBraided MD} {e : Z.obj ⟶ H.obj X.obj} {e' : Z'.obj ⟶ H.obj X'.obj}
    {sq : BraidSquares H e X.braiding.app Z.braiding.app}
    {sq' : BraidSquares H e' X'.braiding.app Z'.braiding.app} (he' : Bicategory.IsEquivalence e')
    (hn : SquaresNatural sq X.braiding.squares Z.braiding.squares)
    (hm : SquaresMonoidal sq X.braiding.monoidality Z.braiding.monoidality)
    (hn' : SquaresNatural sq' X'.braiding.squares Z'.braiding.squares)
    (hm' : SquaresMonoidal sq' X'.braiding.monoidality Z'.braiding.monoidality) (f : X ⟶ X') :
    ∃ (g : Z ⟶ Z') (n : TwoHalfBraiding.Hom.hom g ≫ e' ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom f)),
      CellsOver sq sq' n (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) ∧
      (Bicategory.IsEquivalence e → Bicategory.IsEquivalence f → Bicategory.IsEquivalence g) := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := id he'
  let n : ((e ≫ H.map (TwoHalfBraiding.Hom.hom f)) ≫ r) ≫ e' ≅
    e ≫ H.map (TwoHalfBraiding.Hom.hom f) := α_ _ _ _ ≪≫ whiskerLeftIso _ ε ≪≫ ρ_ _
  obtain ⟨δ, h, h', hδ⟩ := exists_cellsOver_of_surjective (X := X.braiding.cells)
    (X' := X'.braiding.cells) (Z := Z.braiding.cells) (Z' := Z'.braiding.cells) hH he' hn hm hn' hm'
    n (TwoHalfBraiding.Hom.natural f) (TwoHalfBraiding.Hom.monoidal f)
  exact ⟨⟨_, δ, h, h'⟩, n, hδ, fun he hf => isEquivalence_of_below _ ((he.comp
    (.map' H.toPseudofunctor (.map' (HalfBraided.forget MB) hf))).comp ⟨e', ⟨ε.symm⟩, ⟨η.symm⟩⟩)⟩

/-- **Odd pairs of the centre have images** along monoidal biequivalences. -/
theorem OddPair.exists_isImage (L : TensorLaws MB) (L' : TensorLaws MD)
    (Φ : MonoidalHomomorphism MB MD) (hΦ : Φ.toPseudofunctor.IsBiequivalence) (X : OddPair L) :
    ∃ Z : OddPair L', X.cells.IsImage Φ.toMonoidalHomomorphismData Z.cells := by
  have : ∀ a b, (Φ.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence := hΦ.2
  have hH (z : D) : ∃ (x : B) (i : z ⟶ Φ.toMonoidalHomomorphismData.obj x),
      Bicategory.IsEquivalence i :=
    (hΦ.1 z).imp fun _ ⟨e⟩ => ⟨e.inv, _, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
  have h : Φ.toMonoidalHomomorphismData.HTA1 MB MD := Φ.hta1
  obtain ⟨U, ⟨E⟩⟩ := exists_imageData hΦ h X.unit
  obtain ⟨O, ⟨F⟩⟩ := exists_imageData hΦ h X.odd
  have hE := E.isEquivalence
  have hF := F.isEquivalence
  obtain ⟨act, na, ha, ha'⟩ := exists_hom_over (X := L.tensor.obj (X.unit, X.odd)) (X' := X.odd)
    (Z := L'.tensor.obj (U, O)) (Z' := O)
    (e := Φ.toMonoidalHomomorphismData.tensorEnd E.hom F.hom) (e' := F.hom)
    (sq := tensorBraidSquares E.squares F.squares) (sq' := F.squares) hH hF
    (E.natural.tensor hE hF F.natural) (.tensor h hE hF E.monoidal F.monoidal) F.natural
    F.monoidal X.act
  obtain ⟨mul, nm, hm, hm'⟩ := exists_hom_over (X := L.tensor.obj (X.odd, X.odd)) (X' := X.unit)
    (Z := L'.tensor.obj (O, O)) (Z' := U)
    (e := Φ.toMonoidalHomomorphismData.tensorEnd F.hom F.hom) (e' := E.hom)
    (sq := tensorBraidSquares F.squares F.squares) (sq' := E.squares) hH hE
    (F.natural.tensor hF hF F.natural) (.tensor h hF hF F.monoidal F.monoidal) E.natural
    E.monoidal X.mul
  obtain ⟨loop, nl, hl, -⟩ := exists_hom_over hH hF F.natural F.monoidal F.natural F.monoidal X.loop
  exact ⟨⟨U, O, act, ha' (isEquivalence_tensorEnd hE hF) X.isEquivalence_act, mul,
    hm' (isEquivalence_tensorEnd hF hF) X.isEquivalence_mul, loop⟩, E, F, na, nm, nl, ha, hm, hl⟩

end FurtherProofs.EmergentFermions
