/-
1-morphisms between images of odd pairs.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# 1-morphisms between images of odd pairs

Let `H` be a locally full and faithful monoidal homomorphism whose values cover the target. Then
1-morphisms and 2-morphisms between images of half-braidings exist under given ones, so 1-morphisms
of odd pairs have images too.

* `FurtherProofs.EmergentFermions.OddPair.exists_hom`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}
  {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
  [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k) (hH : ∀ z : D, ∃ c : ObjectCover H.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))

section

variable {a b : B} {Z Z' : HalfBraided MD} {hA : BraidFamily MB.toTensorAssociator a}
  {hA' : BraidFamily MB.toTensorAssociator b} {e : Z.obj ⟶ H.obj a} {e' : Z'.obj ⟶ H.obj b}
  {sq : BraidSquares H e hA Z.braiding.app} {sq' : BraidSquares H e' hA' Z'.braiding.app}
  (he' : Bicategory.IsEquivalence e') (f g : Z ⟶ Z') {p q : a ⟶ b}
  {nf : TwoHalfBraiding.Hom.hom f ≫ e' ≅ e ≫ H.map p}
  {ng : TwoHalfBraiding.Hom.hom g ≫ e' ≅ e ≫ H.map q}
  {γ : CellOver MB.toTensorAssociator hA hA' p} {δ : CellOver MB.toTensorAssociator hA hA' q}

include hD hH he'

/-- There is a retract under a given one. -/
theorem nonempty_retract_of_cover (hf : CellsOver sq sq' nf γ (TwoHalfBraiding.Hom.cell f))
    (hg : CellsOver sq sq' ng δ (TwoHalfBraiding.Hom.cell g)) (r : Retract p q)
    (hi : CellCompatible γ δ r.i) (hr : CellCompatible δ γ r.r) : Nonempty (Retract f g) :=
  ⟨⟨⟨Pseudofunctor.under₂ (F := H.toPseudofunctor) he' nf ng r.i,
      cellCompatible_of_cover k hD hH he' hf hg (TwoHalfBraiding.Hom.natural f)
        (TwoHalfBraiding.Hom.natural g) (Pseudofunctor.overCell_under₂ he' _ _ _) hi⟩,
    ⟨Pseudofunctor.under₂ (F := H.toPseudofunctor) he' ng nf r.r,
      cellCompatible_of_cover k hD hH he' hg hf (TwoHalfBraiding.Hom.natural g)
        (TwoHalfBraiding.Hom.natural f) (Pseudofunctor.overCell_under₂ he' _ _ _) hr⟩,
    Subtype.ext (Pseudofunctor.OverCell.unique_under he'
      ((Pseudofunctor.overCell_under₂ he' nf ng r.i).comp
        (Pseudofunctor.overCell_under₂ he' ng nf r.r)) (Pseudofunctor.OverCell.refl nf)
      r.retract)⟩⟩

/-- There is an isomorphism under a given one. -/
theorem nonempty_iso_of_cover (hf : CellsOver sq sq' nf γ (TwoHalfBraiding.Hom.cell f))
    (hg : CellsOver sq sq' ng δ (TwoHalfBraiding.Hom.cell g)) (i : p ≅ q)
    (hi : CellCompatible γ δ i.hom) : Nonempty (f ≅ g) :=
  ⟨HalfBraided.isoMk (Pseudofunctor.under₂Iso (F := H.toPseudofunctor) he' nf ng i)
    (cellCompatible_of_cover k hD hH he' hf hg (TwoHalfBraiding.Hom.natural f)
      (TwoHalfBraiding.Hom.natural g) (Pseudofunctor.overCell_under₂ he' _ _ _) hi)⟩

end

variable [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

include hD hH

/-- There is a 1-morphism under a given one. -/
theorem exists_hom_of_cover {a b : B} {Z Z' : HalfBraided MD}
    {X : BraidingCells MB.toTensorAssociator a} {X' : BraidingCells MB.toTensorAssociator b}
    (E : X.ImageData H Z.braiding.cells) (E' : X'.ImageData H Z'.braiding.cells) {p : a ⟶ b}
    {γ : CellOver MB.toTensorAssociator X.app X'.app p} (hγ : CellNatural X.squares X'.squares γ)
    (hγ' : CellMonoidal X.monoidality X'.monoidality γ) :
    ∃ (f : Z ⟶ Z') (e' : H.obj b ⟶ Z'.obj)
      (nf : TwoHalfBraiding.Hom.hom f ≫ E'.hom ≅ E.hom ≫ H.map p), Bicategory.IsEquivalence e' ∧
        Nonempty (TwoHalfBraiding.Hom.hom f ≅ E.hom ≫ H.map p ≫ e') ∧
          CellsOver E.squares E'.squares nf γ (TwoHalfBraiding.Hom.cell f) := by
  obtain ⟨r, ⟨η⟩, ⟨ζ⟩⟩ := E'.isEquivalence
  let nf : (E.hom ≫ H.map p ≫ r) ≫ E'.hom ≅ E.hom ≫ H.map p :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ ζ ≪≫ ρ_ _)
  obtain ⟨δ, hδ, hδ', h⟩ := exists_cellsOver_of_cover k hD hH E'.isEquivalence E.natural E'.natural
    nf E.monoidal E'.monoidal hγ hγ'
  exact ⟨⟨_, δ, hδ, hδ'⟩, r, nf, ⟨E'.hom, ⟨ζ.symm⟩, ⟨η.symm⟩⟩, ⟨Iso.refl _⟩, h⟩

/-- **1-morphisms of odd pairs have images.** -/
theorem OddPair.exists_hom {L : TensorLaws MD} {X X' : OddCells MB.toTensorAssociator}
    (φ : X.Hom X') {Z Z' : OddPair L} (hZ : X.IsImage H Z.cells) (hZ' : X'.IsImage H Z'.cells) :
    ∃ (ψ : Z.Hom Z') (e : Z.odd.obj ⟶ H.obj X.odd) (e' : H.obj X'.odd ⟶ Z'.odd.obj),
      Bicategory.IsEquivalence e ∧ Bicategory.IsEquivalence e' ∧
        Nonempty (TwoHalfBraiding.Hom.hom ψ.onOdd ≅ e ≫ H.map φ.onOdd ≫ e') := by
  obtain ⟨E, E₁, na, nm, nl, ha, hm, hl⟩ := hZ
  obtain ⟨E', E₁', na', nm', nl', ha', hm', hl'⟩ := hZ'
  obtain ⟨f, r, nf, hr, ⟨j⟩, hf⟩ := exists_hom_of_cover k hD hH (Z := Z.unit) (Z' := Z'.unit) E E'
    φ.unit_natural φ.unit_monoidal
  obtain ⟨g, r', ng, hr', hj, hg⟩ := exists_hom_of_cover k hD hH (Z := Z.odd) (Z' := Z'.odd) E₁ E₁'
    φ.odd_natural φ.odd_monoidal
  obtain ⟨i₁⟩ := nonempty_iso_of_cover k hD hH E₁'.isEquivalence (Z.act ≫ g)
    (L.tensor.map (f ×ₘ g) ≫ Z'.act) (ha.compCell hg)
    ((CellsOver.tensor E.isEquivalence E₁.isEquivalence hf hg).compCell ha') φ.act φ.act_compatible
  obtain ⟨i₂⟩ := nonempty_retract_of_cover k hD hH E'.isEquivalence (Z.mul ≫ f)
    (L.tensor.map (g ×ₘ g) ≫ Z'.mul) (hm.compCell hf)
    ((CellsOver.tensor E₁.isEquivalence E₁.isEquivalence hg hg).compCell hm') φ.mul
    φ.mul_compatible φ.mul_compatible'
  obtain ⟨i₃⟩ := nonempty_iso_of_cover k hD hH E₁'.isEquivalence (Z.loop ≫ g) g (hl.compCell hg) hg
    φ.absorb φ.absorb_compatible
  obtain ⟨i₄⟩ := nonempty_iso_of_cover k hD hH E₁'.isEquivalence (g ≫ Z'.loop) g (hg.compCell hl')
    hg φ.absorb' φ.absorb'_compatible
  exact ⟨⟨f, isEquivalence_of_below f (.of_iso j.symm (E.isEquivalence.comp
    ((SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor φ.isEquivalence).comp hr))),
    g, i₁, i₂, i₃, i₄⟩, E₁.hom, r', E₁.isEquivalence, hr', hj⟩

end FurtherProofs.EmergentFermions
