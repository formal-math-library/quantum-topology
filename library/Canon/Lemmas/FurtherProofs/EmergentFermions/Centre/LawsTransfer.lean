/-
The laws of the Drinfeld centre along monoidal equivalences.
-/
import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverTensorFamily
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PullHom
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PushHom
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.AssociatorCell
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.InverseCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Laws

/-!
# The laws of the centre pass along monoidal equivalences

Let `H` be a monoidal biequivalence. A half-braiding of `a` pushes forward to one of `H a`, and
the two sides of each law of the centre lie over the same sides at the images; so the laws pass
from the target of `H` to its source. A half-braiding of the unit object with its cells is pulled
back along the unit comparison of `H`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.imageBraiding`, `FurtherProofs.EmergentFermions.imageHom`: the
  images of half-braidings and of the 1-morphisms of the centre.
* `FurtherProofs.EmergentFermions.pullCentreUnit`: the unit of the centre.
* `FurtherProofs.EmergentFermions.centreLaws_of_areMonoidallyEquivalent`: a monoidal bicategory
  equivalent to one with `CentreLaws` has them.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}

/-- Cells over monoidal cells are monoidal. -/
theorem cellMonoidal_of_over {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
    [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] {P P' : B'} {X X' : B}
    {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'} {hA : BraidFamily MB.toTensorAssociator X}
    {hA' : BraidFamily MB.toTensorAssociator X'} {hD : BraidFamily MB'.toTensorAssociator P}
    {hD' : BraidFamily MB'.toTensorAssociator P'} {sq : BraidSquares H e hA hD}
    {sq' : BraidSquares H e' hA' hD'} {f : P ⟶ P'} {p : X ⟶ X'} {nf : f ≫ e' ≅ e ≫ H.map p}
    {γA : CellOver MB.toTensorAssociator hA hA' p} {γD : CellOver MB'.toTensorAssociator hD hD' f}
    {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
    {RA' : ∀ x y, MonoidalityCell MB.toTensorAssociator hA' x y}
    {RD : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD z w}
    {RD' : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD' z w}
    (he : Bicategory.IsEquivalence e) (hγ : CellsOver sq sq' nf γA γD)
    (hR : SquaresMonoidal sq RA RD) (hR' : SquaresMonoidal sq' RA' RD')
    (hm : CellMonoidal RD RD' γD) : CellMonoidal RA RA' γA := fun x y =>
  have hx := isEquivalence_id (H.obj x)
  have hy := isEquivalence_id (H.obj y)
  Pseudofunctor.OverCell.unique (isEquivalence_monoidalityEnd he hx hy)
    (overCell_cellMonoidalLeft hγ hx hy (hR' _ _ hx hy))
    (overCell_cellMonoidalRight hγ hx hy (hR _ _ hx hy)) (hm _ _)

section Image

variable {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B')) (hH : H.HTA1 MB MB')

/-- The image of a half-braiding under a monoidal equivalence. -/
abbrev imageBraiding {a : B} (h : TwoHalfBraiding MB a) : TwoHalfBraiding MB' (H.obj a) :=
  pushHalfBraiding E (isEquivalence_id (H.obj a)) h hH

/-- The squares of a half-braiding over its image. -/
abbrev imageSquare {a : B} (h : TwoHalfBraiding MB a) :
    BraidSquares H (𝟙 (H.obj a)) h.app (imageBraiding E hH h).app :=
  pushSquare E (isEquivalence_id (H.obj a)) h

/-- The image of a 1-morphism of the centre under a monoidal equivalence. -/
def imageHom {a a' : B} {h : TwoHalfBraiding MB a} {h' : TwoHalfBraiding MB a'}
    (f : TwoHalfBraiding.Hom h h') :
    TwoHalfBraiding.Hom (imageBraiding E hH h) (imageBraiding E hH h') where
  hom := H.map f.hom
  cell := pushCell E (isEquivalence_id (H.obj a')) (imageSquare E hH h) (imageSquare E hH h')
    (idNat (H.map f.hom)) f.cell
  natural := cellNatural_pushCell E (isEquivalence_id (H.obj a')) _ f.cell
    (squaresNatural_push E (isEquivalence_id (H.obj a)) h)
    (squaresNatural_push E (isEquivalence_id (H.obj a')) h') f.natural
  monoidal := cellMonoidal_pushCell E (isEquivalence_id (H.obj a')) _ f.cell
    (squaresNatural_push E (isEquivalence_id (H.obj a)) h)
    (squaresNatural_push E (isEquivalence_id (H.obj a')) h') f.natural
    (squaresMonoidal_push E (isEquivalence_id (H.obj a)) h)
    (squaresMonoidal_push E (isEquivalence_id (H.obj a')) h') f.monoidal

/-- A 1-morphism of the centre lies over its image. -/
theorem cellsOver_imageHom {a a' : B} {h : TwoHalfBraiding MB a} {h' : TwoHalfBraiding MB a'}
    (f : TwoHalfBraiding.Hom h h') :
    CellsOver (imageSquare E hH h) (imageSquare E hH h') (idNat (H.map f.hom)) f.cell
      (imageHom E hH f).cell :=
  cellsOver_pushCell E (isEquivalence_id (H.obj a')) (idNat (H.map f.hom)) f.cell
    (squaresNatural_push E (isEquivalence_id (H.obj a)) h)
    (squaresNatural_push E (isEquivalence_id (H.obj a')) h') f.natural

include E hH in
/-- The laws of the tensor product pass along monoidal equivalences. -/
theorem tensorLaws_of_image (L : TensorLaws MB') : TensorLaws MB := by
  have hi (a : B) : Bicategory.IsEquivalence (𝟙 (H.obj a)) := isEquivalence_id (H.obj a)
  have htt (a b : B) : Bicategory.IsEquivalence (H.tensorEnd (𝟙 (H.obj a)) (𝟙 (H.obj b))) :=
    isEquivalence_tensorEnd (hi a) (hi b)
  have hn {a : B} (h : TwoHalfBraiding MB a) := squaresNatural_push E (hi a) h
  have hm {a : B} (h : TwoHalfBraiding MB a) := squaresMonoidal_push E (hi a) h
  have hmm {a b : B} (h : TwoHalfBraiding MB a) (g : TwoHalfBraiding MB b) :=
    SquaresMonoidal.tensor hH (hi a) (hi b) (hm h) (hm g)
  constructor
  · intro a b h g x y z
    exact Pseudofunctor.OverCell.unique
      (isEquivalence_monoidalityEnd (isEquivalence_tensorEnd (htt a b) (hi x)) (hi y) (hi z))
      (overCell_cocycleA hH (hmm h g) (hi x) (hi y) (hi z)
        (SquaresNatural.tensor (hi a) (hi b) (hn h) (hn g)))
      (overCell_cocycleB hH (hmm h g) (hi x) (hi y) (hi z))
      (L.cocycle (imageBraiding E hH h) (imageBraiding E hH g) _ _ _)
  · intro a b c h g l
    exact cellMonoidal_of_over (isEquivalence_tensorEnd (htt a b) (hi c))
      (cellsOver_associatorCell hH) (SquaresMonoidal.tensor hH (htt a b) (hi c) (hmm h g) (hm l))
      (SquaresMonoidal.tensor hH (hi a) (htt b c) (hm h) (hmm g l))
      (L.associator (imageBraiding E hH h) (imageBraiding E hH g) (imageBraiding E hH l))
  · intro a b c d h g l m
    exact cellCompatible_of_over
      (isEquivalence_tensorEnd (isEquivalence_tensorEnd (htt a b) (hi c)) (hi d))
      (((cellsOver_associatorCell (sk := imageSquare E hH g) (sl := imageSquare E hH l) hH).tensor
        (isEquivalence_tensorEnd (htt a b) (hi c)) (hi d)
        (cellsOver_idCell (imageSquare E hH m))).compCell
          ((cellsOver_associatorCell hH).compCell
            ((cellsOver_idCell (imageSquare E hH h)).tensor (hi a)
              (isEquivalence_tensorEnd (htt b c) (hi d)) (cellsOver_associatorCell hH))))
      ((cellsOver_associatorCell hH).compCell (cellsOver_associatorCell hH))
      (overCell_pentagonator hH _ _ _ _)
      (L.cellCompatible_pentagonator (imageBraiding E hH h) (imageBraiding E hH g)
        (imageBraiding E hH l) (imageBraiding E hH m))

include E hH in
/-- Monoidality cells are 2-morphisms of the centre if those of the images are. -/
theorem cellCompatible_monoidality_of_image (L : CentreLaws MB') {a b c : B}
    (h : TwoHalfBraiding MB a) (g : TwoHalfBraiding MB b) (l : TwoHalfBraiding MB c) :
    CellCompatible
      (compCell (associatorCell MB.pentagonator h.app g.app l.app)
        (compCell (braidingCell h.squares h.monoidality (tensorFamily g.app l.app))
          (associatorCell MB.pentagonator g.app l.app h.app)))
      (compCell (tensorCell (braidingCell h.squares h.monoidality g.app) (idCell l.app))
        (compCell (associatorCell MB.pentagonator g.app h.app l.app)
          (tensorCell (idCell g.app) (braidingCell h.squares h.monoidality l.app))))
      (h.monoidality b c).hom := by
  have hi (a : B) : Bicategory.IsEquivalence (𝟙 (H.obj a)) := isEquivalence_id (H.obj a)
  have htt (a b : B) : Bicategory.IsEquivalence (H.tensorEnd (𝟙 (H.obj a)) (𝟙 (H.obj b))) :=
    isEquivalence_tensorEnd (hi a) (hi b)
  have hn := squaresNatural_push E (hi a) h
  have hm := squaresMonoidal_push E (hi a) h
  exact cellCompatible_of_over (isEquivalence_tensorEnd (htt a b) (hi c))
    ((cellsOver_associatorCell (sq := imageSquare E hH h) (sk := imageSquare E hH g)
      (sl := imageSquare E hH l) hH).compCell
      ((cellsOver_braidingCell (htt b c) hn hm
        fun _ _ _ hj => isEquivalence_tensorEnd (htt b c) hj).compCell
        (cellsOver_associatorCell hH)))
    (((cellsOver_braidingCell (sl := imageSquare E hH g) (hi b) hn hm
      fun _ _ _ hj => isEquivalence_tensorEnd (hi b) hj).tensor (htt a b) (hi c)
        (cellsOver_idCell (imageSquare E hH l))).compCell
      ((cellsOver_associatorCell hH).compCell
        ((cellsOver_idCell (imageSquare E hH g)).tensor (hi b) (htt a c)
          (cellsOver_braidingCell (hi c) hn hm
            fun _ _ _ hj => isEquivalence_tensorEnd (hi c) hj))))
    (hm _ _ (hi b) (hi c))
    (L.cellCompatible_monoidality (imageBraiding E hH h) (imageBraiding E hH g)
      (imageBraiding E hH l))

include E hH in
/-- The braiding of a tensor product is composed of those of its factors if this holds for
the images. -/
theorem braidingCell_composite_of_image (L : CentreLaws MB') {a b c : B}
    (h : TwoHalfBraiding MB a) (g : TwoHalfBraiding MB b) (l : TwoHalfBraiding MB c)
    (γ : CellOver MB.toTensorAssociator (tensorFamily h.app (tensorFamily l.app g.app))
      (tensorFamily (tensorFamily h.app l.app) g.app) (MB.assocInvApp a c b))
    (hγ : CellCompatible (idCell _)
      (compCell (associatorCell MB.pentagonator h.app l.app g.app) γ) (MB.assocUnitIso a c b).hom) :
    braidingCell (tensorFamilySquares h.squares g.squares)
        (tensorMonoidality MB.pentagonator h.monoidality g.monoidality) l.app =
      compCell (associatorCell MB.pentagonator h.app g.app l.app)
        (compCell (tensorCell (idCell h.app) (braidingCell g.squares g.monoidality l.app))
          (compCell γ (compCell
            (tensorCell (braidingCell h.squares h.monoidality l.app) (idCell g.app))
            (associatorCell MB.pentagonator l.app h.app g.app)))) := by
  have hi (a : B) : Bicategory.IsEquivalence (𝟙 (H.obj a)) := isEquivalence_id (H.obj a)
  have htt (a b : B) : Bicategory.IsEquivalence (H.tensorEnd (𝟙 (H.obj a)) (𝟙 (H.obj b))) :=
    isEquivalence_tensorEnd (hi a) (hi b)
  have hn {a : B} (h : TwoHalfBraiding MB a) := squaresNatural_push E (hi a) h
  have hm {a : B} (h : TwoHalfBraiding MB a) := squaresMonoidal_push E (hi a) h
  have nγ : CellNatural _ _ γ :=
    cellNatural_of_unit (MB.assocUnitIso a c b) (MB.assocCounitIso a c b)
      (associatorCell_cellNatural MB.pentagonator h.squares l.squares g.squares) hγ
  have hγ' := cellsOver_pushCell E (isEquivalence_tensorEnd (htt a c) (hi b))
    (ωInvSquareAt (𝟙 (H.obj a)) (𝟙 (H.obj c)) (𝟙 (H.obj b))) γ
    (SquaresNatural.tensor (hi a) (htt c b) (hn h)
      (SquaresNatural.tensor (hi c) (hi b) (hn l) (hn g)))
    (SquaresNatural.tensor (htt a c) (hi b)
      (SquaresNatural.tensor (hi a) (hi c) (hn h) (hn l)) (hn g)) nγ
  have e := L.braidingCell_composite (imageBraiding E hH h) (imageBraiding E hH g)
    (imageBraiding E hH l) _ (cellCompatible_of_under E (isEquivalence_tensorEnd (htt a c) (hi b))
      (cellsOver_idCell _) ((cellsOver_associatorCell hH).compCell hγ') overCell_assocUnit hγ)
  refine funext fun x => Iso.ext (Pseudofunctor.OverCell.unique
    (isEquivalence_endRight (isEquivalence_tensorEnd (htt a b) (hi c)) x)
    (cellsOver_braidingCell (hi c) (SquaresNatural.tensor (hi a) (hi b) (hn h) (hn g))
      (SquaresMonoidal.tensor hH (hi a) (hi b) (hm h) (hm g))
      (fun _ _ _ hj => isEquivalence_tensorEnd (hi c) hj) (𝟙 (H.obj x)) (hi x))
    (((cellsOver_associatorCell hH).compCell (((cellsOver_idCell (imageSquare E hH h)).tensor
      (hi a) (htt b c) (cellsOver_braidingCell (hi c) (hn g) (hm g)
        fun _ _ _ hj => isEquivalence_tensorEnd (hi c) hj)).compCell (hγ'.compCell
      (((cellsOver_braidingCell (hi c) (hn h) (hm h)
        fun _ _ _ hj => isEquivalence_tensorEnd (hi c) hj).tensor (htt a c) (hi b)
        (cellsOver_idCell (imageSquare E hH g))).compCell (cellsOver_associatorCell hH)))))
      (𝟙 (H.obj x)) (hi x)) (congrArg Iso.hom (congrFun e (H.obj x))))

omit [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
variable (MB) in
/-- An inverse right unitor tensored with an identity is an equivalence. -/
theorem isEquivalence_rInvTensor (A D : B) :
    Bicategory.IsEquivalence (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 D)) :=
  Bicategory.IsEquivalence.map' (tensorRightBy MB.toTensorAssociator D)
    ⟨MB.tensorUnit.rApp A, ⟨(MB.tensorUnit.rCounitIso A).symm⟩,
      ⟨MB.tensorUnit.rUnitIso A⟩⟩

/-- The middle 2-unitor lies over the middle 2-unitor. -/
theorem overCell_mu (hH' : H.HTA2 MB MB') {P Q : B'} {A D : B} {e₁ : P ⟶ H.obj A}
    {e₂ : Q ⟶ H.obj D} (h₁ : Bicategory.IsEquivalence e₁) (h₂ : Bicategory.IsEquivalence e₂) :
    H.toPseudofunctor.OverCell
      (H.tensorSquare (δEndSquareAt e₁) (H.toPseudofunctor.idOver e₂))
      (H.toPseudofunctor.compOver (H.ωSquareAt e₁ H.ι.hom e₂)
        (H.tensorSquare (H.toPseudofunctor.idOver e₁) (γSquareAt e₂)))
      (MB'.twoUnitors.mu P Q).hom (MB.twoUnitors.mu A D).hom := by
  have hι : Bicategory.IsEquivalence H.ι.hom := ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
  have he := isEquivalence_tensorEnd (isEquivalence_tensorEnd h₁ hι) h₂
  have hs := H.toPseudofunctor.overCell_reflect₂ he
    (H.toPseudofunctor.compOver (H.ωSquareAt e₁ H.ι.hom e₂)
        (H.tensorSquare (H.toPseudofunctor.idOver e₁) (γSquareAt e₂)))
    (H.tensorSquare (δEndSquareAt e₁) (H.toPseudofunctor.idOver e₂))
    (MB'.twoUnitors.middleApp P Q).hom
  have e := Pseudofunctor.OverCell.unique (isEquivalence_tensorEnd h₁ h₂)
    ((hs.whiskerLeft (H.tensorSquare (δSquareAt e₁) (H.toPseudofunctor.idOver e₂))).comp
      ((overCell_tensorator _ _ _ _).comp ((overCell_tensor overCell_rCounit
        (Pseudofunctor.OverCell.leftUnitor_hom _)).comp overCell_tensorIdIso)))
    (overCell_middle hH' e₁ e₂) rfl
  have e' := (isEquivalence_rInvTensor MB A D).whiskerLeft_injective ((cancel_mono
    (tensorator MB.tensor _ _ _ _ ≪≫ MB.tensorHomIso (MB.tensorUnit.rCounitIso A) (λ_ (𝟙 D)) ≪≫
      MB.tensorIdIso A D).hom).1 e)
  exact Pseudofunctor.OverCell.inv (t := MB'.twoUnitors.middleApp P Q)
    (s := MB.twoUnitors.middleApp A D) (e' ▸ hs)

section Unit

variable (U : CentreUnit MB')

omit [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
variable (H) in
/-- The unit comparison is an equivalence. -/
theorem isEquivalence_ι : Bicategory.IsEquivalence H.ι.hom := ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩

variable (H) in
/-- The squares of the half-braiding of the unit over that of the unit of the target. -/
abbrev unitSquares : BraidSquares H H.ι.hom (pullApp (isEquivalence_ι H) U.braiding)
    U.braiding.app :=
  pullSquare (isEquivalence_ι H) U.braiding

/-- The cell over the left unitor. -/
def leftOver {a : B} (g : TwoHalfBraiding MB a) : CellOver MB.toTensorAssociator
    (tensorFamily (pullApp (isEquivalence_ι H) U.braiding) g.app) g.app (MB.tensorUnit.lApp a) :=
  pullCell (isEquivalence_tensorEnd (isEquivalence_ι H) (isEquivalence_id _))
    (tensorBraidSquares (unitSquares H U) (imageSquare E hH g)) (imageSquare E hH g)
    (γSquareAt (𝟙 _)) (U.left (imageBraiding E hH g))

/-- The cell over the right unitor. -/
def rightOver {a : B} (g : TwoHalfBraiding MB a) : CellOver MB.toTensorAssociator
    (tensorFamily g.app (pullApp (isEquivalence_ι H) U.braiding)) g.app (MB.tensorUnit.rApp a) :=
  pullCell (isEquivalence_tensorEnd (isEquivalence_id _) (isEquivalence_ι H))
    (tensorBraidSquares (imageSquare E hH g) (unitSquares H U)) (imageSquare E hH g)
    (δEndSquareAt (𝟙 _)) (U.right (imageBraiding E hH g))

variable {a : B} (g : TwoHalfBraiding MB a)

/-- Naturality squares of a composite half-braiding with the unit lie over one another. -/
theorem squaresNatural_unitLeft : SquaresNatural
    (tensorBraidSquares (unitSquares H U) (imageSquare E hH g))
    (tensorFamilySquares (pullNat (isEquivalence_ι H) U.braiding) g.squares)
    (tensorFamilySquares U.braiding.squares (imageBraiding E hH g).squares) :=
  SquaresNatural.tensor (isEquivalence_ι H) (isEquivalence_id _)
    (squaresNatural_pull (isEquivalence_ι H) U.braiding) (squaresNatural_push E _ g)

/-- Naturality squares of a composite half-braiding with the unit lie over one another. -/
theorem squaresNatural_unitRight : SquaresNatural
    (tensorBraidSquares (imageSquare E hH g) (unitSquares H U))
    (tensorFamilySquares g.squares (pullNat (isEquivalence_ι H) U.braiding))
    (tensorFamilySquares (imageBraiding E hH g).squares U.braiding.squares) :=
  SquaresNatural.tensor (isEquivalence_id _) (isEquivalence_ι H)
    (squaresNatural_push E _ g) (squaresNatural_pull (isEquivalence_ι H) U.braiding)

/-- The cells over left unitors lie over one another. -/
theorem cellsOver_leftOver : CellsOver
    (tensorBraidSquares (unitSquares H U) (imageSquare E hH g)) (imageSquare E hH g)
    (γSquareAt (𝟙 _)) (leftOver E hH U g) (U.left (imageBraiding E hH g)) :=
  cellsOver_pullCell (isEquivalence_tensorEnd (isEquivalence_ι H) (isEquivalence_id _))
    (γSquareAt (𝟙 _)) _ (squaresNatural_unitLeft E hH U g) (squaresNatural_push E _ g)
    (U.left_natural _)

/-- The cells over right unitors lie over one another. -/
theorem cellsOver_rightOver : CellsOver
    (tensorBraidSquares (imageSquare E hH g) (unitSquares H U)) (imageSquare E hH g)
    (δEndSquareAt (𝟙 _)) (rightOver E hH U g) (U.right (imageBraiding E hH g)) :=
  cellsOver_pullCell (isEquivalence_tensorEnd (isEquivalence_id _) (isEquivalence_ι H))
    (δEndSquareAt (𝟙 _)) _ (squaresNatural_unitRight E hH U g) (squaresNatural_push E _ g)
    (U.right_natural _)

/-- A unit of the centre is pulled back along a monoidal equivalence. -/
def pullCentreUnit (hH' : H.HTA2 MB MB') : CentreUnit MB where
  braiding := pullHalfBraiding (isEquivalence_ι H) U.braiding hH
  left := leftOver E hH U
  left_natural g := cellNatural_pullCell _ (γSquareAt (𝟙 _)) _ (squaresNatural_unitLeft E hH U g)
    (squaresNatural_push E _ g) (U.left_natural _)
  left_monoidal g := cellMonoidal_pullCell _ (γSquareAt (𝟙 _)) _ (squaresNatural_unitLeft E hH U g)
    (squaresNatural_push E _ g) (U.left_natural _)
    (SquaresMonoidal.tensor hH (isEquivalence_ι H) (isEquivalence_id _)
      (squaresMonoidal_pull (isEquivalence_ι H) U.braiding) (squaresMonoidal_push E _ g))
    (squaresMonoidal_push E _ g) (U.left_monoidal _)
  left_square {_ _ g g'} f := cellCompatible_of_over
    (isEquivalence_tensorEnd (isEquivalence_ι H) (isEquivalence_id _))
    (((cellsOver_idCell (unitSquares H U)).tensor (isEquivalence_ι H) (isEquivalence_id _)
      (cellsOver_imageHom E hH f)).compCell (cellsOver_leftOver E hH U g'))
    ((cellsOver_leftOver E hH U g).compCell (cellsOver_imageHom E hH f))
    (overCell_lNat (idNat (H.map f.hom))) (U.left_square (imageHom E hH f))
  right := rightOver E hH U
  right_natural g := cellNatural_pullCell _ (δEndSquareAt (𝟙 _)) _
    (squaresNatural_unitRight E hH U g) (squaresNatural_push E _ g) (U.right_natural _)
  right_monoidal g := cellMonoidal_pullCell _ (δEndSquareAt (𝟙 _)) _
    (squaresNatural_unitRight E hH U g) (squaresNatural_push E _ g) (U.right_natural _)
    (SquaresMonoidal.tensor hH (isEquivalence_id _) (isEquivalence_ι H)
      (squaresMonoidal_push E _ g) (squaresMonoidal_pull (isEquivalence_ι H) U.braiding))
    (squaresMonoidal_push E _ g) (U.right_monoidal _)
  right_square {_ _ g g'} f := cellCompatible_of_over
    (isEquivalence_tensorEnd (isEquivalence_id _) (isEquivalence_ι H))
    (((cellsOver_imageHom E hH f).tensor (isEquivalence_id _) (isEquivalence_ι H)
      (cellsOver_idCell (unitSquares H U))).compCell (cellsOver_rightOver E hH U g'))
    ((cellsOver_rightOver E hH U g).compCell (cellsOver_imageHom E hH f))
    (overCell_rNat (idNat (H.map f.hom))) (U.right_square (imageHom E hH f))
  mu h g := cellCompatible_of_over
    (isEquivalence_tensorEnd (isEquivalence_tensorEnd (isEquivalence_id _) (isEquivalence_ι H))
      (isEquivalence_id _))
    ((cellsOver_rightOver E hH U h).tensor
      (isEquivalence_tensorEnd (isEquivalence_id _) (isEquivalence_ι H)) (isEquivalence_id _)
      (cellsOver_idCell (imageSquare E hH g)))
    ((cellsOver_associatorCell hH).compCell ((cellsOver_idCell (imageSquare E hH h)).tensor
      (isEquivalence_id _) (isEquivalence_tensorEnd (isEquivalence_ι H) (isEquivalence_id _))
      (cellsOver_leftOver E hH U g)))
    (overCell_mu hH' (isEquivalence_id _) (isEquivalence_id _))
    (U.mu (imageBraiding E hH h) (imageBraiding E hH g))

end Unit

end Image

/-- **The laws of the centre pass along monoidal equivalences.** -/
theorem centreLaws_of_areMonoidallyEquivalent (k : Type w) [Field k]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    (h : AreMonoidallyEquivalent k MB MB') (L : CentreLaws MB') : CentreLaws MB := by
  obtain ⟨H', -, he⟩ := h
  let H := H'.toMonoidalHomomorphismData
  have hH : H.HTA1 MB MB' := H'.hta1
  have hH' : H.HTA2 MB MB' := H'.hta2
  have hb : H.toPseudofunctor.IsBiequivalence := he.isBiequivalence
  have := hb.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb (Pseudofunctor.id B')
  exact
    { toTensorLaws := tensorLaws_of_image E hH L.toTensorLaws
      exists_unit := L.exists_unit.map fun U => pullCentreUnit E hH U hH'
      braiding := fun {a b} h g =>
        have ha := isEquivalence_id (H.obj a)
        have hb := isEquivalence_id (H.obj b)
        have hm := squaresMonoidal_push E ha h
        have hm' := squaresMonoidal_push E hb g
        cellMonoidal_of_over (isEquivalence_tensorEnd ha hb)
          (cellsOver_braidingCell hb (squaresNatural_push E ha h) hm
            fun _ _ _ hi => isEquivalence_tensorEnd hb hi)
          (SquaresMonoidal.tensor hH ha hb hm hm') (SquaresMonoidal.tensor hH hb ha hm' hm)
          (L.braiding (imageBraiding E hH h) (imageBraiding E hH g))
      cellCompatible_monoidality := cellCompatible_monoidality_of_image E hH L
      braidingCell_composite := braidingCell_composite_of_image E hH L }

end FurtherProofs.EmergentFermions
end
