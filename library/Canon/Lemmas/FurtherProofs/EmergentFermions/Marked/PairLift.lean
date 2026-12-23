/-
The odd pair of the marked objects as an image.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InverseObjects
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkedPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Images

/-!
# Images of odd pairs among the marked objects

A monoidal homomorphism to marked objects carries an odd pair to that of the marked objects if the
homomorphism below carries it to the unit, with the marks as cells of the fermion.

## Main definitions and results

* `FurtherProofs.EmergentFermions.markedCells`: the cells of the odd pair of the marked objects.
* `FurtherProofs.EmergentFermions.isImage_markedCells`
-/

universe w w₁ v₁ v u₁ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)

/-- Equivalences below that commute with the marks are equivalences. -/
theorem isEquivalence_marked {X Y : (marked μ).Obj} {f : X ⟶ Y}
    (hf : Bicategory.IsEquivalence (Restriction.Hom.hom f)) : Bicategory.IsEquivalence f := by
  obtain ⟨g, ⟨η⟩, ⟨θ⟩⟩ := hf
  let E := (marked μ).equivalence (X := X) (Y := Y) (.mkOfAdjointifyCounit η θ)
    (Restriction.Hom.mem f) (CellsCommute.inv (Restriction.Hom.mem f))
  exact ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

variable [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k) (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))

/-- The cells of the odd pair. -/
def markedCells : OddCells (marked μ).monoidal.toTensorAssociator where
  unit := (marked μ).unitObj
  odd := oddObject μ hD
  unitCells := (unitMarked μ).braiding.cells
  oddCells := (oddBraided μ hD).braiding.cells
  act := (marked μ).monoidal.tensorUnit.lApp (oddObject μ hD)
  actCell x := Restriction.iso (U.left U.braiding x.obj)
  mul := (oddSquare μ hD).hom
  mulCell x := Restriction.iso (U.left U.braiding x.obj)
  loop := (oddMarkHom μ hD hs).hom
  loopCell := (oddMarkHom μ hD hs).cell

section Lift

variable {μ} {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {K : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit} {h₁ : K.HTA1 MB MD} {h₂ : K.HTA2 MB MD}
  {m : ∀ x, (marked μ).Mark (K.obj x)} (hK : (marked μ).MonoidalLifts (.ofData K h₁ h₂) m)

/-- Images below are images among the marked objects. -/
def Restriction.MonoidalLifts.imageData {a : B} {z : (marked μ).Obj}
    {h : TwoHalfBraiding MD z.obj} (ha : (marked μ).Admits z h)
    {X : BraidingCells MB.toTensorAssociator a} (I : X.ImageData K h.cells)
    (hI : (marked μ).Mem z.mark (m a) I.hom) : X.ImageData
      hK.homomorphism.toMonoidalHomomorphismData (Restriction.halfBraiding h ha).cells where
  hom := ⟨I.hom, hI⟩
  isEquivalence := isEquivalence_marked μ I.isEquivalence
  squares := hK.squares ha (e := ⟨I.hom, hI⟩) I.squares
  natural := hK.squaresNatural_squares ha (e := ⟨I.hom, hI⟩) I.natural
  monoidal := hK.squaresMonoidal_squares ha (e := ⟨I.hom, hI⟩) I.monoidal

variable {X : OddCells MB.toTensorAssociator} {I₀ : X.unitCells.ImageData K U.braiding.cells}
  {I : X.oddCells.ImageData K U.braiding.cells}

/-- **The odd pair of the marked objects as an image.** -/
theorem isImage_markedCells (hm₀ : (marked μ).Mem (marked μ).unitMark (m X.unit) I₀.hom)
    (hm : (marked μ).Mem (oddObject μ hD).mark (m X.odd) I.hom)
    {na : MD.tensorUnit.lApp MD.tensorUnit.unit ≫ I.hom ≅ K.tensorEnd I₀.hom I.hom ≫ K.map X.act}
    {nm : MD.tensorUnit.lApp MD.tensorUnit.unit ≫ I₀.hom ≅ K.tensorEnd I.hom I.hom ≫ K.map X.mul}
    {nl : s ≫ I.hom ≅ I.hom ≫ K.map X.loop}
    (ha : CellsOver (tensorBraidSquares I₀.squares I.squares) I.squares na X.actCell
      (U.left U.braiding))
    (hc : CellsOver (tensorBraidSquares I.squares I.squares) I₀.squares nm X.mulCell
      (U.left U.braiding))
    (hγ : ∀ x, CellsCommute X.oddCells.squares X.oddCells.squares (𝟙 x) (X.loopCell x)
      (X.loopCell x))
    (hl : ∀ x, CellAtOver I.squares I.squares nl (𝟙 _) (m x).1 (X.loopCell x)) :
    X.IsImage hK.homomorphism.toMonoidalHomomorphismData (markedCells μ hD hs) := by
  refine ⟨hK.imageData (admits_unitBraiding μ) I₀ hm₀, hK.imageData (admits_oddObject μ hD) I hm,
    Restriction.iso na, Restriction.iso nm, Restriction.iso nl,
    fun _ _ i hi => Restriction.Cell.ext (ha _ (Restriction.isEquivalence_hom hi)),
    fun _ _ i hi => Restriction.Cell.ext (hc _ (Restriction.isEquivalence_hom hi)),
    fun z x i hi => Restriction.Cell.ext ?_⟩
  have hi' := Restriction.isEquivalence_hom hi
  obtain ⟨r, hr⟩ := exists_cellAtOver I.squares I.squares nl I.isEquivalence hi' (X.loopCell x)
  have h₁ := hr.cellsCommute I.isEquivalence I.natural I.natural hi' (.id _)
    (whiskerLeftIso (Restriction.Hom.hom i) (K.mapId x).symm) (hl x) (hγ x)
  have h₂ : z.mark.1 = r := CellsCommute.source_unique (X := unitBraided U) (X' := unitBraided U)
    hi' i.mem h₁
  rw [← h₂] at hr
  exact hr

end Lift

end FurtherProofs.EmergentFermions
