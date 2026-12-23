/-
The odd object of the marked objects with its square.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.OddMark

/-!
# The odd pair of the marked objects

The unit with the negative mark is an odd object in the centre of the marked objects: its square is
the unit with its own mark, both along the left unitor.

* `FurtherProofs.EmergentFermions.markedPair`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
  [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k)

/-- The square of the negative mark of the unit is the mark of the unit. -/
theorem tensorMark_oddObject : (marked μ).tensorMark (oddObject μ hD).mark (oddObject μ hD).mark =
    (marked μ).tensorMark (marked μ).unitMark (marked μ).unitMark :=
  Subtype.ext <| (passing_tensorMark_neg_left hD _ _).trans <|
    (congrArg negCell (passing_tensorMark_neg_right hD _ _)).trans (Iso.ext (neg_neg _))

/-- The left unitor from the square of the odd object to the unit. -/
def oddSquare : Bicategory.Equivalence
    ((marked μ).monoidal.tensorObj (oddObject μ hD) (oddObject μ hD)) (marked μ).unitObj :=
  (marked μ).equivalence (appEquivalence MD.tensorUnit.leftUnitor MD.tensorUnit.unit)
    (Eq.subst (motive := fun γ => (marked μ).Mem γ (marked μ).unitMark _)
      (tensorMark_oddObject μ hD).symm ((marked μ).left_mem (marked μ).unitMark))
    (Eq.subst (motive := fun γ => (marked μ).Mem (marked μ).unitMark γ _)
      (tensorMark_oddObject μ hD).symm ((marked μ).leftInv_mem (marked μ).unitMark))

variable (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))
  (L : TensorLaws (marked μ).monoidal)

/-- The product of the unit and the odd object in the centre. -/
def oddAct : L.tensor.obj (unitMarked μ, oddBraided μ hD) ⟶ oddBraided μ hD where
  hom := (marked μ).monoidal.tensorUnit.lApp (oddObject μ hD)
  cell x := Restriction.iso (U.left U.braiding x.obj)
  natural f := Restriction.Cell.ext (U.left_natural U.braiding f.hom)
  monoidal x y := Restriction.Cell.ext (U.left_monoidal U.braiding x.obj y.obj)

/-- The square of the odd object in the centre. -/
def oddMul : L.tensor.obj (oddBraided μ hD, oddBraided μ hD) ⟶ unitMarked μ where
  hom := (oddSquare μ hD).hom
  cell x := Restriction.iso (U.left U.braiding x.obj)
  natural f := Restriction.Cell.ext (U.left_natural U.braiding f.hom)
  monoidal x y := Restriction.Cell.ext (U.left_monoidal U.braiding x.obj y.obj)

/-- **The odd pair of the marked objects.** -/
def markedPair : OddPair L where
  unit := unitMarked μ
  odd := oddBraided μ hD
  act := oddAct μ hD L
  isEquivalence_act := isEquivalence_of_below _
    (Bicategory.isEquivalence_app (marked μ).monoidal.tensorUnit.leftUnitor (oddObject μ hD))
  mul := oddMul μ hD L
  isEquivalence_mul := isEquivalence_of_below _
    ⟨(oddSquare μ hD).inv, ⟨(oddSquare μ hD).unit⟩, ⟨(oddSquare μ hD).counit⟩⟩
  loop := oddMarkHom μ hD hs

end FurtherProofs.EmergentFermions
