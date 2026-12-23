/-
Restricted half-braidings extend back to all 1-morphisms between marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Trivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.UnitMarks

/-!
# Restricted half-braidings and trivialisations

A half-braiding that restricts to the marked objects extends its restriction to all 1-morphisms
between them. Trivialised double half-braidings with the unit restrict as well, for each of the
marks of the unit.

* `FurtherProofs.EmergentFermions.MarkedBraiding.restrictedExtension`
* `FurtherProofs.EmergentFermions.Trivialisation.restricted`
* `FurtherProofs.EmergentFermions.Restriction.Lifts.isLinear_central`: linearity of the restricted
  central homomorphism.
-/

universe x w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- The squares of a half-braiding extend its restriction to marked objects. -/
def MarkedBraiding.restrictedExtension {X : R.Obj} {h : TwoHalfBraiding MC X.obj}
    (hX : R.Admits X h) : (ofHalfBraiding (Restriction.halfBraiding h hX)).Extension where
  square _ _ f := h.squares f
  square_eq _ := rfl
  naturality _ _ _ _ η := h.braid.naturality_naturality η
  comp _ _ _ f g := h.braid.naturality_sqVPaste f g
  monoidality_naturality _ _ _ _ f g := h.monoidality_naturality f g

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MC} {m : ∀ z, R.Mark (K.obj z)}
  (hK : R.Lifts K m)

/-- **Trivialised double half-braidings with the unit**, among marked objects. -/
def Trivialisation.restricted {U : CentreUnit MC} (t : Trivialisation K (unitBraided U))
    {u : R.Mark MC.tensorUnit.unit} (hu : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding) :
    Trivialisation hK.central (Restriction.unitWith hu) where
  iso b := Restriction.iso (t.iso b)
  central b y := Restriction.Cell.ext (t.central b y.obj)
  naturality f := Restriction.Cell.ext (t.naturality f)
  tensor b b' := by
    obtain ⟨T, hT, hT'⟩ := t.tensor b b'
    exact ⟨Restriction.iso T, Restriction.Cell.ext hT, Restriction.Cell.ext hT'⟩

/-- The central homomorphism to marked objects is linear. -/
theorem Restriction.Lifts.isLinear_central {k : Type*} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
    (h : K.toPseudofunctor.IsLinear k) : hK.central.toPseudofunctor.IsLinear k where
  additive a b := ⟨Restriction.Cell.ext (h.additive a b).map_add⟩
  linear a b := ⟨fun η r => Restriction.Cell.ext ((h.linear a b).map_smul η r)⟩

end FurtherProofs.EmergentFermions
