import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Central
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# Images of half-braidings among marked objects

A monoidal homomorphism to marked objects carries a half-braiding to a half-braiding of a marked
object if the homomorphism below carries it to the half-braiding below: the squares are the same.

## Main definitions

* `FurtherProofs.EmergentFermions.Restriction.MonoidalLifts.squares`
-/

universe x w v u u₁ v₁ w₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D} {R : Restriction.{x} MD}
  {K : MonoidalHomomorphism MB MD} {m : ∀ z, R.Mark (K.obj z)}

/-- Equivalences of marked objects are equivalences below. -/
theorem isEquivalence_hom {X Y : R.Obj} {f : X ⟶ Y} (hf : Bicategory.IsEquivalence f) :
    Bicategory.IsEquivalence (Hom.hom f) := by
  obtain ⟨g, ⟨η⟩, ⟨θ⟩⟩ := hf
  exact ⟨Hom.hom g, ⟨(homForget _ _).mapIso η⟩, ⟨(homForget _ _).mapIso θ⟩⟩

namespace MonoidalLifts

variable (hK : R.MonoidalLifts K m) {a : B} {z : R.Obj} {h : TwoHalfBraiding MD z.obj}
  (ha : R.Admits z h) {X : BraidingCells MB.toTensorAssociator a} {e : z ⟶ hK.homomorphism.obj a}
  {sq : BraidSquares K.toMonoidalHomomorphismData (Hom.hom e) X.app h.app}

/-- The squares of a half-braiding below are squares of marked objects. -/
def squares (sq : BraidSquares K.toMonoidalHomomorphismData (Hom.hom e) X.app h.app) :
    BraidSquares hK.homomorphism.toMonoidalHomomorphismData e X.app
      (Restriction.halfBraiding h ha).app :=
  fun _ _ i => Restriction.iso (sq (Hom.hom i))

theorem squaresNatural_squares (hn : SquaresNatural sq X.squares h.squares) :
    SquaresNatural (hK.squares ha sq) X.squares (Restriction.halfBraiding h ha).squares :=
  fun _ _ _ _ i i' hi _ _ n => Cell.ext
    (hn (Hom.hom i) (Hom.hom i') (isEquivalence_hom hi) ((homForget _ _).mapIso n))

theorem squaresMonoidal_squares (hm : SquaresMonoidal sq X.monoidality h.monoidality) :
    SquaresMonoidal (hK.squares ha sq) X.monoidality (Restriction.halfBraiding h ha).monoidality :=
  fun _ _ _ _ i j hi hj => Cell.ext
    (hm (Hom.hom i) (Hom.hom j) (isEquivalence_hom hi) (isEquivalence_hom hj))

end MonoidalLifts

end FurtherProofs.EmergentFermions.Restriction

end
