/-
Half-braided objects that are neutral for an odd pair.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Trivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair

/-!
# Neutral objects

Let `N` be an odd pair in the centre. A half-braided object is neutral when its double
half-braidings with the unit and with the odd object of `N` are trivialised, compatibly with the
products and with the fermion. A central homomorphism is neutral when its images are, naturally and
compatibly with tensor products.

* `FurtherProofs.EmergentFermions.OddPair.Neutral`: neutral half-braided objects.
* `FurtherProofs.EmergentFermions.OddPair.Neutral.Commutes`: 1-morphisms between them.
* `FurtherProofs.EmergentFermions.OddPair.NeutralHomomorphism`: neutral central homomorphisms.
* `FurtherProofs.EmergentFermions.OddPair.NeutralHomomorphism.IsCentralizer`: the centralizer.
-/

universe w₁ w v₁ v u₁ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions.OddPair

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {L : TensorLaws C}
  (N : OddPair L)

/-- A half-braided object is **neutral** when its double half-braidings with the unit and with the
odd object are trivialised, compatibly with the products and with the fermion. -/
structure Neutral (W : HalfBraided C) where
  /-- The trivialisation at the unit. -/
  unit : W.braiding.app N.unit.obj ≫ N.unit.braiding.app W.obj ≅ 𝟙 _
  /-- The trivialisation at the odd object. -/
  odd : W.braiding.app N.odd.obj ≫ N.odd.braiding.app W.obj ≅ 𝟙 _
  central_unit : IsCentralTrivialisation unit
  central_odd : IsCentralTrivialisation odd
  act : Multiply (TwoHalfBraiding.Hom.cell N.act W.obj) unit odd odd
  mul : Multiply (TwoHalfBraiding.Hom.cell N.mul W.obj) odd odd unit
  loop : SquareComm (squareAfter W N.loop) (idNat _) odd.hom odd.hom

variable {N}

/-- A 1-morphism of the centre **commutes** with the trivialisations of two neutral objects. -/
def Neutral.Commutes {W W' : HalfBraided C} (t : N.Neutral W) (t' : N.Neutral W') (f : W ⟶ W') :
    Prop :=
  SquareComm (doubleSquare f N.unit) (idNat _) t.unit.hom t'.unit.hom ∧
    SquareComm (doubleSquare f N.odd) (idNat _) t.odd.hom t'.odd.hom

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

variable (N) in
/-- A central homomorphism is **neutral** when its double half-braidings with the unit and with the
odd object are trivialised, compatibly with the products and with the fermion. -/
structure NeutralHomomorphism (K : CentralHomomorphism Br C) where
  /-- The trivialisations at the unit. -/
  unit : Trivialisation K N.unit
  /-- The trivialisations at the odd object. -/
  odd : Trivialisation K N.odd
  act (b : Z) : Multiply (X := (toHalfBraided K).obj b) (TwoHalfBraiding.Hom.cell N.act (K.obj b))
    (unit.iso b) (odd.iso b) (odd.iso b)
  mul (b : Z) : Multiply (X := (toHalfBraided K).obj b) (TwoHalfBraiding.Hom.cell N.mul (K.obj b))
    (odd.iso b) (odd.iso b) (unit.iso b)
  loop (b : Z) : SquareComm (squareAfter ((toHalfBraided K).obj b) N.loop) (idNat _)
    (odd.iso b).hom (odd.iso b).hom

/-- The images of a neutral central homomorphism are neutral. -/
def NeutralHomomorphism.neutral {K : CentralHomomorphism Br C} (t : N.NeutralHomomorphism K)
    (b : Z) : N.Neutral ((toHalfBraided K).obj b) where
  unit := t.unit.iso b
  odd := t.odd.iso b
  central_unit := t.unit.central b
  central_odd := t.odd.central b
  act := t.act b
  mul := t.mul b
  loop := t.loop b

/-- A neutral central homomorphism exhibits the **centralizer** of the odd pair: every neutral
object is equivalent to an image, every 1-morphism between images that commutes with the
trivialisations is isomorphic to an image, and the 2-morphisms are those of the centre. -/
structure NeutralHomomorphism.IsCentralizer {K : CentralHomomorphism Br C}
    (t : N.NeutralHomomorphism K) : Prop where
  exists_equivalence {W : HalfBraided C} (t' : N.Neutral W) :
    ∃ (b : Z) (g : (toHalfBraided K).obj b ⟶ W), Bicategory.IsEquivalence g ∧
      (t.neutral b).Commutes t' g
  exists_iso {b b' : Z} (g : (toHalfBraided K).obj b ⟶ (toHalfBraided K).obj b') :
    (t.neutral b).Commutes (t.neutral b') g → ∃ f : b ⟶ b', Nonempty ((toHalfBraided K).map f ≅ g)
  bijective_map₂ {b b' : Z} (f f' : b ⟶ b') :
    Function.Bijective ((toHalfBraided K).map₂ : (f ⟶ f') → _)

end FurtherProofs.EmergentFermions.OddPair
