/-
Central homomorphisms to the marked objects of a restriction.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Homomorphism

/-!
# Central homomorphisms to marked objects

A half-braiding of an object of a monoidal bicategory `C`, restricted to the marked objects of a
restriction of `C`, is a half-braiding there when its components belong to the class. A central
homomorphism to `C` whose values carry marks restricts to one to the marked objects. All cells
and all laws are those of `C`.

* `FurtherProofs.EmergentFermions.Restriction.halfBraiding`: restricted half-braidings.
* `FurtherProofs.EmergentFermions.Restriction.Lifts.central`: restricted central homomorphisms.
-/

universe x w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- A half-braiding of a marked object passes marked objects by 1-morphisms of the class. -/
structure Admits (a : R.Obj) (h : TwoHalfBraiding MC a.obj) : Prop where
  mem (x : R.Obj) : R.Mem (R.tensorMark a.mark x.mark) (R.tensorMark x.mark a.mark) (h.app x.obj)
  inv_mem (x : R.Obj) (e : Bicategory.Equivalence (MC.tensorObj a.obj x.obj)
    (MC.tensorObj x.obj a.obj)) : e.hom = h.app x.obj →
      R.Mem (R.tensorMark x.mark a.mark) (R.tensorMark a.mark x.mark) e.inv

/-- The half-braiding among marked objects. -/
def halfBraiding {a : R.Obj} (h : TwoHalfBraiding MC a.obj) (ha : R.Admits a h) :
    TwoHalfBraiding R.monoidal a where
  braid :=
    { app := fun x => ⟨h.app x.obj, ha.mem x⟩
      naturality := fun f => iso (h.braid.naturality (Hom.hom f))
      naturality_naturality := fun η => Cell.ext (h.braid.naturality_naturality (Cell.val η))
      naturality_id := fun x => Cell.ext (h.braid.naturality_id x.obj)
      naturality_comp := fun f g => Cell.ext (h.braid.naturality_comp (Hom.hom f) (Hom.hom g)) }
  isEquivalence x := by
    obtain ⟨e, he⟩ := h.isEquivalence x.obj
    exact ⟨R.equivalence (X := R.tensor.obj (a, x)) (Y := R.tensor.obj (x, a)) e
      (he ▸ ha.mem x) (ha.inv_mem x e he), Hom.ext he⟩
  monoidality x y := iso (h.monoidality x.obj y.obj)
  monoidality_naturality g g' :=
    Cell.ext (h.monoidality_naturality (Hom.hom g) (Hom.hom g'))
  cocycle x y z := Cell.ext (h.cocycle x.obj y.obj z.obj)

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- Marks on the values of a central homomorphism for which its structure 1-morphisms belong to the
class. -/
structure Lifts (K : CentralHomomorphism Br MC) (m : ∀ z, R.Mark (K.obj z)) : Prop extends
    MonoidalLifts K.toMonoidalHomomorphism m where
  admits (z : Z) : R.Admits ⟨K.obj z, m z⟩ (K.halfBraiding z)

variable {K : CentralHomomorphism Br MC} {m : ∀ z, R.Mark (K.obj z)} (hK : R.Lifts K m)

/-- The cells of a central homomorphism lift it among marked objects. -/
theorem Lifts.liftLaws : LiftLaws hK.homomorphism.toMonoidalHomomorphismData
    (fun z => halfBraiding (a := hK.pseudofunctor.obj z) (K.halfBraiding z) (hK.admits z))
    (fun f x => iso (K.cell f x.obj)) (fun b b' x => iso (K.tensorLift b b' x.obj)) where
  cell_natural f _ _ g := Cell.ext (K.cell_natural f (Hom.hom g))
  cell_monoidal f x y := Cell.ext (K.cell_monoidal f x.obj y.obj)
  cell_map₂ η x := Cell.ext (K.cell_map₂ η x.obj)
  cell_id b x := Cell.ext (K.cell_id b x.obj)
  cell_comp f g x := Cell.ext (K.cell_comp f g x.obj)
  tensorLift_natural b b' _ _ g := Cell.ext (K.tensorLift_natural b b' (Hom.hom g))
  tensorLift_monoidal b b' x y := Cell.ext (K.tensorLift_monoidal b b' x.obj y.obj)
  tensorLift_square f g x := Cell.ext (K.tensorLift_square f g x.obj)
  tensorLift_assoc a b d x := Cell.ext (K.tensorLift_assoc a b d x.obj)

/-- **The central homomorphism to marked objects.** -/
def Lifts.central : CentralHomomorphism Br R.monoidal where
  toMonoidalHomomorphism := hK.homomorphism
  halfBraiding z := halfBraiding (a := hK.pseudofunctor.obj z) (K.halfBraiding z) (hK.admits z)
  cell f x := iso (K.cell f x.obj)
  tensorLift b b' x := iso (K.tensorLift b b' x.obj)
  __ := hK.liftLaws
  liftsUnit := hK.liftLaws.liftsUnit
  u b b' := iso (K.u b b')
  u_naturality f g := Cell.ext (K.u_naturality f g)
  u_comm b b' x := Cell.ext (K.u_comm b b' x.obj)
  hexagon₁ X Y W := Cell.ext (K.hexagon₁ X Y W)
  hexagon₂ X Y W := Cell.ext (K.hexagon₂ X Y W)

end FurtherProofs.EmergentFermions.Restriction
end
