/-
The Drinfeld centre is the braided monoidal bicategory of half-braided objects.
-/
import Canon.Lemmas.Supplements.FreeLinear.Laws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Unique

/-!
# Drinfeld centres and half-braided objects

The half-braided objects of a monoidal bicategory `C` form a braided monoidal bicategory `Z(C)`: a
tensor product carries the composite half-braiding, the unit the one made of the unitors, and the
braiding of `X` with `Y` is the half-braiding of `X` at `Y`.

## Main results

* `Supplements.exists_centralHomomorphism_iff`: central homomorphisms to `C` are braided monoidal
  homomorphisms to `Z(C)`.
* `Supplements.exists_isDrinfeldCentre_iff`: the Drinfeld centres of `C` are the braided monoidal
  bicategories that are braided equivalent to `Z(C)`.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open FurtherNotions.UnitUnique (isEquivalence_lApp isEquivalence_rApp)

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M] (C : MonoidalBicategory M)
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors)

/-- The unit of the centre is equivalent to the unit object with the half-braiding made of the
unitors. -/
theorem exists_isEquivalence_unitObj : ∃ p : (centreLaws C).unitObj ⟶
    (⟨C.tensorUnit.unit, (unitLaws C).halfBraiding⟩ : HalfBraided C),
      Bicategory.IsEquivalence p := by
  let L := centreLaws C
  let I : HalfBraided C := ⟨C.tensorUnit.unit, (unitLaws C).halfBraiding⟩
  let r : L.tensor.obj (L.unitObj, I) ⟶ L.unitObj :=
    ⟨C.tensorUnit.rApp C.tensorUnit.unit, rightUnitorCell C L.unitObj.braiding.app,
      rightUnitorCell_cellNatural C L.unitObj.braiding.squares,
      (unitLaws C).right L.unitObj.braiding⟩
  obtain ⟨s, hs, -, -⟩ :=
    (isEquivalence_of_below r (isEquivalence_rApp C.tensorUnit _)).exists_inverse
  exact ⟨s ≫ L.tensorUnit.lApp I, hs.comp (isEquivalence_lApp L.tensorUnit I)⟩

variable {C Br} in
/-- The lift of a central homomorphism takes the unit to an object equivalent to the unit of the
centre. -/
theorem nonempty_equivalence_unitObj (K : CentralHomomorphism Br C) :
    Nonempty (Bicategory.Equivalence (centreLaws C).unitObj
      ((toHalfBraided K).obj MZ.tensorUnit.unit)) := by
  obtain ⟨t, ht, ht', -⟩ := K.liftsUnit
  obtain ⟨p, hp⟩ := exists_isEquivalence_unitObj C
  let i : (⟨C.tensorUnit.unit, (unitLaws C).halfBraiding⟩ : HalfBraided C) ⟶
    (toHalfBraided K).obj MZ.tensorUnit.unit := ⟨K.ι.hom, t, ht, ht'⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ :=
    hp.comp (isEquivalence_of_below i ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩)
  exact ⟨.mkOfAdjointifyCounit η ε⟩

/-- **Central homomorphisms are braided monoidal homomorphisms to the half-braided objects**: a
pseudofunctor from `Z` to the half-braided objects of `C` comes from a central homomorphism exactly
when it comes from a braided monoidal homomorphism. -/
theorem exists_centralHomomorphism_iff (F : Z ⥤ᵖ HalfBraided C) :
    (∃ K : CentralHomomorphism Br C, toHalfBraided K = F) ↔
      ∃ G : BraidedMonoidalHomomorphism Br (centreLaws C).braided, G.toPseudofunctor = F := by
  refine ⟨fun ⟨K, hK⟩ => ?_, fun ⟨G, hG⟩ => ⟨(centreLaws C).centralOf G, ?_⟩⟩
  · obtain ⟨e⟩ := nonempty_equivalence_unitObj K
    exact ⟨(centreLaws C).lift K e, hK⟩
  · rw [← hG]
    rfl

/-- **The Drinfeld centre is the braided monoidal bicategory of half-braided objects**: a braided
monoidal bicategory is a Drinfeld centre of `C` exactly when a braided monoidal homomorphism from it
to the half-braided objects of `C` is an equivalence of bicategories. -/
theorem exists_isDrinfeldCentre_iff : (∃ K : CentralHomomorphism Br C, K.IsDrinfeldCentre) ↔
    ∃ G : BraidedMonoidalHomomorphism Br (centreLaws C).braided,
      G.toMonoidalHomomorphism.toPseudofunctor.IsEquivalence := by
  refine ⟨fun ⟨K, hK⟩ => ?_, fun ⟨G, hG⟩ => ?_⟩
  · obtain ⟨e⟩ := nonempty_equivalence_unitObj K
    exact ⟨(centreLaws C).lift K e, Pseudofunctor.IsBiequivalence.isEquivalence
      (F := ((centreLaws C).lift K e).toPseudofunctor) (isBiequivalence_toHalfBraided hK)⟩
  obtain ⟨ho, hm⟩ := Pseudofunctor.IsEquivalence.isBiequivalence hG
  refine ⟨(centreLaws C).centralOf G, fun a h => ?_, fun b b' => hm b b'⟩
  obtain ⟨b, ⟨e⟩⟩ := ho ⟨a, h⟩
  exact ⟨b, e.hom, equivalenceVal e, rfl⟩

end Supplements
