import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact

/-!
# Compactly generated infinity-categories and unit objects

A compactly generated infinity-category is presentable and its compact generators detect
invertible edges; unit objects of a symmetric monoidal infinity-category are dualisable and
being compact does not depend on the choice of one.

## Main results

* `InfinityCat.IsCompactlyGenerated.isPresentable`
* `InfinityCat.IsCompactlyGenerated.exists_detectsInvertible`
* `InfinityCat.Operators.isDualisable_of_isUnitObject`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace InfinityCat

variable {K : SSet.{u + 1}}

/-- A compactly generated infinity-category is presentable. -/
theorem IsCompactlyGenerated.isPresentable [Quasicategory K] (hK : IsCompactlyGenerated.{u} K) :
    IsPresentable.{u} K := by
  obtain ⟨-, hc, hl, S, hS, hcpt, hgen⟩ := hK
  exact ⟨hc, hl, ℵ₀, S, Cardinal.isRegular_aleph0, hS, hcpt, hgen⟩

/-- The small set of compact generators of a compactly generated infinity-category detects
invertible edges. -/
theorem IsCompactlyGenerated.exists_detectsInvertible [Quasicategory K]
    (hK : IsCompactlyGenerated.{u} K) :
    ∃ S : Set (K _⦋0⦌), Small.{u} S ∧ (∀ s ∈ S, SSet.IsCardinalCompact.{u} ℵ₀ s) ∧
      DetectsInvertible S := by
  obtain ⟨-, -, -, S, hS, hcpt, hgen⟩ := hK
  refine ⟨S, hS, hcpt, DetectsInvertible.of_generates fun x => ?_⟩
  obtain ⟨J, -, p, c, -, hp, hc, hx⟩ := hgen x
  refine ⟨J, coconeCylinder c, hx ▸ isColimitCocone_of_sset hc, fun j => ?_⟩
  rw [ι₀_coconeCylinder]
  exact hp j

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- Unit objects are dualisable. -/
theorem isDualisable_of_isUnitObject {z : (underlying C.proj : SSet.{u + 1}) _⦋0⦌}
    (hz : C.IsUnitObject z) : IsDualisable C.proj z := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit hz
  exact isDualisable_iff_exactPairing.2
    ⟨𝟙_ _, ⟨@exactPairingCongrLeft _ _ _ _ _ _ exactPairingUnit i⟩⟩

/-- Being compact does not depend on the choice of a unit object. -/
theorem isCardinalCompact_of_isUnitObject_of_isUnitObject
    [Quasicategory (underlying C.proj : SSet.{u + 1})]
    {z z' : (underlying C.proj : SSet.{u + 1}) _⦋0⦌}
    (hz : C.IsUnitObject z) (hz' : C.IsUnitObject z')
    (hc : SSet.IsCardinalCompact.{u} ℵ₀ z) : SSet.IsCardinalCompact.{u} ℵ₀ z' := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit hz
  obtain ⟨i'⟩ := nonempty_objColour_iso_unit hz'
  let e := (underlyingToColours C).preimageIso (X := Truncated.HomotopyCategory.mk z')
    (Y := Truncated.HomotopyCategory.mk z) (i' ≪≫ i.symm)
  exact isCardinalCompact_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ hc

end Operators

end InfinityCat
