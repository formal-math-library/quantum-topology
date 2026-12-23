/-
The chamber of a class of forgotten planes and the kept planes touching it.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileChamber
import Canon.Lemmas.Kleinian.Gluing.Pairing.Feet

/-!
# The chamber of a class as a chamber of its own planes

Restrict a right-angled family to the planes of a class `A` of forgotten planes and the kept
planes orthogonal to them. The chamber of the restricted family over `A` is the chamber of the
class in its filled domain.

## Main results

* `Hyperbolic.RightAngledWalls.IsForgottenClass.chamberDomain_restrict`: the chamber.
-/

open Set
open Kleinian.Gluing.Pairing

noncomputable section

namespace Hyperbolic.RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι} {T A : Set ι}

/-- The caps of some planes of a subfamily. -/
theorem caps_restrict (h : A ⊆ T) : (P.restrict T).caps (Subtype.val ⁻¹' A) = P.caps A := by
  ext x
  simp only [caps, mem_iUnion₂]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, h hi⟩, hi, hx⟩⟩

/-- The corners of some planes of a subfamily. -/
theorem corners_restrict (h : A ⊆ T) :
    (P.restrict T).corners (Subtype.val ⁻¹' A) = P.corners A := by
  ext x
  exact ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, hx⟩ => ⟨a, ha, b, hb, c, hc, d, hd, hx⟩,
    fun ⟨a, ha, b, hb, c, hc, d, hd, hx⟩ =>
      ⟨⟨a, h ha⟩, ha, ⟨b, h hb⟩, hb, ⟨c, h hc⟩, hc, ⟨d, h hd⟩, hd, hx⟩⟩

namespace IsForgottenClass

variable {π πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : Set ι}
  (hA : P.IsForgottenClass π K A πA)
include hA

/-- **The chamber of a class.** In the family of the class and the kept planes touching it, the
chamber over the class is that of the class in its filled domain. -/
theorem chamberDomain_restrict :
    chamberDomain (P.restrict (A ∪ P.orthogonalPlanes K A)) (Subtype.val ⁻¹' A) =
      P.tileChamber K A := by
  rw [chamberDomain, tileChamber, caps_restrict subset_union_left,
    corners_restrict subset_union_left]
  refine congrArg ((P.caps A ∪ P.corners A) ∩ ·) (Set.ext fun x => ?_)
  exact ⟨fun h k hk => h ⟨k, Or.inr hk⟩ fun hkA => hA.notMem k hkA hk.1,
    fun h i hi => h i (i.2.resolve_left hi)⟩

end IsForgottenClass

end Hyperbolic.RightAngledWalls
