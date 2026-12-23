/-
Insertions in slabs of twisted spaces on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckWords
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Relabel

/-!
# Slabs with other labels

If the group acts on a twisted space through an automorphism, the slabs and the surfaces in their
slices stay.

## Main definitions

* `FurtherProofs.PropertyP.Slab.relabel`: slabs with the action through an automorphism.

## Main results

* `FurtherProofs.PropertyP.Slab.places_relabel`: the surfaces in the slices.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Slab

variable {X : TwistedSpace} {S : Slab X.toPiece} (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ))

variable (S) in
/-- The slab with the action of the group through `σ`. -/
def relabel : Slab (X.relabel σ).toPiece :=
  { S with
    smul_mem := fun g => S.smul_mem (σ g)
    time_smul := fun g => S.time_smul (σ g) }

/-- A map of the slab to the circle with the action of the group through `σ`. -/
def relabelAngle (E : S.angles) : (S.relabel σ).angles :=
  ⟨E.1, E.2.contMDiffOn, E.2.norm_eq_one, fun g => E.2.apply_smul (σ g)⟩

/-- **The surfaces in the slices** with the action of the group through `σ`. -/
theorem places_relabel (k : ℕ) (w : List S.angles) :
    (S.relabel σ).places k (w.map (relabelAngle σ)) = (S.places k w).map (Place.relabel σ) := by
  induction w generalizing k with
  | nil => rfl
  | cons E w ih => exact congrArg₂ List.cons rfl (ih _)

end FurtherProofs.PropertyP.Slab
