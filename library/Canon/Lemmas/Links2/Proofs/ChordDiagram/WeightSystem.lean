import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.ChordDiagram.WeightFunctional
import Canon.Other.Proofs.FiniteType.WeightSystem

/-!
# Framed weight systems on a circle

The proofs on finite type invariants use framed weight systems on any skeleton of circles and
intervals. On one circle they are the official weight systems: a function on the chord diagrams
with `n` chords satisfies the four-term relations of the proofs exactly when it satisfies the
official ones. The linear functional of a weight system, on the space of framed chord diagrams, is
the official one as well.

## Main definitions and results

* `Published2.Links.ChordDiagram.framedSpaceEquiv`: the framed chord diagrams on a circle.
* `Published2.Links.ChordDiagram.mem_framedWeightSystems_iff`: the weight systems.
* `Published2.Links.ChordDiagram.framedWeightSystemEquiv_apply_apply`: their functionals.
-/

noncomputable section

namespace Published2.Links.ChordDiagram

open Canon.FiniteType (Skeleton FramedChordSpace framedWeightSystems framedWeightSystemEquiv)
open _root_.ChordDiagram

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The space of framed chord diagrams with `n` chords on one circle of the proofs is the official
one. -/
def framedSpaceEquiv : FramedChordSpace R (Skeleton.circles 1) n ≃ₗ[R] FramedSpace R n :=
  (Space.degreeEquiv 1 n R).symm.trans (FramedSpace.equivDegree R n).symm

/-- The class of a diagram goes to the official class of that diagram. -/
theorem framedSpaceEquiv_ofDiagram
    (D : Canon.FiniteType.ChordDiagram (Skeleton.circles 1) n) :
    framedSpaceEquiv R n (FramedChordSpace.ofDiagram R D) =
      FramedSpace.of R n (otherEquiv 1 n D) := by
  refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
  rw [FramedSpace.coe_equivDegree_of, coe_otherEquiv, ← Space.ofFramed_ofDiagram]
  rfl

variable {R n}

/-- The official linear functional of a weight system takes its values at the classes of the
diagrams. -/
theorem framedWeightFunctional_of (w : weightSystem R n) (D : {D : OnCircles 1 // D.order = n}) :
    framedWeightFunctional R n w (FramedSpace.of R n D) = w.1 D :=
  FramedSpace.lift_of R n w.1 (weightSystem_fourTerm R n w.2) D

/-- **On one circle the framed weight systems of the proofs are the official weight systems**: the
same functions on the chord diagrams with `n` chords. -/
theorem mem_framedWeightSystems_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    (fun D => f (otherEquiv 1 n D)) ∈ framedWeightSystems R (Skeleton.circles 1) n ↔
      f ∈ weightSystem R n := by
  constructor
  · intro h
    convert FramedSpace.apply_of_mem_weightSystem R n
      (framedWeightSystemEquiv ⟨_, h⟩ ∘ₗ (framedSpaceEquiv R n).symm.toLinearMap) using 1
    funext D
    obtain ⟨D, rfl⟩ := (otherEquiv 1 n).surjective D
    rw [← framedSpaceEquiv_ofDiagram]
    simp [framedWeightSystemEquiv]
  · intro h
    convert (framedWeightSystemEquiv.symm
      (framedWeightFunctional R n ⟨f, h⟩ ∘ₗ (framedSpaceEquiv R n).toLinearMap)).2 using 1
    funext D
    simp [framedWeightSystemEquiv, framedSpaceEquiv_ofDiagram, framedWeightFunctional_of]

/-- The linear functional of a framed weight system on one circle is the official one. -/
theorem framedWeightSystemEquiv_apply_apply (w : weightSystem R n)
    (x : FramedChordSpace R (Skeleton.circles 1) n) :
    framedWeightSystemEquiv ⟨_, mem_framedWeightSystems_iff.2 w.2⟩ x =
      framedWeightFunctional R n w (framedSpaceEquiv R n x) := by
  refine LinearMap.congr_fun
    (g := framedWeightFunctional R n w ∘ₗ (framedSpaceEquiv R n).toLinearMap)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  simp [framedWeightSystemEquiv, framedSpaceEquiv_ofDiagram, framedWeightFunctional_of]

end Published2.Links.ChordDiagram

end
