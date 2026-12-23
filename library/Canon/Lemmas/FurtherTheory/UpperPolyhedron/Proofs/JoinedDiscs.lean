/-
When strips on the same upper faces are joined, the white bigons of the prime decomposition join
the ideal vertices of every product disc.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.UpperFaces

/-!
# Ideal vertices joined by white bigons

Let `σ` be the face walk of a code cut into prime pieces.  The upper faces of the cut system are
the cycles of `σ * upperPartner`, and each lies on one upper face of the code.  A bigon of every
full compression is a cycle of length two of `σ`.  So if strips on the same upper faces of the code
are joined through such bigons, ideal vertices at which the same two upper faces meet are joined
through white bigons of the cut system.

## Main results

* `FurtherTheory.eqvGen_of_hasJoinedStrips`
-/

noncomputable section

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram
open SkeinStructure.Guts SkeinStructure.Guts.StateMap

namespace FurtherTheory

variable {D : Canon.UnorientedDiagram} {σ : Perm (Slot D)}

/-- A step of the cut face walk leads to the upper face of a step of the first one. -/
theorem upperFace_primeWalk (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (hσ : IsPrimed (faceWalk D) σ (across D) (lo D)) (x : Slot D) :
    upperFace D (σ x) = upperFace D (faceWalk D x) := by
  have h : node D (σ x) = node D (faceWalk D x) := by
    refine ((isUpperNodes hD hA).node_eq_iff _ _).2 ⟨?_, hσ.lo_next x⟩
    have h₁ : (faceWalk D).SameCycle x (σ x) := (hσ.faces.le (sameCycle_apply_right.2 .rfl)).1
    exact h₁.symm.trans (sameCycle_apply_right.2 .rfl)
  rw [upperFace, h, upperFace]

/-- The upper faces of the cut system lie on those of the code. -/
theorem upperFace_eq_of_sameCycle (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (hσ : IsPrimed (faceWalk D) σ (across D) (lo D)) {x y : Slot D}
    (h : (σ * upperPartner D).SameCycle x y) : upperFace D x = upperFace D y := by
  refine sameCycle_setoid_le_of_step (σ * upperPartner D) (Setoid.ker (upperFace D))
    (fun z => ?_) h
  show upperFace D z = upperFace D (σ (upperPartner D z))
  rw [upperFace_primeWalk hD hA hσ, (upperFace_upperPartner z).2]

/-- A bigon of every full compression is a white face with two edges. -/
theorem apply_eq_of_bigonPartner (hσ : IsPrimed (faceWalk D) σ (across D) (lo D))
    (hinj : ∀ a b, σ.SameCycle a b → lo D a = lo D b → a = b) {g h : Slot D}
    (hb : BigonPartner D g h) : σ g = h ∧ σ h = g := by
  have h₁ : σ g = h := hb.unique _ (hσ.faces.le (sameCycle_apply_right.2 .rfl)).1
    ((hσ.lo_next g).trans hb.lo_eq.symm)
  refine ⟨h₁, hinj _ _ ?_ ((hσ.lo_next h).trans hb.lo_next_eq)⟩
  rw [← h₁]
  exact sameCycle_apply_left.2 (sameCycle_apply_left.2 .rfl)

/-- **Ideal vertices on the same two upper faces are joined by white bigons**, if the strips of
the code are joined. -/
theorem eqvGen_of_hasJoinedStrips (hD : D.IsPlanar) (hA : D.IsAAdequate) (hJ : HasJoinedStrips D)
    (hσ : IsPrimed (faceWalk D) σ (across D) (lo D))
    (hinj : ∀ a b, σ.SameCycle a b → lo D a = lo D b → a = b) {g h : Slot D}
    (hgh : ((σ * upperPartner D).SameCycle g h ∧ (σ * upperPartner D).SameCycle (σ g) (σ h)) ∨
      ((σ * upperPartner D).SameCycle g (σ h) ∧ (σ * upperPartner D).SameCycle (σ g) h)) :
    Relation.EqvGen (fun x y => y = upperPartner D x ∨ (σ x = y ∧ σ y = x)) g h := by
  have hup : ∀ {x y}, (σ * upperPartner D).SameCycle x y → upperFace D x = upperFace D y :=
    upperFace_eq_of_sameCycle hD hA hσ
  have hpair : facePair D g = facePair D h := by
    rw [facePair, facePair, ← upperFace_primeWalk hD hA hσ, ← upperFace_primeWalk hD hA hσ]
    rcases hgh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hup h₁, hup h₂]
    · rw [hup h₁, hup h₂, Sym2.eq_swap]
  exact (hJ g h hpair).mono fun x y hxy => hxy.imp id (apply_eq_of_bigonPartner hσ hinj)

end FurtherTheory

end
