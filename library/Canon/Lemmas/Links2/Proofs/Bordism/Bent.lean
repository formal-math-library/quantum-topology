/-
Bent cylinders and opposite orientations, in the proofs and officially.
-/
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Links2.Proofs.Bordism.Bend
import Canon.Lemmas.Links2.Proofs.Bordism.Ends
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.BentCylinder

/-!
# Bent cylinders and fillings with the opposite orientation

The cylinder over a closed oriented manifold with both ends outgoing, and an oriented manifold with
boundary with the opposite orientation, are the same in the proofs and officially, in every
dimension.

## Main results

* `Published2.Links.Bordism.official_flip`: a filling with the opposite orientation.
* `Published2.Links.Bordism.official_bentCylinder_equiv`: the bent cylinder.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

open BordismB.ClosedOrientedManifold (ofOther)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- **Fillings with the opposite orientation.**  Reversing the orientation of a bordism of the
proofs from the empty manifold to `Y` is the official reversal. -/
theorem official_flip (W : Canon.Bordism (Canon.ClosedOrientedManifold.empty m) Y) :
    official W.flip = Published2.Bordism.oppositeFilling (official W) := by
  refine bordismB_ext rfl HEq.rfl HEq.rfl (heq_of_eq ?_) HEq.rfl HEq.rfl
  have h : signed m (Manifold.Orientation.ofOther (-W.orientation)) =
      -signed m (Manifold.Orientation.ofOther W.orientation) := by
    rw [Manifold.Orientation.ofOther_neg, signed_neg]
  exact (congrArg (Manifold.ModelChange.orientation _ _) h).trans
    (Manifold.ModelChange.orientation_neg _ _ _)

/-- **The bent cylinder.**  The cylinder of the proofs over `X`, with both ends outgoing, is
equivalent to the official one with the two parts of its boundary exchanged. -/
theorem official_bentCylinder_equiv (X : Canon.ClosedOrientedManifold m) :
    (official (Canon.Bordism.bentCylinder X)).Equiv
      ((Published2.Bordism.bentCylinder (ofOther X)).relabelOut (bendComm X X)
        (preserves_bendComm X X)) := by
  rw [Canon.Bordism.bentCylinder, official_bend]
  refine BordismB.Equiv.relabelOut ?_ _ _
  obtain ⟨ψ, hψ, ⟨ε, hε, h⟩, ε', hε', h'⟩ := official_cylinder_equiv
    (Diffeomorph.refl (𝓡 m) X.carrier ∞) (Canon.isOrientationPreserving_id X.orientation)
  refine ⟨ψ, hψ, ⟨1, one_pos, fun p => isEmptyElim p.2⟩, min ε ε', lt_min hε hε', ?_⟩
  rintro ⟨t, x | x⟩ hp
  · exact h' (t, x) (hp.trans_le (min_le_right _ _))
  · exact h (t, x) (hp.trans_le (min_le_left _ _))

end Published2.Links.Bordism

end
