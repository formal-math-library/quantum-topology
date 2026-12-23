/-
Bent bordisms: those of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Sum
import Canon.Other.Proofs.Lemmas.Manifold.BentBordism
import Canon.Published2.Bordism.Bent

/-!
# Bent bordisms

A bordism from `X` to `Y` is read as a bordism from the empty manifold in the proofs,
`Canon.Bordism.bend`, and officially, `Published2.Bordism.bend`. The two agree in every dimension:
the proofs put `X` reversed before `Y`, the official bordism puts it after `Y`.

## Main results

* `Published2.Links.Bordism.official_bend`: the bijection of the bordisms of the proofs with the
  official ones carries the one bent bordism to the other, up to the order of the two parts.
-/

open scoped Manifold ContDiff Topology
open Set Function
open BordismB.ClosedOrientedManifold (ofOther sumComm preserves_sumComm toOther_sum_orientation)

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- The exchange of the two parts, from the official disjoint union of `Y` and `X` reversed to the
disjoint union of `X` reversed and `Y` of the proofs. -/
def bendComm (X Y : Canon.ClosedOrientedManifold m) :
    ((ofOther Y).sum (ofOther X).reverse).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
      (ofOther (X.reverse.disjointUnion Y)).carrier :=
  sumComm (ofOther Y) (ofOther X).reverse

/-- The exchange of the two parts preserves the orientations. -/
theorem preserves_bendComm (X Y : Canon.ClosedOrientedManifold m) :
    ((ofOther Y).sum (ofOther X).reverse).orientation.Preserves
      (ofOther (X.reverse.disjointUnion Y)).orientation (bendComm X Y) := by
  have h : (ofOther (X.reverse.disjointUnion Y)).orientation =
      (ofOther X.reverse).orientation.sum (ofOther Y).orientation :=
    Manifold.Orientation.otherEquiv.injective
      (toOther_sum_orientation (ofOther X.reverse) (ofOther Y)).symm
  have h' : (ofOther X.reverse).orientation = (ofOther X).reverse.orientation :=
    Manifold.Orientation.ofOther_neg _
  rw [h, h']
  exact preserves_sumComm (ofOther Y) (ofOther X).reverse

/-- **Bent bordisms.**  The bent bordism of the proofs is officially the official bent bordism, with
the two parts of its boundary exchanged. -/
theorem official_bend (W : Canon.Bordism X Y) :
    official W.bend = (Published2.Bordism.bend (official W)).relabelOut (bendComm X Y)
      (preserves_bendComm X Y) := by
  refine bordismB_ext rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext p
    exact isEmptyElim p.2
  · funext ⟨t, x⟩
    rcases x with x | x <;> rfl

end Published2.Links.Bordism

end
