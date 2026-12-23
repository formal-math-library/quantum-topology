/-
The linking matrix modulo two of a framed link of space.
-/
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LinkingParity
import Canon.Published2.LinkingMatrixMod

/-!
# The linking matrix modulo two of a framed link of space

The proofs about Kirby moves use the linking matrix modulo two of a framed link of `ℝ³`, and whether
it has a kernel.  Both are the official ones, with `d = 2`, of the link in the 3-sphere with its
framing numbers.

## Main results

* `Published2.Links.Kirby.linkingParity_eq`
* `Published2.Links.Kirby.hasOddKernel_iff`
-/

open scoped Manifold

namespace Published2.Links.Kirby

/-- The linking numbers and framing numbers modulo two of a framed link of space are the entries of
the official linking matrix modulo two of its link in the 3-sphere. -/
theorem linkingParity_eq (L : Canon.SpatialFramedLink) (i k : Fin L.numComponents) :
    L.linkingParity i k = LinkingMatrixMod.linkingMatrix 2
      (Knot.Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere L.framingNumber i k :=
  congrArg (Int.cast : ℤ → ZMod 2)
    (congrFun₂ (Knot.Link.linkingMatrix_toSphere_ofPeriodOne L (Equiv.refl _)) i k).symm

/-- The linking matrix modulo two of a framed link of space is singular exactly when the official
kernel is not zero. -/
theorem hasOddKernel_iff (L : Canon.SpatialFramedLink) :
    L.HasOddKernel ↔ LinkingMatrixMod.kernel 2
      (Knot.Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere L.framingNumber ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine exists_congr fun x => ?_
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  rw [LinkingMatrixMod.kernel, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [linkingParity_eq]
  rfl

end Published2.Links.Kirby
