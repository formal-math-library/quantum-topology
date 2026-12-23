/-
Collapsing the open collar of a manifold, in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.OpenCollar
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover

/-!
# Collapsing an open collar

A topological manifold `M` with boundary is homotopy equivalent to `M` with an open collar. The
proofs attach the collar `∂M × [0, ∞)`, the library attaches `∂M × [0, 1)`. Under the homeomorphism
of the two spaces, which is the identity on `M`, the two homotopy equivalences are equal: both
collapse the collar, and their inverses include `M`.

## Main statements

* `Published2.Links.OpenCollar.homotopyEquiv_eq`.
-/

noncomputable section

namespace Published2.Links.OpenCollar

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The homotopy equivalence of the proofs between a topological manifold with an open collar and
the manifold is the official one, after the homeomorphism of the two manifolds with a collar. -/
theorem homotopyEquiv_eq (h : TopManifold.IsTopologicalManifold n M) :
    Canon.OpenCollarExtension.homotopyEquiv n M =
      (homeomorph h).toHomotopyEquiv.trans (Published2.OpenCollar.homotopyEquiv n M) := by
  refine ContinuousMap.HomotopyEquiv.ext rfl (ContinuousMap.ext fun x => ?_)
  exact ((homeomorph h).symm_apply_eq.2 (Subtype.ext (homeomorph_incl h x).symm)).symm

end Published2.Links.OpenCollar
