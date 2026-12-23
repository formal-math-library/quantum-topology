/-
Closed manifolds as bordisms between empty manifolds, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Published2.ClosedBordism

/-!
# Closed manifolds as bordisms

A closed oriented manifold of dimension `m + 1` is a bordism from the empty manifold to itself, in
the proofs `Canon.closedBordism` and officially `Published2.ClosedBordism.toBordism`.  Along the
bijection `Published2.Links.Bordism.officialEquiv` of the two types of bordisms, which gives the
orientation the sign `(-1) ^ m`, the two bordisms are equivalent.

## Main result

* `Published2.Links.Bordism.official_closedBordism_equiv`
-/

open BordismB.ClosedOrientedManifold (ofOther)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ}

/-- **Closed manifolds as bordisms.**  For every closed oriented manifold `X` of dimension `m + 1`,
the official bordism read off `Canon.closedBordism` is equivalent to the official bordism of `X`,
with the orientation of `X` if `m` is even and with the opposite orientation if `m` is odd. -/
theorem official_closedBordism_equiv (X : Canon.ClosedOrientedManifold (m + 1)) :
    (official (Canon.closedBordism m X)).Equiv
      (ClosedBordism.toBordism
        { ofOther X with orientation := signed m (ofOther X).orientation }) := by
  let W := Canon.closedBordism m X
  let Φ := Canon.closedBordismDiffeomorph m X
  have hΦ : (signed m (ofOther X).orientation).Preserves
      (signed m (Manifold.Orientation.ofOther W.orientation)) Φ :=
    (preserves_signed_iff m).2 ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (Canon.isOrientationPreserving_closedBordismDiffeomorph m X))
  let Ψ := Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞
  have hΨ : (signed m (ofOther X).orientation).Preserves
      (Manifold.OverHalfSpace.orientation (m + 1) (signed m (ofOther X).orientation)) Ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  refine ⟨((officialDiffeomorph W).symm.trans Φ.symm).trans Ψ, fun x => ?_,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
  obtain ⟨w, rfl⟩ := (officialPoint W).surjective x
  exact (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
    ((Φ.symm.trans Ψ).mdifferentiable (by simp) w)).2 ((hΨ _).comp (hΦ.diffeomorph_symm w)
      (Ψ.mdifferentiable (by simp) _) (Φ.symm.mdifferentiable (by simp) w))

end Published2.Links.Bordism

end
