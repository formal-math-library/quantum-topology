/-
The left-invariant orientations of a Lie group in the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Published2.LieGroup.LeftInvariantOrientation

/-!
# Left-invariant orientations of a Lie group: the two versions agree

The official `Published2.LieGroup.leftInvariantOrientation` and the
`Canon.leftInvariantOrientation` of the proofs both carry an orientation of the tangent space at the
identity to the tangent space at every element by the differential of the left translation.  For
every smooth Lie group and every orientation at the identity they are the same orientation of the
group.

## Main results

* `Published2.Links.LieGroup.leftInvariantOrientation_eq`
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [LieGroup I 1 G]

/-- **The left-invariant orientations agree**: the official one, read as an orientation of the
proofs, is the one of the proofs with the same value at the identity. -/
theorem leftInvariantOrientation_eq (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Published2.LieGroup.leftInvariantOrientation (I := I) (G := G) o).toOther =
      Canon.leftInvariantOrientation o := by
  refine Canon.ManifoldOrientation.ext (funext fun g => ?_)
  let e : E ≃ₗ[ℝ] E := Published2.LieGroup.translationEquiv (I := I) g
  have he : LinearEquiv.ofBijective (Canon.differential I I (g * ·) 1).toLinearMap
      (Canon.bijective_differential_mulLeft g 1) = e := LinearEquiv.ext fun _ => rfl
  have h : Canon.pushOrientation e o = _root_.Orientation.map _ e o := by
    simp only [Canon.pushOrientation, finCongr_refl, _root_.Orientation.reindex_refl,
      Equiv.refl_apply]
  exact h.symm.trans (congrArg (fun e => Canon.pushOrientation e o) he.symm)

end Published2.Links.LieGroup

end
