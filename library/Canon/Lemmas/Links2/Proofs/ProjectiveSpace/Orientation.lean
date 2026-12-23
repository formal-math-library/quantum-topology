/-
Projective 3-space with its orientation: the space used in the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.ProjectiveSpaceThree
import Canon.Published2.ProjectiveSpace.Orientation

/-!
# Projective 3-space

In the proofs projective 3-space is the quotient of the 3-sphere by the antipodal map,
`Canon.ProjectiveSpaceThree.Space`, with the orientation `Canon.ProjectiveSpaceThree.orientation`
that comes from the sphere.  Officially it is the space `FinRealProjectiveSpace 3` of the lines of
four-dimensional space, with the orientation `Published2.ProjectiveSpace.orientation`.  The two are
diffeomorphic, by the map that sends the class of a point of the sphere to the line through it, and
this diffeomorphism preserves the orientations.

## Main definitions and results

* `Published2.Links.ProjectiveSpace.spaceDiffeomorph`: the diffeomorphism.
* `Published2.Links.ProjectiveSpace.preserves_spaceDiffeomorph`: it preserves the orientations.
-/

open Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ProjectiveSpace

/-- The line through a point of the 3-sphere, as a function of the class of the point up to sign. -/
private def toLine : Canon.ProjectiveSpaceThree.Space → FinRealProjectiveSpace 3 :=
  Quotient.lift (FinRealProjectiveSpace.proj 3) fun _ _ h =>
    FinRealProjectiveSpace.proj_eq_proj_iff.2
      (Canon.ProjectiveSpaceThree.proj_eq_iff.1 (Quotient.sound h))

private theorem bijective_toLine : Bijective toLine := by
  refine ⟨fun x y h => ?_, fun p => ?_⟩
  · obtain ⟨u, rfl⟩ := Canon.ProjectiveSpaceThree.surjective_proj x
    obtain ⟨v, rfl⟩ := Canon.ProjectiveSpaceThree.surjective_proj y
    exact Canon.ProjectiveSpaceThree.proj_eq_iff.2 (FinRealProjectiveSpace.proj_eq_proj_iff.1 h)
  · obtain ⟨u, rfl⟩ := FinRealProjectiveSpace.surjective_proj 3 p
    exact ⟨Canon.ProjectiveSpaceThree.proj u, rfl⟩

private theorem isLocalDiffeomorph_toLine : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toLine := fun x => by
  obtain ⟨u, rfl⟩ := Canon.ProjectiveSpaceThree.surjective_proj x
  exact (Canon.ProjectiveSpaceThree.isLocalDiffeomorph_proj.of_le (by simp) u).of_comp_right
    (FinRealProjectiveSpace.isLocalDiffeomorph_proj u)

/-- The projective 3-space of the proofs is diffeomorphic to the official one: the class of a point
of the 3-sphere up to sign goes to the line through the point. -/
def spaceDiffeomorph : Canon.ProjectiveSpaceThree.Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FinRealProjectiveSpace 3 :=
  isLocalDiffeomorph_toLine.diffeomorphOfBijective bijective_toLine

/-- The diffeomorphism sends the class of a point of the 3-sphere to the line through the point. -/
@[simp] theorem spaceDiffeomorph_proj (u : Canon.SphereThree) :
    spaceDiffeomorph (Canon.ProjectiveSpaceThree.proj u) = FinRealProjectiveSpace.proj 3 u := rfl

/-- The diffeomorphism of the two projective 3-spaces carries the orientation used in the proofs to
the official one. -/
theorem preserves_spaceDiffeomorph :
    (Orientation.ofOther Canon.ProjectiveSpaceThree.orientation).Preserves
      (Published2.ProjectiveSpace.orientation 3 (by decide)) spaceDiffeomorph := by
  refine (Orientation.preserves_toOther_iff _ _ _).1 fun x => ?_
  obtain ⟨u, rfl⟩ := Canon.ProjectiveSpaceThree.surjective_proj x
  have h : (sphereOrientation 3).Preserves (Published2.ProjectiveSpace.orientation 3 (by decide))
      (FinRealProjectiveSpace.proj 3) := Orientation.preserves_descend _ _ _ _ _ _ _
  have h1 := (Orientation.preserves_toOther_iff _ _ _).2 h u
  rw [toOther_sphereOrientation] at h1
  have hc : Canon.differential (𝓡 3) (𝓡 3) (FinRealProjectiveSpace.proj 3) u =
      (Canon.differential (𝓡 3) (𝓡 3) spaceDiffeomorph (Canon.ProjectiveSpaceThree.proj u)).comp
        (Canon.differential (𝓡 3) (𝓡 3) Canon.ProjectiveSpaceThree.proj u) :=
    mfderiv_comp u (spaceDiffeomorph.mdifferentiable (by simp) _)
      (Canon.ProjectiveSpaceThree.isLocalDiffeomorph_proj.contMDiff.mdifferentiableAt (by simp))
  rw [hc] at h1
  exact (Canon.ProjectiveSpaceThree.preserves_proj u).of_comp_right h1

end Published2.Links.ProjectiveSpace
