/-
The framing number of a framed link in an oriented 3-sphere without a parametrisation.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.VerticalFraming

/-!
# Framing numbers in 3-spheres

A framed link in an oriented 3-manifold that is diffeomorphic to the 3-sphere has a framing number:
that of the link of the unit sphere which a positive diffeomorphism carries to it.  The number does
not depend on the diffeomorphism, and for a drawn link with its vertical framing it is the sum of
the signs of the crossings.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.framingShift`: the framing number.
* `FurtherTheorems.LinksInSpheres.framingShift_eq`: every positive diffeomorphism computes it.
* `FurtherTheorems.LinksInSpheres.framingShift_of_isVerticalLink`: its value for a drawn link.
-/

open BordismB Manifold Lasagna Lasagna.GlTwo
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : ClosedOrientedManifold 3} {K : OrientedFramedLink (𝓡 3) M.carrier}

/-- The number `w` is the framing number of a link of the unit sphere that a positive diffeomorphism
carries to `K`. -/
def IsFramingShift (K : OrientedFramedLink (𝓡 3) M.carrier) (w : ℤ) : Prop :=
  ∃ (e : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (L : SphereLink),
    (sphereOrientation 3).Preserves M.orientation e ∧ L.IsMappedTo e K ∧ framingNumber L = w

/-- The framing number of a framed link in an oriented 3-sphere. -/
def framingShift (K : OrientedFramedLink (𝓡 3) M.carrier) : ℤ :=
  Classical.epsilon (IsFramingShift K)

/-- Links of the unit sphere that positive diffeomorphisms carry to one link have equal framing
numbers. -/
theorem framingNumber_eq_of_isMappedTo {e e' : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (he : (sphereOrientation 3).Preserves M.orientation e)
    (he' : (sphereOrientation 3).Preserves M.orientation e') {L L' : SphereLink}
    (hL : L.IsMappedTo e K) (hL' : L'.IsMappedTo e' K) : framingNumber L = framingNumber L' := by
  have hc : ∀ v, tangentMap (𝓡 3) (𝓡 3) (e.trans e'.symm) v =
      tangentMap (𝓡 3) (𝓡 3) e'.symm (tangentMap (𝓡 3) (𝓡 3) e v) := fun v =>
    tangentMap_comp_at v (e'.symm.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)
  refine framingNumber_mapped (he.diffeomorph_trans he'.diffeomorph_symm) ⟨?_, ?_⟩
  · rw [← hL'.symm.1, ← hL.1, Set.image_image]
    exact Set.image_congr fun v _ => hc v
  · rw [← hL'.symm.2, ← hL.2, Set.image_image]
    exact Set.image_congr fun v _ => hc v

/-- **Every positive diffeomorphism computes the framing number.** -/
theorem framingShift_eq {e : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (he : (sphereOrientation 3).Preserves M.orientation e) {L : SphereLink}
    (hL : L.IsMappedTo e K) : framingShift K = framingNumber L := by
  obtain ⟨e', L', he', hL', h⟩ :=
    Classical.epsilon_spec (p := IsFramingShift K) ⟨_, e, L, he, hL, rfl⟩
  exact h.symm.trans (framingNumber_eq_of_isMappedTo he' he hL' hL)

/-- **The framing number of a vertically framed drawn link is the sum of the signs of its
crossings.** -/
theorem framingShift_of_isVerticalLink (X : FoamCat.DrawnLink) {K : SphereLink}
    (hK : IsVerticalLink K X.link) :
    framingShift (M := ⟨S₃, sphereOrientation 3⟩) K = ∑ c, X.diagram.crossingSign c :=
  (framingShift_eq (M := ⟨S₃, sphereOrientation 3⟩) (e := Diffeomorph.refl (𝓡 3) S₃ ∞)
    (Orientation.preserves_diffeomorph_refl _) (by simp [OrientedFramedLink.IsMappedTo,
      tangentMap_id])).trans
        (FurtherProofs.LasagnaAlgebra.framingNumber_eq_sum_crossingSign X hK)

end FurtherTheorems.LinksInSpheres

end
