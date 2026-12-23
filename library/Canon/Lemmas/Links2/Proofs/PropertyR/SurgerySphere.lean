/-
The surgery spheres of the proof of Property R and the reducing spheres of a filled 3-manifold.
-/
import Canon.Lemmas.Links2.Proofs.ThreeManifold.EssentialSurface
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Marks
import Canon.Published2.DehnFilling.MinimalSphere

/-!
# Surgery spheres

A surgery sphere of a knot is a sphere in the manifold given by zero surgery on the knot, together
with the surgery.  The surgery is a Dehn filling of the exterior of the knot, so there are the
official notions of a reducing sphere and of the punctured sphere that is left in the exterior.

## Main definitions

* `Published2.Links.PropertyR.solidTorus S`: the new solid torus of the surgery.

## Main results

* `Published2.Links.PropertyR.exists_homeomorph_planar`: the trace of the sphere in the complement
  of the knot is the punctured sphere.
* `Published2.Links.PropertyR.isReducing_iff`: the reducing spheres are the official ones.
-/

open Set Metric Topology Canon.PropertyR

namespace Published2.Links.PropertyR

variable {K : Canon.Knot}

/-- The new solid torus of the surgery, parametrised by the closed disc and the circle. -/
def solidTorus (S : SurgerySphere K) (_ : Unit) (p : closedBall (0 : ℂ) 1 × Circle) :
    S.surgered.carrier :=
  S.newTube (p.2, p.1)

/-- The sphere without the points on the core of the new solid torus. -/
theorem puncturedSurface_solidTorus (S : SurgerySphere K) :
    DehnFilling.puncturedSurface (solidTorus S) S.carrier =
      S.carrier \ Canon.coreCircle S.newTube :=
  congrArg (S.carrier \ ·) (iUnion_const (ι := Unit) (Canon.coreCircle S.newTube))

/-- **The planar piece of the proofs is the official punctured sphere**, for all surgery spheres:
the identification of the complements of the two cores restricts to a homeomorphism of the one onto
the other. -/
theorem exists_homeomorph_planar (S : SurgerySphere K) :
    ∃ e : S.planar ≃ₜ DehnFilling.puncturedSurface (solidTorus S) S.carrier,
      ∀ x, (e x : S.surgered.carrier) = S.map x := by
  have he : IsEmbedding (S.planar.domRestrict S.map) :=
    S.isOpenEmbedding_map.isEmbedding.comp (IsEmbedding.inclusion inter_subset_left)
  have hr : range (S.planar.domRestrict S.map) =
      DehnFilling.puncturedSurface (solidTorus S) S.carrier := by
    rw [range_domRestrict, SurgerySphere.planar, image_inter_preimage, S.image_map, inter_comm,
      puncturedSurface_solidTorus, sdiff_eq]
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ => rfl⟩

/-- The manifold given by the surgery is a topological 3-manifold. -/
theorem isTopologicalManifold_surgered (S : SurgerySphere K) :
    TopManifold.IsTopologicalManifold 3 S.surgered.carrier :=
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3))
    S.surgered.carrier
  TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
    ⟨_, mem_chart_source (EuclideanSpace ℝ (Fin 3)) x⟩

/-- **The reducing surgery spheres are the official reducing spheres**, for all surgery spheres. -/
theorem isReducing_iff (S : SurgerySphere K) :
    S.IsReducing ↔ ThreeManifold.IsReducingSphere S.carrier :=
  (not_congr (ThreeManifold.boundsBall_iff (isTopologicalManifold_surgered S))).trans
    (and_iff_right ⟨S.collar, S.collar_isOpenEmbedding, rfl⟩).symm

end Published2.Links.PropertyR
