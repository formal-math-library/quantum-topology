import Canon.Knot.Tube
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Filling

/-!
# The new solid torus of a surgery is a tube

`Filling.solidTorus F` is the image of `ℝ × D²` under the parametrisation of the solid torus that
a surgery on a knot glues in. That parametrisation is a tubular neighbourhood of its core, and
`Filling.solidTorus F` is the closed neighbourhood that `Knot.Tube.closedTube` attaches to it.

## Main results

* `Published3.Links.exists_tube_closedTube_eq_solidTorus`
-/

open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

namespace Published3.Links

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- **The solid torus of a filling is the closed neighbourhood of a tube**: the parametrisation of
the new solid torus is a tube of its core. -/
theorem exists_tube_closedTube_eq_solidTorus (F : Filling oY T p q r s M oM) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K'),
      T' 0 = F.h ∧ T'.closedTube = F.solidTorus := by
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube (h := fun _ => F.h)
    F.isOpenEmbedding.isEmbedding (fun _ => F.contMDiff_h) (fun _ => F.bijective_mfderiv_h)
    (fun _ => F.det) F.glue'
  have h : T' 0 = F.h := funext fun x => hT' 0 x
  refine ⟨K', T', h, ?_⟩
  rw [Knot.Tube.closedTube, Set.iUnion_eq_const (fun i => by rw [Subsingleton.elim i 0, h])]
  rfl

end Published3.Links
