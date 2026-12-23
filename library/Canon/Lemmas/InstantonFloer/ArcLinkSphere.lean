/-
Links with an arc in the 3-sphere as links with a curve.
-/
import Canon.Lemmas.InstantonFloer.ArcLinkTube
import Canon.Lemmas.InstantonFloer.ThreeSphere
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Links with an arc in the 3-sphere

Every link of the 3-sphere has a tubular neighbourhood, so for every link with an arc in the
3-sphere the sphere, the link and the arc form a closed oriented connected 3-manifold with a
link and a curve ending on it that satisfy the non-integral condition.

## Main results

* `SingularInstanton.ArcLink.isLinkCurve_sphere`: the non-integral condition in the 3-sphere.
* `SingularInstanton.ArcLink.toLinkWithCurve`: the 3-sphere with the link and the arc.
-/

open Set
open scoped Manifold

noncomputable section

namespace SingularInstanton

namespace ArcLink

variable {n : ℕ} (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- A link with an arc in the 3-sphere satisfies the non-integral condition. -/
theorem isLinkCurve_sphere : InstantonFloer.IsLinkCurve Γ.link.carrier (Γ.arc '' Icc 0 1) := by
  obtain ⟨N, -⟩ :=
    Knot.Tube.exists_closedTube_subset_sphere Γ.link isOpen_univ (subset_univ _)
  exact Γ.isLinkCurve_of_tube N

/-- A link with an arc in the 3-sphere as the oriented 3-sphere with the link and the arc as
subsets. -/
def toLinkWithCurve : InstantonFloer.LinkWithCurve :=
  ⟨⟨InstantonFloer.ThreeSphere.manifold, Γ.link.carrier, Γ.isSmoothLink_carrier⟩,
    Γ.arc '' Icc 0 1, Γ.isLinkCurve_sphere⟩

end ArcLink

end SingularInstanton
