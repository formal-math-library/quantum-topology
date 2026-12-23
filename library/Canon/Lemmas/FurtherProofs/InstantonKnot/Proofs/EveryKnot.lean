/-
Instanton knot homology of a knot in a closed connected 3-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Proofs.EveryManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws

/-!
# Instanton knot homology of every knot

The knot lies in a closed connected oriented 3-manifold and need not bound a surface.

## Main results

* `InstantonKnot.nonempty_knotHomology_equiv`: the groups are the same for all data.
* `InstantonKnot.nonempty_khi_equiv_of_seifertSurface_eq`: so are the summands for one Seifert
  surface.
-/

open scoped Manifold ContDiff
open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- **Instanton knot homology** does not depend on the data: the closure, the curve, the metric, the
perturbation and the orientations. -/
theorem nonempty_knotHomology_equiv (D D' : KnotData K oZ) :
    Nonempty (↥D.knotHomology ≃ₗ[ℂ] ↥D'.knotHomology) :=
  allLaws.nonempty_knotHomology_equiv D D'

/-- **The summands of instanton knot homology** for a Seifert surface do not depend on the other
data. -/
theorem nonempty_khi_equiv_of_seifertSurface_eq {D D' : KnotData K oZ}
    (h : D.geometry.seifertSurface = D'.geometry.seifertSurface) (i : ℤ) :
    Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)) :=
  allLaws.nonempty_khi_equiv h i

end FurtherProofs.InstantonKnot
