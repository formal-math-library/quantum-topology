/-
Collars of the boundaries of compact oriented surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.Proofs.SurfaceCollar

/-!
# Collars of compact oriented surfaces

The boundary of a compact oriented smooth surface, with the restricted charts and the orientation
induced by the surface, is a closed oriented 1-manifold, and it has a collar in the surface.

## Main results

* `BordismB.exists_collar_of_compact`: the collar.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open ClosedOrientedManifold

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **The smooth collar of a compact oriented surface.**  A compact oriented smooth surface with
boundary has a collar of its boundary: a closed oriented smooth 1-manifold `M` and an injective
local diffeomorphism of `[0, ∞) × M` into the surface which reverses orientation and whose bottom
`{0} × M` is the boundary.  Here `M` is the boundary with the restricted charts, oriented
outward normal first. -/
theorem exists_collar_of_compact (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ (M : ClosedOrientedManifold 1) (c : EuclideanHalfSpace 1 × M.carrier → F),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      (halfLine.prod M.orientation).Reverses o c ∧
      (𝓡∂ 2).boundary F = c '' {p | p.1.1 0 = 0} := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := Manifold.BoundaryChart.isManifold_boundary 2 F
  have : CompactSpace ((𝓡∂ 2).boundary F) := Manifold.compactSpace_boundary
  obtain ⟨c, hc, hinj, h0, -, hv⟩ := Manifold.exists_collar_boundary (F := F)
  obtain ⟨oM, hoM⟩ := Manifold.exists_orientation_boundary_reverses o
  refine ⟨⟨(𝓡∂ 2).boundary F, oM⟩, c, hc, hinj, hoM c hc h0 hv, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨(Manifold.halfLineMk 0, ⟨x, hx⟩), Manifold.halfLineCoord_mk_of_nonneg le_rfl, h0 _⟩
  · rintro ⟨p, hp, rfl⟩
    have hp1 : p.1 = Manifold.halfLineMk 0 :=
      Manifold.halfLine_ext ((show Manifold.halfLineCoord p.1 = 0 from hp).trans
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    have hp' : p = (Manifold.halfLineMk 0, p.2) := Prod.ext hp1 rfl
    rw [hp', h0]
    exact p.2.2

end FurtherProofs.RationalSurgery.BordismB

end
