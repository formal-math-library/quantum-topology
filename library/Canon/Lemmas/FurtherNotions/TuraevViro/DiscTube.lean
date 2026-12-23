/-
The cylinder over the disc with its tube, triangulated by one tetrahedron.
-/
import Canon.Lemmas.Supplements.TuraevViro.TubedTriangulation
import Canon.Lemmas.FurtherNotions.TuraevViro.ConeClosure
import Canon.Lemmas.FurtherNotions.TuraevViro.DiscCylinder
import Canon.TuraevViro.Extended.RelativeTriangulation

/-!
# One tetrahedron and a tube

The cylinder over the disc, marked at one point of the circle, is triangulated by one tetrahedron
relative to its ends: the source is one triangle, and the target consists of the other three.

## Main definitions

* `FurtherNotions.RoundTriangle.discTube`: the triangulation.
-/

open TuraevViro

noncomputable section

namespace FurtherNotions.RoundTriangle

variable {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle}
  {ι : W.carrier → ℂ} (h : BordismB.IsStandardDisc W ι)

/-- The cylinder over the disc as one tetrahedron, with a tube along its side: from one triangle to
the three that join its sides to the last vertex. -/
def discTube : RelativeTriangulation (BordismB.TwoBordism.cylinder W) (triangleSurface h)
    (coneSurface h) (⊤ : AbstractSimplicialComplex (Fin 4)) {s |
      (cylinderTriangulation h).IsPositiveOrderingOver
        (BordismB.TwoBordism.cylinder W).orientation (Quot.mk _) s} where
  toHomeomorph := (cylinderTriangulation h).toHomeomorph
  isOriented := ⟨isSmoothlyOrientable_cylinderTriangulation h, rfl⟩
  source := (Fin.castSucc : Fin 3 → Fin 4)
  target := (id : Fin 4 → Fin 4)
  source_strictMono := Fin.strictMono_castSucc
  target_strictMono := strictMono_id
  source_point := cylinderTriangulation_source h
  target_point := cylinderTriangulation_target h
  disc_sides _ := by
    obtain ⟨h013, h123, h023⟩ := isPositiveOrdering_cone h
    refine Eq.trans ?_ (walk_coneClosure h013 h123 h023).symm
    exact List.map_map.symm.trans (congrArg (List.map (Prod.map Fin.castSucc Fin.castSucc))
      (walk_triangleClosure (isPositiveOrdering_triangle h)))
  exists_decomposition := Supplements.Tubes.exists_decomposition_tubedCobordism (coneSurface h) _
    (strictMono_id (α := Fin 4)).injective (cylinderTriangulation_target h)

end FurtherNotions.RoundTriangle
