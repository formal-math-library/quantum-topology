/-
The disc as a surface with one boundary circle and the 3-ball as its trivial cylinder.
-/
import Canon.HomologyCylinder.Basic
import Canon.Lemmas.HomologyCylinder.DiscClasses
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Surface.DiscType

/-!
# The homology cylinder over the disc

The closed disc is a surface `Σ_{0,1}`, and the closed 3-ball, with the two hemispheres as
embeddings, is a homology cylinder over it: both orientation conditions hold for one choice of
fundamental class.

## Main results

* `HomologyCylinder.Disc.exists_cylinder`: the 3-ball over the disc, for either orientation.
-/

open CategoryTheory Set Metric AlgebraicTopology TopManifold

noncomputable section

namespace HomologyCylinder.Disc

/-- The disc as a surface with one boundary circle. -/
def surface (d : relativeHomology ℤ (univ : Set D2) (manifoldBoundary 2 D2) (subset_univ _) 2)
    (hd : Submodule.span ℤ {d} = ⊤) : Surface.OneBoundary 0 where
  carrier := D2
  isOfType := Surface.isOfType_closedBall_euclidean
  fundamentalClass := d
  exists_orientation := exists_rOrientation_disc d hd
  basepoint := east
  basepoint_mem := east_mem

/-- **The 3-ball is a homology cylinder over the disc**, with the two hemispheres. -/
theorem exists_cylinder :
    ∃ (S : Surface.OneBoundary 0) (M : HomologyCylinder S) (e : D2 ≃ₜ S.carrier)
      (f : D3 ≃ₜ M.carrier), (∀ x, M.plus (e x) = f (hemisphere 1 x)) ∧
      (∀ x, M.minus (e x) = f (hemisphere (-1) x)) ∧
      Submodule.span ℤ {M.fundamentalClass} = ⊤ := by
  obtain ⟨d, z, hd, hz, h⟩ := exists_classes
  let S := surface (manifoldBoundary_D2.symm ▸ d) (span_eq_top_of_eq manifoldBoundary_D2.symm hd)
  let M : HomologyCylinder S := by
    refine
      { carrier := D3
        isTopologicalManifold := isTopologicalManifold_closedBall
        compactSpace := inferInstance
        fundamentalClass := (manifoldBoundary_D3.symm ▸ z :)
        exists_orientation := ?_
        plus := hemisphere 1
        minus := hemisphere (-1)
        isEmbedding_plus := isEmbedding_hemisphere 1
        isEmbedding_minus := isEmbedding_hemisphere (-1)
        range_union_range := range_hemisphere_union.trans manifoldBoundary_D3.symm
        range_inter_range :=
          range_hemisphere_inter.trans (congrArg (hemisphere 1 '' ·) manifoldBoundary_D2.symm)
        eq_on_boundary := fun x hx =>
          hemisphere_eq_of_mem 1 (-1) ((Set.ext_iff.1 manifoldBoundary_D2 x).1 hx)
        orientation_plus := ?_
        orientation_minus := ?_
        isIso_plus := isIso_singularHomology_hemisphere 1
        isIso_minus := isIso_singularHomology_hemisphere (-1) }
    · exact exists_rOrientation_ball_of_span_eq_top (by norm_num) _
        (span_eq_top_of_eq manifoldBoundary_D3.symm hz)
    · exact orientation_plus_of_eq (h 1) manifoldBoundary_D2.symm manifoldBoundary_D3.symm _ _
    · exact orientation_minus_of_eq (h (-1)) manifoldBoundary_D2.symm manifoldBoundary_D3.symm _ _
  exact ⟨S, M, Homeomorph.refl _, Homeomorph.refl _, fun _ => rfl, fun _ => rfl,
    span_eq_top_of_eq manifoldBoundary_D3.symm hz⟩

end HomologyCylinder.Disc
