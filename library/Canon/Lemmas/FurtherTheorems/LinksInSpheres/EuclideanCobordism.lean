/-
Link cobordisms of Euclidean space in the product of the segment and the 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabSurface
import Canon.FurtherTheorems.LinksInSpheres.Extension

/-!
# Cobordisms of Euclidean space as cobordisms of 3-spheres

Inverse stereographic projection carries every link cobordism of `ℝ³ × [0, 1]` to a link cobordism
between links in 3-spheres.

## Main results

* `FurtherTheorems.LinksInSpheres.OrientedCobordism.exists_isEuclidean`: this cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Cobordisms of Euclidean space are cobordisms of 3-spheres.**  Every link cobordism of
`ℝ³ × [0, 1]` is, by inverse stereographic projection, one between links in 3-spheres. -/
theorem OrientedCobordism.exists_isEuclidean {K K' : SphereLink} (hK : IsVerticalLink K L)
    (hK' : IsVerticalLink K' L') (S : Knot.LinkCobordism L L') :
    ∃ C : OrientedCobordism (ofSphereLink K) (ofSphereLink K'), C.IsEuclidean S := by
  obtain ⟨T, hc, hb, hpos, hf⟩ := exists_slabSurface S
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨η, hη, htop⟩ := S.top'
  refine ⟨{ space := BordismB.cylinder standardSphere
            isProduct' := ⟨cylinderDiffeomorph standardSphere⟩
            surface := T
            boundary_surface' := hb
            incoming' := ?_
            outgoing' := ?_ }, cylinderDiffeomorph standardSphere,
    cylinderDiffeomorph_inCollar_zero, cylinderDiffeomorph_outCollar_zero, hc, hpos⟩
  · refine isProductNearEnd_of_level hK hc hf
      ((BordismB.cylinder standardSphere).isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable
        (n := ∞) (by simp)) (fun _ => rfl) (fun p => cylinderInCollar_fst p)
      (fun t ht => ⟨hasDerivAt_collarProfile (by linarith), by positivity⟩) hε fun t ht ht' => ?_
    have hle : collarProfile t ≤ t := div_le_self ht (by linarith)
    exact (eventually_lt_nhds (hle.trans_lt ht')).mono fun τ hτ => hbot τ hτ
  · refine isProductNearEnd_of_level hK' hc hf
      ((BordismB.cylinder standardSphere).isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable
        (n := ∞) (by simp)) (fun _ => rfl) (κ := fun t => 1 - collarProfile t)
      (fun p => cylinderOutCollar_fst p)
      (fun t ht => ⟨(hasDerivAt_collarProfile (by linarith)).const_sub 1, by
        rw [neg_mul_neg]; positivity⟩) hη fun t ht ht' => ?_
    have hle : collarProfile t ≤ t := div_le_self ht (by linarith)
    exact (eventually_gt_nhds (show 1 - η < 1 - collarProfile t by linarith)).mono
      fun τ hτ => htop τ hτ

end FurtherTheorems.LinksInSpheres

end
