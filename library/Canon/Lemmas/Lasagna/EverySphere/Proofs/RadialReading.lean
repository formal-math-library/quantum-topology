/-
Radial lasagna diagrams are those that are radial in coordinates.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Radial

/-!
# Radial diagrams in coordinates

## Main results

* `Lasagna.BallDiagram.isRadial_iff_exists_isReading`: the surface of a lasagna diagram with one
  removed ball is a link times the interval exactly when the diagram is, in coordinates, a radial
  diagram of the unit ball.
-/

open scoped Manifold ContDiff
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna.BallDiagram

variable {B : FourBall} {X : LinkInSphere}

/-- A diagram that is radial in some coordinates of its ball and of its boundary spheres is
radial. -/
theorem IsReading.isRadial {D : BallDiagram B (fun _ : Unit => X) X}
    {j : B.carrier → EuclideanSpace ℝ (Fin 4)}
    {k : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {K : SphereLink}
    {D₀ : Diagram (fun _ : Unit => K) K} (hD : D.IsReading j (fun _ => k) k D₀)
    (h : D₀.IsRadial) : D.IsRadial := by
  obtain ⟨r, hr0, hr1, hb, hc, hn⟩ := h
  refine ⟨j, r, hD.isUnitBall, hr0, hr1, ?_, fun x => ?_, ?_, ?_⟩
  · rw [hD.removed ()]
    refine (image_congr hb).trans ?_
    rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hr0.le,
      mul_one]
  · rw [(hD.inner ()).2.2, hD.outer.2.2]
    exact hb _ (sphere_subset_closedBall (k x).2)
  · rw [hD.surface.1, hc, OrientedFramedLink.carrier_eq_image hD.outer.2.1]
    simp only [hD.outer.2.2, exists_mem_image]
  · have ht : ∀ (t : ℝ) v, tangentMap (𝓡 3) (𝓡 4) (fun x => t • j (D.outer x)) v =
        tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => t • q)
          (tangentMap (𝓡 3) (𝓡 4)
            (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)))
            (tangentMap (𝓡 3) (𝓡 3) k v)) := fun t v => by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hc : MDifferentiable (𝓡 3) (𝓡 4)
          fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)) :=
        (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
      have hk : MDifferentiable (𝓡 3) (𝓡 3) k := k.mdifferentiable (by simp)
      have ht : MDifferentiable (𝓡 4) (𝓡 4) fun q : EuclideanSpace ℝ (Fin 4) => t • q :=
        (contDiff_const_smul (n := ∞) t).contMDiff.mdifferentiable (by simp)
      rw [← tangentMap_comp_at v (hc _) (hk _), ← tangentMap_comp_at v (ht _) ((hc.comp hk) _)]
      exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 4) f v)
        (funext fun x => congrArg (t • ·) (hD.outer.2.2 x))
    rw [hD.surface.2.2, hn, ← hD.outer.2.1.2]
    simp only [ht, exists_mem_image]

/-- **Radial diagrams in coordinates.**  The surface of a lasagna diagram in a 4-ball, with one
removed ball, is a link times the interval exactly when coordinates of the ball and of the boundary
spheres make it a radial diagram of the unit ball. -/
theorem isRadial_iff_exists_isReading {D : BallDiagram B (fun _ : Unit => X) X} :
    D.IsRadial ↔ ∃ (j : B.carrier → EuclideanSpace ℝ (Fin 4))
      (k : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : SphereLink) (D₀ : Lasagna.Diagram (fun _ : Unit => K) K),
      D.IsReading j (fun _ => k) k D₀ ∧ Diagram.IsRadial D₀ :=
  ⟨IsRadial.exists_isReading, fun ⟨_, _, _, _, hD, h⟩ => hD.isRadial h⟩

end Lasagna.BallDiagram

end
