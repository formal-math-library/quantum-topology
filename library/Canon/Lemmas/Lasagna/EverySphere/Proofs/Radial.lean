/-
Radial lasagna diagrams in arbitrary 4-balls.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Laws
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Radial diagrams in any 4-ball

## Main results

* `Lasagna.BallDiagram.IsRadial.exists_isReading`: radial diagrams have radial readings.
* `Lasagna.Theory.of_value_radial`: the map of a radial diagram is the identity.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v w

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {B : FourBall} {X : LinkInSphere}

/-- **Radial diagrams have radial readings.** -/
theorem BallDiagram.IsRadial.exists_isReading {D : BallDiagram B (fun _ : Unit => X) X}
    (h : D.IsRadial) : ∃ (j : B.carrier → EuclideanSpace ℝ (Fin 4))
      (k : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K : SphereLink)
      (D₀ : Diagram (fun _ : Unit => K) K), D.IsReading j (fun _ => k) k D₀ ∧ D₀.IsRadial := by
  obtain ⟨j, r, hj, hr0, hr1, hr, hi, hc, hn⟩ := h
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞ fun p : EuclideanSpace ℝ (Fin 4) => r • p :=
    (contDiff_const_smul r).contMDiff
  have hsB : (fun p : EuclideanSpace ℝ (Fin 4) => r • p) '' closedBall 0 1 = closedBall 0 r := by
    rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hr0.le,
      mul_one]
  have ho : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      fun p : EuclideanSpace ℝ (Fin 4) => r • p := fun p =>
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => r • x)
        (r • ContinuousLinearMap.id ℝ _) p := (hasFDerivAt_id p).const_smul r
      rw [hd.fderiv]
      simp [ContinuousLinearMap.det, LinearMap.det_smul, hr0])
  obtain ⟨b, hb⟩ := hj.exists_ball ⟨fun p => r • p, univ, isOpen_univ, subset_univ _,
    hs.contMDiffOn, (smul_right_injective _ hr0.ne').injOn, fun p _ => ho p,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩ (hsB.subset.trans (closedBall_subset_ball hr1))
  obtain ⟨k, k₀, L, T, D₀, hD, hDb⟩ := D.exists_isReading hj (b := fun _ => b) fun _ => by
    refine hj.injective.image_injective ?_
    rw [Ball.image, image_image, hr, ← hsB]
    exact image_congr hb
  have hD₀ : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D₀.ball ()).toFun p = r • p :=
    fun p hp => (hDb () p hp).trans (hb p hp)
  obtain rfl : k = fun _ => k₀ := funext fun _ => Diffeomorph.ext fun x =>
    (D₀.ball ()).injective_sphereMap <| by
      rw [← (hD.inner ()).2.2, hi, hD.outer.2.2]
      exact (hD₀ _ (sphere_subset_closedBall (k₀ x).2)).symm
  obtain rfl : L = fun _ => T := funext fun i => (hD.inner i).2.1.unique hD.outer.2.1
  refine ⟨j, k₀, T, D₀, hD, r, hr0, hr1, hD₀, ?_, ?_⟩
  · rw [← hD.surface.1, hc, OrientedFramedLink.carrier_eq_image hD.outer.2.1]
    simp only [hD.outer.2.2, exists_mem_image]
  · have ht : ∀ (t : ℝ) v, tangentMap (𝓡 3) (𝓡 4) (fun x => t • j (D.outer x)) v =
        tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => t • q)
          (tangentMap (𝓡 3) (𝓡 4) (fun q : S3 => (q : EuclideanSpace ℝ (Fin 4)))
            (tangentMap (𝓡 3) (𝓡 3) k₀ v)) := fun t v => by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hc : MDifferentiable (𝓡 3) (𝓡 4) fun q : S3 => (q : EuclideanSpace ℝ (Fin 4)) :=
        (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
      have hk : MDifferentiable (𝓡 3) (𝓡 3) k₀ := k₀.mdifferentiable (by simp)
      have ht : MDifferentiable (𝓡 4) (𝓡 4) fun q : EuclideanSpace ℝ (Fin 4) => t • q :=
        (contDiff_const_smul (n := ∞) t).contMDiff.mdifferentiable (by simp)
      rw [← tangentMap_comp_at v (hc _) (hk _), ← tangentMap_comp_at v (ht _) ((hc.comp hk) _)]
      exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 4) f v)
        (funext fun x => congrArg (t • ·) (hD.outer.2.2 x))
    rw [← hD.surface.2.2, hn, ← hD.outer.2.1.2]
    simp only [ht, exists_mem_image]

/-- **Radial diagrams.**  The map of a radial diagram is the identity. -/
theorem Theory.of_value_radial {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {D : BallDiagram B (fun _ : Unit => X) X} (h : D.IsRadial) (p : ℤ × ℤ)
    (x : A.space (standardLink X) p) :
    DirectSum.of (fun q => A.space (standardLink X) q) (D.surface.degree N fun _ => p)
        (A.value D (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space (standardLink X) q) p x := by
  obtain ⟨j, k, K, D₀, hD, hr⟩ := h.exists_isReading
  refine of_eq_of_apply_eq (fun q => A.coordinate k hD.outer.1 hD.outer.2.1 q) ?_
  rw [A.of_coordinate_value hD]
  exact A.evaluate_radial' D₀ hr p (A.coordinate k hD.outer.1 hD.outer.2.1 p x)

end Lasagna

end
