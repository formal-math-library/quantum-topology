/-
Embeddings of a 0-trace in the 4-sphere and in four-space.
-/
import Canon.Lemmas.Kirby.ZeroTrace.SliceOfImmersion
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.InwardPush
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The 0-trace in the 4-sphere

A trace has a boundary, so an embedding in the 4-sphere, pushed into the interior, misses a
point and may be read in `ℝ⁴`; conversely inverse stereographic projection carries an embedding
in `ℝ⁴` into the 4-sphere.

## Main results

* `Kirby.TraceGluing.isSlice_of_sphereEmbedding`: a knot whose trace embeds in the sphere is slice.
* `Kirby.TraceGluing.exists_sphereEmbedding`: a trace in `ℝ⁴` embeds in the sphere.
-/

open Set Metric Function Module
open scoped Manifold ContDiff Topology

namespace Kirby.TraceGluing

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G

/-- **A knot whose trace embeds smoothly in the 4-sphere is slice.** -/
theorem isSlice_of_sphereEmbedding {f : W → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hf : Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ f) : Knot.IsSlice K := by
  have := G.compactSpace
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 + 1))
  have := G.t2Space
  obtain ⟨φ, hφ, -, hφi, hφC⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 4) (M := W) isCompact_univ
  obtain ⟨x₀, hx₀⟩ := G.boundary_nonempty
  have hfd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 4) f x) := fun x =>
    Manifold.IsImmersionAt.mfderiv_injective (by simp) (hf.isImmersion.isImmersionAt x)
  have hmiss : ∀ x, f (φ 1 x) ≠ f x₀ := fun x h =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4) (M := W)).le_bot
      ⟨hφC 1 one_pos x (mem_univ x), by rw [hf.isEmbedding.injective h]; exact hx₀⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 4)) (-(f x₀))
  have hsrc : ∀ y, y ≠ f x₀ → y ∈ c.source := fun y hy => by
    show y ∈ (stereographic' 4 (-(-(f x₀)))).source
    rw [neg_neg, stereographic'_source]
    exact hy
  have hφ1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (φ 1) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (fun x => f (φ 1 x)) := hf.contMDiff.comp hφ1
  have hgd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 4) (fun x => f (φ 1 x)) x) := fun x => by
    rw [show (fun x => f (φ 1 x)) = f ∘ φ 1 from rfl,
      mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp)) (hφ1.mdifferentiableAt (by simp))]
    exact (hfd _).comp ((hφi 1).2.1 x)
  have hc : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun x => c (f (φ 1 x))) :=
    contMDiffOn_chart.comp_contMDiff hg fun x => hsrc _ (hmiss x)
  refine G.isSlice_of_immersion hc
    (fun x y h => (hφi 1).1 (hf.isEmbedding.injective
      (c.injOn (hsrc _ (hmiss x)) (hsrc _ (hmiss y)) h))) fun x => ?_
  rw [show (fun x => c (f (φ 1 x))) = c ∘ fun x => f (φ 1 x) from rfl,
    mfderiv_comp x ((mdifferentiable_chart _).mdifferentiableAt (hsrc _ (hmiss x)))
      (hg.mdifferentiableAt (by simp))]
  exact ((mdifferentiable_chart _).mfderiv_injective (hsrc _ (hmiss x))).comp (hgd x)

/-- **A trace immersed injectively in four-space embeds smoothly in the 4-sphere.** -/
theorem exists_sphereEmbedding {f : W → EuclideanSpace ℝ (Fin 4)}
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f) (hfi : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x)) :
    ∃ g : W → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ g := by
  have := G.compactSpace
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 + 1))
  let v : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 4)) v
  have htgt : ∀ y, y ∈ c.target := fun y => by
    show y ∈ (stereographic' 4 (-v)).target
    rw [stereographic'_target]
    exact mem_univ y
  refine ⟨fun x => c.symm (f x), Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv
    (by simp) (contMDiffOn_chart_symm.comp_contMDiff hf fun x => htgt _)
    (fun x y h => hfi (c.symm.injOn (htgt _) (htgt _) h)) fun x => ?_⟩
  rw [show (fun x => c.symm (f x)) = c.symm ∘ f from rfl,
    mfderiv_comp x ((mdifferentiable_chart v).symm.mdifferentiableAt (htgt _))
      (hf.mdifferentiableAt (by simp))]
  exact ((mdifferentiable_chart v).symm.mfderiv_injective (htgt _)).comp (hd x)

end Kirby.TraceGluing
