import Canon.Lasagna.Filling
import Canon.Lemmas.Links2.LasagnaImage.TangentMap

/-!
# Differentiability of the parametrisations of balls, and images of links
-/

open scoped Manifold ContDiff
open Metric

namespace Published2.LasagnaImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The parametrisation of a ball is differentiable on the closed unit ball. -/
theorem mdifferentiableAt_ball [T2Space W] {o : Manifold.Orientation I W} (b : Lasagna.Ball o)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1) :
    MDifferentiableAt (𝓡 4) I b.toFun p := by
  obtain ⟨U, hU, hb, h, -⟩ := b.exists_open'
  exact (h.contMDiffAt (hU.mem_nhds (hb hp))).mdifferentiableAt (by simp)

/-- The parametrisation of the boundary sphere of a ball is differentiable. -/
theorem mdifferentiableAt_sphereMap [T2Space W] {o : Manifold.Orientation I W} (b : Lasagna.Ball o)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : MDifferentiableAt (𝓡 3) I b.sphereMap p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (mdifferentiableAt_ball b (sphere_subset_closedBall p.2)).comp p
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiable (by simp) p)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W'] {K : Lasagna.OrientedFramedLink I W} {K' : Lasagna.OrientedFramedLink I' W'}

/-- A map that carries a link to another one carries its points to those of the other one. -/
theorem carrier_eq_image {f : W → W'} (h : K.IsMappedTo f K') : K'.carrier = f '' K.carrier := by
  rw [Lasagna.OrientedFramedLink.carrier, ← h.1, Set.image_image, Lasagna.OrientedFramedLink.carrier,
    Set.image_image]
  rfl

end Published2.LasagnaImage
