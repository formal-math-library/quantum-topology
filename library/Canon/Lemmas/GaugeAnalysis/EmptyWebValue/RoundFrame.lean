/-
The curvature of the round metric on the bifold of the empty web.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Metric
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.SphereCurvature
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.SphereForm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GramMatrix

/-!
# The curvature of the round metric

The manifold over the bifold of the empty web maps to the unit sphere, and the frames of the round
metric go to orthonormal ones.

## Main result

* `GaugeAnalysis.EmptyWebValue.riemann_roundMetric`: the curvature is constant.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis.WebAtlas GaugeAnalysis.EmptyWebFlat
open FurtherProofs.InstantonKnot (MetricFrame)
open FurtherProofs.Orbifold.Official (Over metricFrame hasGram)

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

section Frames

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M n} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {f : M → W}

/-- A map which carries the frame at a point to an orthonormal one does so with each gauge. -/
theorem inner_frameDeriv_gauge {y : M}
    (h : ∀ i j, ⟪frameDeriv T.frame i f y, frameDeriv T.frame j f y⟫ = if i = j then 1 else 0)
    (k : T.Index) (i j : Fin n) :
    ⟪frameDeriv (T.gauge k) i f y, frameDeriv (T.gauge k) j f y⟫ = if i = j then 1 else 0 := by
  have h1 (i : Fin n) : frameDeriv (T.gauge k) i f y =
      ∑ a, T.turn k y i a • frameDeriv T.frame a f y :=
    (map_sum (mfderiv I 𝓘(ℝ, W) f y) _ _).trans
      (Finset.sum_congr rfl fun a _ => map_smul (mfderiv I 𝓘(ℝ, W) f y) _ _)
  have h2 := congrFun (congrFun (T.turn_mul_transpose k y) i) j
  rw [h1, h1, sum_inner, ← Matrix.one_apply, ← h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [inner_sum, real_inner_smul_left, real_inner_smul_right, h, mul_comm]

/-- A map whose derivatives in coordinates have the Gram matrix of the metric carries the frame to
an orthonormal one. -/
theorem inner_frameDeriv_of_hasGram {θ : Coord n → M} {r : Coord n} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : T.HasGram θ r G) (hf : MDifferentiableAt I 𝓘(ℝ, W) f (θ r))
    (hθ : MDifferentiableAt 𝓘(ℝ, Coord n) I θ r)
    (hG : G = Matrix.gram ℝ fun μ => fderiv ℝ (f ∘ θ) r (EuclideanSpace.single μ 1))
    (i j : Fin n) :
    ⟪frameDeriv T.frame i f (θ r), frameDeriv T.frame j f (θ r)⟫ = if i = j then 1 else 0 := by
  obtain ⟨Q, hQ, -, h1⟩ := h
  have h2 (i : Fin n) : frameDeriv T.frame i f (θ r) =
      ∑ μ, Q i μ • fderiv ℝ (f ∘ θ) r (EuclideanSpace.single μ 1) := by
    have h3 := mfderiv_comp r hf hθ
    rw [mfderiv_eq_fderiv] at h3
    have h4 : frameDeriv T.frame i f (θ r) = fderiv ℝ (f ∘ θ) r (WithLp.toLp 2 (Q i)) :=
      (congrArg (mfderiv I 𝓘(ℝ, W) f (θ r)) (h1 i)).trans
        (congrArg (fun L : Coord n →L[ℝ] W => L (WithLp.toLp 2 (Q i))) h3).symm
    rw [h4]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 (Q i)), map_sum]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [← Matrix.one_apply, ← hQ, h2, h2, hG]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

end Frames

variable {r : ℝ} {hr : 0 < r}

/-- The map of the manifold over the bifold to the unit sphere. -/
def spherePoint (y : Over (flatAtlas hr)) : Pairs := unitPair y.index.1 y.coord

theorem spherePoint_eventuallyEq (y : Over (flatAtlas hr)) :
    spherePoint =ᶠ[𝓝 y] fun z => unitPair y.index.1 z.coord := by
  filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z (hz : z.index = y.index)
  rw [spherePoint, hz]

theorem contMDiff_spherePoint :
    ContMDiff 𝓘(ℝ, Coord 3) 𝓘(ℝ, Pairs) ∞ (spherePoint (hr := hr)) := fun y =>
  ContMDiffAt.congr_of_eventuallyEq
    ((contDiff_unitPair y.index.1).contMDiff.comp Over.contMDiff_coord).contMDiffAt
    (spherePoint_eventuallyEq y)

variable (ho : (flatAtlas hr).IsOriented)

theorem isSphereImmersion_spherePoint : IsSphereImmersion
    (metricFrame (roundMetric hr) ho convex_band).cover (spherePoint (hr := hr)) where
  contMDiff := contMDiff_spherePoint
  norm_eq_one _ := norm_unitPair _ _
  inner_frameDeriv i j y := by
    have h0 := ((flatAtlas hr).isOpen_domain (Over.index y).1).mem_nhds (Over.coord_mem y)
    have h1 := hasGram (roundMetric hr) ho convex_band (Over.coord_mem y)
    have h2 : spherePoint ∘ Over.mk (Over.index y) =ᶠ[𝓝 (Over.coord y)]
        unitPair (Over.index y).1 := by
      filter_upwards [h0] with x hx
      rw [Function.comp_apply, spherePoint, Over.index_mk, Over.coord_mk hx]
    have h3 := inner_frameDeriv_of_hasGram h1 (f := spherePoint (hr := hr))
      (contMDiff_spherePoint.mdifferentiable (by simp) _)
      (((Over.contMDiffOn_mk (Over.index y)).contMDiffAt h0).mdifferentiableAt (by simp))
      (by rw [h2.fderiv_eq]; rfl) i j
    rwa [Over.mk_coord] at h3

theorem isSphereMap_spherePoint
    (k : (metricFrame (roundMetric hr) ho convex_band).cover.Index) :
    IsSphereMap (metricFrame (roundMetric hr) ho convex_band).cover k (spherePoint (hr := hr))
      ((metricFrame (roundMetric hr) ho convex_band).cover.source k) where
  isOpen := MetricFrame.isOpen_source _ k
  subset_source := subset_rfl
  contMDiffOn := contMDiff_spherePoint.contMDiffOn
  norm_eq_one _ := norm_unitPair _ _
  inner_frameDeriv {y} i j _ := inner_frameDeriv_gauge
    (fun i j => (isSphereImmersion_spherePoint ho).inner_frameDeriv i j y) k i j

/-- **The curvature of the round metric** is constant. -/
theorem riemann_roundMetric (k : (metricFrame (roundMetric hr) ho convex_band).cover.Index)
    {y : Over (flatAtlas hr)}
    (hy : y ∈ (metricFrame (roundMetric hr) ho convex_band).cover.source k) (i j m l : Fin 3) :
    (metricFrame (roundMetric hr) ho convex_band).cover.riemann k i j y m l =
      (if m = i then 1 else 0) * (if j = l then 1 else 0) -
        (if m = j then 1 else 0) * (if i = l then 1 else 0) :=
  riemann_of_sphere ((WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq.trans (by simp))
    (isSphereMap_spherePoint ho k) hy i j m l

end GaugeAnalysis.EmptyWebValue

end
