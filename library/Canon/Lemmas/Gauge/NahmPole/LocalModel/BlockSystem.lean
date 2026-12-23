/-
The block system of a chart of an atlas with a gauge and an orthonormal coframe.
-/
import Canon.Lemmas.Gauge.NahmPole.Forward.Reading
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Chart

/-!
# Block systems of gauged coframes

On the region of a chart of an atlas the system of a gauge and an orthonormal coframe reads the
linearisation.  Away from the pole the trivial gauge serves.

## Main results

* `KapustinWitten.IsGaugedCoframe.isBlockSystem`: the system is a block system of the chart.
* `KapustinWitten.exists_isGaugedCoframe`: an oriented chart carries a coframe with trivial gauge.
-/

open Set NahmPole
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- An oriented chart carries an orthonormal coframe with the trivial gauge. -/
theorem exists_isGaugedCoframe (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x))
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) :
    ∃ e, IsGaugedCoframe g φ G e 1 1 := by
  obtain ⟨e, he, hg⟩ := exists_coframe g hφ
  exact ⟨e, he, ⟨contDiffOn_const, contDiffOn_const⟩, fun z hz => (hg z hz).1,
    fun z hz => (hg z hz).2, fun z _ => ⟨G.one_mem, G.one_mem, one_mul 1, one_mul 1⟩⟩

variable [FiniteDimensional ℝ 𝔸] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝒰 : Atlas P o}

/-- **The block system of a gauged coframe.**  On the region of the chart the system reads the
linearisation. -/
theorem IsGaugedCoframe.isBlockSystem {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)} {c : Fin 𝒰.size}
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
    (h : IsGaugedCoframe g (𝒰.chart c) G e u v) (F : Fields P)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    IsBlockSystem g F c (frameReading e u v proj) (frameField e u v inc) (frameSymbol e)
      (frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj) (frameValueInv e u v proj) := by
  obtain ⟨hM, hN, -, hI⟩ := h.contDiffOn_frame inc proj
  have hR : 𝒰.region c ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := fun z hz => ⟨hz.1.1, hz.2⟩
  have hRd : 𝒰.region c ⊆ domain (𝒰.chart c) := hR.trans inter_subset_left
  exact ⟨hN.mono hRd, fun μ => (h.contDiffOn_frameSymbol (V := V) μ).mono hRd,
    (h.contDiffOn_frameZero (inc := inc) (proj := proj) F (𝒰.isOrientedChart c) (𝒰.source_subset c)).continuousOn.mono hR,
    hM.continuousOn.mono hRd, hI.continuousOn.mono hRd,
    fun z hz p hp => h.frameField_frameReading hinc hproj (hRd hz) hp,
    fun z hz p hp q hq => h.frameSystem_reading F hinc hproj hlie (hR hz).1 (hR hz).2 hp hq⟩

end KapustinWitten

end
