/-
Metrics on cobordisms of bifolds whose ends are stretched.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas

/-!
# Stretched ends

On an end of a cobordism the metric is the product of the metric of the line and of one on the
slices.  The time may be stretched.

## Main result

* `FurtherProofs.FoamMaps.exists_stretched`
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.WebProductCylinder

noncomputable section

namespace FurtherProofs.FoamMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {S₄ : Set (ℝ × M)} {A₄ : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {A : BifoldAtlas 3 I M S}
  {g₄ : BifoldMetric A₄} {g : BifoldMetric A}

variable (A₄) in
/-- The time in a chart. -/
def chartTime (i : A₄.Index) (z : Coord 4) : ℝ := (A₄.chart i z).1

variable (A₄) in
/-- The differential of the time in a chart. -/
def timeForm (i : A₄.Index) (z : Coord 4) (μ : Fin 4) : ℝ :=
  fderiv ℝ (chartTime A₄ i) z (EuclideanSpace.single μ 1)

/-- Changes of charts keep the time. -/
theorem chartTime_lift {i k : A₄.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : A₄.IsLift i k U ψ) {r : Coord 4} (hr : r ∈ U) :
    chartTime A₄ k (ψ r) = chartTime A₄ i r :=
  congrArg Prod.fst (hl.2.2.2.2 r hr)

/-- In the charts of an end the time is the first coordinate. -/
theorem chartTime_index {T : Set ℝ} (e : ProductEnd g₄ g T) {k : A.Index} {z : Coord 4}
    (hz : z ∈ A₄.domain (e.index k)) : chartTime A₄ (e.index k) z = z 0 := by
  have hz' := hz
  rw [e.domain_index] at hz'
  have h1 := e.chart_index k (z 0) hz'.1 (spacePart z) hz'.2
  rw [show timeCons (z 0) (spacePart z) = z from joinTime_spaceProj z] at h1
  exact congrArg Prod.fst h1

/-- In the charts of an end the differential of the time is the first unit vector. -/
theorem timeForm_index {T : Set ℝ} (e : ProductEnd g₄ g T) {k : A.Index} {z : Coord 4}
    (hz : z ∈ A₄.domain (e.index k)) : timeForm A₄ (e.index k) z = Pi.single 0 1 := by
  have h1 : chartTime A₄ (e.index k) =ᶠ[𝓝 z] EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :=
    eventually_of_mem ((A₄.isOpen_domain _).mem_nhds hz) fun y hy => chartTime_index e hy
  funext μ
  rw [timeForm, h1.fderiv_eq, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- Near a point of an end the time is the first coordinate after a change of charts. -/
theorem exists_isLift_index {T : Set ℝ} (e : ProductEnd g₄ g T) {i : A₄.Index} {z : Coord 4}
    (hz : z ∈ A₄.domain i) (ht : chartTime A₄ i z ∈ T) :
    ∃ (k : A.Index) (U : Set (Coord 4)) (ψ : Coord 4 → Coord 4),
      A₄.IsLift i (e.index k) U ψ ∧ z ∈ U ∧ ∀ y ∈ U, chartTime A₄ i y = ψ y 0 := by
  obtain ⟨k, x, hx, hkx⟩ := A.exists_chart (A₄.chart i z).2
  have h1 : timeCons (chartTime A₄ i z) x ∈ A₄.domain (e.index k) := by
    rw [e.domain_index]
    exact ⟨ht, hx⟩
  have h2 : A₄.chart i z = A₄.chart (e.index k) (timeCons (chartTime A₄ i z) x) := by
    rw [e.chart_index k _ ht x hx, hkx]
    rfl
  obtain ⟨U, ψ, hU, hzU, hUd, -, hm, hs, hc⟩ := A₄.exists_lift i (e.index k) z hz _ h1 h2
  refine ⟨k, U, ψ, ⟨hU, hUd, hm, hs, hc⟩, hzU, fun y hy => ?_⟩
  rw [← chartTime_index e (hm hy), chartTime, chartTime, hc y hy]

/-- On an end the time is smooth in the charts. -/
theorem contDiffAt_chartTime {T : Set ℝ} (e : ProductEnd g₄ g T) {i : A₄.Index} {z : Coord 4}
    (hz : z ∈ A₄.domain i) (ht : chartTime A₄ i z ∈ T) : ContDiffAt ℝ ∞ (chartTime A₄ i) z := by
  obtain ⟨k, U, ψ, hl, hzU, h⟩ := exists_isLift_index e hz ht
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).comp z
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hzU))).congr_of_eventuallyEq
      (eventually_of_mem (hl.1.mem_nhds hzU) h)

/-- Changes of charts carry the differentials of the time to each other. -/
theorem timeForm_lift {T : Set ℝ} (e : ProductEnd g₄ g T) {i k : A₄.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : A₄.IsLift i k U ψ) {r : Coord 4} (hr : r ∈ U)
    (ht : chartTime A₄ i r ∈ T) :
    timeForm A₄ i r = (jacobian ψ r)ᵀ *ᵥ timeForm A₄ k (ψ r) := by
  have h1 : chartTime A₄ i =ᶠ[𝓝 r] chartTime A₄ k ∘ ψ := by
    filter_upwards [hl.1.mem_nhds hr] with q hq
    rw [Function.comp_apply, chartTime, chartTime, hl.2.2.2.2 q hq]
  have h2 : DifferentiableAt ℝ (chartTime A₄ k) (ψ r) :=
    (contDiffAt_chartTime e (hl.2.2.1 hr) (chartTime_lift hl hr ▸ ht)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  funext μ
  rw [timeForm, h1.fderiv_eq, fderiv_comp r h2 h3, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
    (fderiv ℝ ψ r (EuclideanSpace.single μ 1))]
  simp [map_sum, map_smul, Matrix.mulVec, dotProduct, jacobian, timeForm]

/-- A positive definite matrix of space next to a positive factor of time is positive definite. -/
theorem posDef_productGram_add_single {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) {a : ℝ}
    (ha : 0 < a) : (productGram G + Matrix.single 0 0 (a ^ 2 - 1)).PosDef := by
  have h1 : productGram G + Matrix.single 0 0 (a ^ 2 - 1) =
      (Matrix.diagonal (Fin.cons a 1))ᴴ * productGram G * Matrix.diagonal (Fin.cons a 1) := by
    ext μ ν
    cases μ using Fin.cases <;> cases ν using Fin.cases <;>
      simp [productGram, Matrix.single, sq, (Fin.succ_ne_zero _).symm]
  rw [h1]
  refine (posDef_blockOne hG).conjTranspose_mul_mul_same fun v w h => funext fun μ => ?_
  have h2 := congrFun h μ
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at h2
  refine mul_left_cancel₀ ?_ h2
  cases μ using Fin.cases
  exacts [ha.ne', one_ne_zero]

/-- **The time on an end may be stretched** in a metric. -/
theorem exists_stretched {T T' : Set ℝ} (e : ProductEnd g₄ g T) (hT' : IsClosed T')
    (hTT' : T' ⊆ T) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 < φ t)
    (h1 : ∀ t ∉ T', φ t = 1) :
    ∃ h₄ : BifoldMetric A₄,
      (∀ i, ∀ z ∈ A₄.domain i, (A₄.chart i z).1 ∉ T' → h₄.gram i z = g₄.gram i z) ∧
        ∀ i, ∀ t ∈ T, ∀ x ∈ A.domain i, h₄.gram (e.index i) (timeCons t x) =
          productGram (g.gram i x) + Matrix.single 0 0 (φ t ^ 2 - 1) := by
  let G (i : A₄.Index) (z : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := g₄.gram i z +
    (φ (chartTime A₄ i z) ^ 2 - 1) • Matrix.vecMulVec (timeForm A₄ i z) (timeForm A₄ i z)
  have hG {i : A₄.Index} {z : Coord 4} (h : chartTime A₄ i z ∉ T') : G i z = g₄.gram i z := by
    simp [G, h1 _ h]
  have hlift {i k : A₄.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
      (hl : A₄.IsLift i k U ψ) {r : Coord 4} (hr : r ∈ U) :
      (jacobian ψ r)ᵀ * G k (ψ r) * jacobian ψ r = G i r := by
    have h2 : chartTime A₄ k (ψ r) = chartTime A₄ i r := chartTime_lift hl hr
    by_cases ht : chartTime A₄ i r ∈ T'
    · simp only [G, h2, timeForm_lift e hl hr (hTT' ht), Matrix.mul_add, Matrix.add_mul,
        g₄.gram_lift i k U ψ hl r hr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
        Matrix.vecMulVec_mul, Matrix.mulVec_transpose]
    · rw [hG (h2 ▸ ht), hG ht, g₄.gram_lift i k U ψ hl r hr]
  have hend (i : A.Index) {t : ℝ} (ht : t ∈ T) {x : Coord 3} (hx : x ∈ A.domain i) :
      G (e.index i) (timeCons t x) =
        productGram (g.gram i x) + Matrix.single 0 0 (φ t ^ 2 - 1) := by
    have h2 : timeCons t x ∈ A₄.domain (e.index i) := by
      rw [e.domain_index]
      exact ⟨ht, hx⟩
    simp only [G, e.gram_index i t ht x hx, timeForm_index e h2, chartTime_index e h2]
    rw [← Matrix.single_eq_single_vecMulVec_single, Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  refine ⟨⟨G, fun i μ ν z hz => ?_, fun i z hz => ?_, fun i k U ψ hl r hr => hlift hl hr⟩,
    fun i z _ h => hG h, fun i t ht x hx => hend i ht hx⟩
  · have h2 : ContDiffAt ℝ ∞ (fun x => g₄.gram i x μ ν) z :=
      (g₄.contDiffOn_gram i μ ν).contDiffAt ((A₄.isOpen_domain i).mem_nhds hz)
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases ht : chartTime A₄ i z ∈ T'
    · have h3 := contDiffAt_chartTime e hz (hTT' ht)
      have h4 (μ : Fin 4) : ContDiffAt ℝ ∞ (fun y => timeForm A₄ i y μ) z :=
        (h3.fderiv_right (by simp)).clm_apply contDiffAt_const
      exact h2.add ((((hφ.contDiffAt.comp z h3).pow 2).sub contDiffAt_const).mul
        ((h4 μ).mul (h4 ν)))
    · refine h2.congr_of_eventuallyEq ?_
      have h3 : ContinuousAt (chartTime A₄ i) z :=
        ((A₄.continuousOn_chart i).continuousAt ((A₄.isOpen_domain i).mem_nhds hz)).fst
      filter_upwards [h3.preimage_mem_nhds (hT'.isOpen_compl.mem_nhds ht)] with y hy
      rw [hG hy]
  · by_cases ht : chartTime A₄ i z ∈ T'
    · obtain ⟨k, U, ψ, hl, hzU, h⟩ := exists_isLift_index e hz (hTT' ht)
      have h2 := hl.2.2.1 hzU
      rw [e.domain_index] at h2
      have h3 := hend k h2.1 h2.2
      rw [show timeCons (ψ z 0) (spacePart (ψ z)) = ψ z from joinTime_spaceProj _] at h3
      rw [← hlift hl hzU, h3]
      refine (posDef_productGram_add_single (g.posDef_gram k _ h2.2) (h0 _)
        ).conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2 ?_)
      have h4 := (g₄.posDef_gram i z hz).isUnit
      rw [← g₄.gram_lift i _ U ψ hl z hzU, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at h4
      exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h4)
    · rw [hG ht]
      exact g₄.posDef_gram i z hz

end FurtherProofs.FoamMaps
