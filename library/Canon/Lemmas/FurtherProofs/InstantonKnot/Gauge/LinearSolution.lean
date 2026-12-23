/-
Linear differential equations with parameters in a manifold.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyTimeOne
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Linear equations with parameters

The solution of `u' = c u` in an algebra is smooth in parameters of the coefficient `c`.

## Main result

* `FurtherProofs.InstantonKnot.contMDiffOn_linearSolution`: the parameters are in a manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- Solutions of linear equations are smooth in parameters of an open set. -/
private theorem contDiffOn_linearSolution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : IsOpen D) {c u : ℝ × E → 𝔸}
    (hc : ContDiffOn ℝ ∞ c (univ ×ˢ D)) (h0 : ∀ z ∈ D, u (0, z) = 1)
    (hu : ∀ t, ∀ z ∈ D, HasDerivAt (fun s => u (s, z)) (c (t, z) * u (t, z)) t) :
    ContDiffOn ℝ ∞ u (univ ×ˢ D) := by
  rintro ⟨t₀, z₀⟩ ⟨-, hz₀⟩
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz₀)
  let χ : ContDiffBump z₀ := ⟨r / 3, 2 * r / 3, by positivity, by linarith⟩
  have hG : ContDiff ℝ ∞ fun p : ℝ × E => χ p.2 • c p := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : dist p.2 z₀ < r
    · exact (χ.contDiff.comp contDiff_snd).contDiffAt.smul (hc.contDiffAt
        ((isOpen_univ.prod hD).mem_nhds ⟨trivial, hrD (Metric.mem_closedBall.2 hp.le)⟩))
    · refine (contDiffAt_const (c := (0 : 𝔸))).congr_of_eventuallyEq ?_
      have ho : IsOpen {q : ℝ × E | 2 * r / 3 < dist q.2 z₀} :=
        isOpen_lt continuous_const (continuous_snd.dist continuous_const)
      filter_upwards [ho.mem_nhds (show 2 * r / 3 < dist p.2 z₀ by linarith [not_lt.1 hp])]
        with q hq
      rw [χ.zero_of_le_dist (le_of_lt hq), zero_smul]
  set B : (E × ℝ) × ℝ → 𝔸 := fun q => q.1.2 • (χ q.1.1 • c (q.1.2 * q.2, q.1.1)) with hB
  have hBs : ContDiff ℝ ∞ B := (contDiff_snd.comp contDiff_fst).smul
    (hG.comp (((contDiff_snd.comp contDiff_fst).mul contDiff_snd).prodMk
      (contDiff_fst.comp contDiff_fst)))
  have hkey : EqOn u (fun p : ℝ × E => LinearTransport.solution B ((p.2, p.1), 1))
      (univ ×ˢ Metric.ball z₀ (r / 3)) := by
    rintro ⟨t, z⟩ ⟨-, hz⟩
    have hzD : z ∈ D := hrD (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall hz))
    have h := LinearTransport.eq_solution hBs (z, t) (u := fun σ => u (t * σ, z))
      (by simpa using h0 z hzD) (fun σ _ => ?_) 1 (right_mem_Icc.2 zero_le_one)
    · simpa using h
    · have hχ : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      have h1 : HasDerivAt (fun σ : ℝ => t * σ) t σ := by simpa using (hasDerivAt_id σ).const_mul t
      have h2 := ((hu (t * σ) z hzD).scomp σ h1).hasDerivWithinAt (s := Icc 0 1)
      simpa [hB, hχ, Function.comp_def] using h2
  have hs : ContDiff ℝ ∞ fun p : ℝ × E => LinearTransport.solution B ((p.2, p.1), 1) :=
    (LinearTransport.contDiff_solution hBs (right_mem_Icc.2 zero_le_one)).comp
      (contDiff_snd.prodMk contDiff_fst)
  exact (hs.contDiffAt.congr_of_eventuallyEq (hkey.eventuallyEq_of_mem
    ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      ⟨trivial, Metric.mem_ball_self (by positivity)⟩))).contDiffWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

private theorem contMDiffOn_linearSolution_aux {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E') {U : Set N} (hU : IsOpen U)
    {c u : ℝ × N → 𝔸}
    (hc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ c (univ ×ˢ U)) (h0 : ∀ y ∈ U, u (0, y) = 1)
    (hu : ∀ t, ∀ y ∈ U, HasDerivAt (fun s => u (s, y)) (c (t, y) * u (t, y)) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ u (univ ×ˢ U) := by
  rintro ⟨t₀, x₀⟩ ⟨-, hx₀⟩
  set φ := extChartAt I x₀
  set D : Set E' := L.symm ⁻¹' (φ.target ∩ φ.symm ⁻¹' U)
  have hD : IsOpen D := ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) hU).preimage L.symm.continuous
  have hm : ContMDiffOn 𝓘(ℝ, ℝ × E') (𝓘(ℝ, ℝ).prod I) ∞
      (fun p => (p.1, φ.symm (L.symm p.2))) (univ ×ˢ D) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
      (L.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffOn fun p hp => hp.2.1)
  have h := contDiffOn_linearSolution (u := fun p => u (p.1, φ.symm (L.symm p.2))) hD
    (contMDiffOn_iff_contDiffOn.1 (hc.comp hm fun p hp => ⟨trivial, hp.2.2⟩))
    (fun z hz => h0 _ hz.2) fun t z hz => hu t _ hz.2
  have hx : x₀ ∈ (chartAt H x₀).source ∩ U := ⟨mem_chart_source H x₀, hx₀⟩
  have hW : IsOpen ((chartAt H x₀).source ∩ U) := (chartAt H x₀).open_source.inter hU
  have hs : ∀ x ∈ (chartAt H x₀).source ∩ U, φ.symm (φ x) = x := fun x hx =>
    φ.left_inv (by rw [extChartAt_source]; exact hx.1)
  have hφ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun p : ℝ × N => φ p.2) (t₀, x₀) :=
    ContMDiffAt.comp (g := φ) (f := Prod.snd) (t₀, x₀) contMDiffAt_extChartAt contMDiffAt_snd
  have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E') ∞ (fun p => (p.1, L (φ p.2))) (t₀, x₀) :=
    contMDiffAt_fst.prodMk_space
      (L.contDiff.contDiffAt.comp_contMDiffAt (f := fun p : ℝ × N => φ p.2) hφ)
  have h1 : (t₀, L (φ x₀)) ∈ (univ : Set ℝ) ×ˢ D := ⟨trivial, by
    show L.symm (L (φ x₀)) ∈ φ.target ∩ φ.symm ⁻¹' U
    rw [L.symm_apply_apply]
    exact ⟨mem_extChartAt_target x₀, by rw [mem_preimage, hs x₀ hx]; exact hx₀⟩⟩
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞
      (fun p : ℝ × N => u (p.1, φ.symm (L.symm (L (φ p.2))))) (t₀, x₀) :=
    ContDiffAt.comp_contMDiffAt (g := fun p : ℝ × E' => u (p.1, φ.symm (L.symm p.2)))
      (f := fun p : ℝ × N => (p.1, L (φ p.2)))
      (h.contDiffAt ((isOpen_univ.prod hD).mem_nhds h1)) hg
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_univ.prod hW).mem_nhds ⟨trivial, hx⟩] with p hp
  rw [L.symm_apply_apply, hs p.2 hp.2]

/-- **Smooth dependence on parameters** in an open set of a manifold. -/
theorem contMDiffOn_linearSolution [FiniteDimensional ℝ E] {U : Set N} (hU : IsOpen U)
    {c u : ℝ × N → 𝔸} (hc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ c (univ ×ˢ U))
    (h0 : ∀ y ∈ U, u (0, y) = 1)
    (hu : ∀ t, ∀ y ∈ U, HasDerivAt (fun s => u (s, y)) (c (t, y) * u (t, y)) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ u (univ ×ˢ U) :=
  contMDiffOn_linearSolution_aux toEuclidean hU hc h0 hu

end FurtherProofs.InstantonKnot
