/-
Parallel sections along the circles of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer

/-!
# Parallel sections along the circles of a flat tube

A section along a circle of a flat tube, given on the universal cover of the circle, is parallel if
it is the restriction of a parallel section near each point.  After one period it is the conjugate
of its first value by the holonomy.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.turn_mul_holonomy`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- **Parallel sections along a circle** are conjugated by the holonomy. -/
theorem turn_mul_holonomy (hv : v ∈ tubeDomain σ ρ) (hA : F.IsConnection A) {ξ : ℝ → ℍ[ℝ]}
    (hξ : (F.between hA hA).IsParallelAlong (fun s => U.map (v.1 + s, v.2)) ξ) :
    F.turn U.gauge (U.map v) (ξ ℓ) * U.holonomy F A (U.map v) =
      U.holonomy F A (U.map v) * F.turn U.gauge (U.map v) (ξ 0) := by
  have hα := U.isImaginaryPath_alongCurve hv hA
  rw [U.holonomy_map hv]
  set α := F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)
  let q (s : ℝ) : ℍ[ℝ] := F.turn U.gauge (U.map (v.1 + s, v.2)) (ξ s)
  have hq (s : ℝ) : HasDerivAt q (-(α s * q s) + q s * α s) s := by
    obtain ⟨w, hw, hξw⟩ := hξ s
    obtain ⟨O, hO, hOo, hsO⟩ := mem_nhds_iff.1 hw
    obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.toMetricBundle)
      (isClosed_singleton (x := U.map (v.1 + s, v.2))) hOo (singleton_subset_iff.2 hsO)
      fun x hx => (hO hx).1
    have h1 := hfw _ (mem_singleton _)
    have h2 : q =ᶠ[𝓝 s] fun s => F.read U.gauge f (U.map (v.1 + s, v.2)) := by
      filter_upwards [hξw, (U.contMDiff_circle hv).continuous.continuousAt.eventually h1]
        with r hr hr'
      exact congrArg (F.turn U.gauge (U.map (v.1 + r, v.2))) (hr.trans hr'.symm)
    have h3 : F.defect A A f (U.map (v.1 + s, v.2)) = 0 :=
      QuaternionBundle.gradient_between hA hA f ▸ ((hO hsO).congr_of_eventuallyEq h1).2
    refine ((U.hasDerivAt_read hv hf A A s).congr_of_eventuallyEq h2).congr_deriv ?_
    have h4 : F.read U.gauge f (U.map (v.1 + s, v.2)) = q s := h2.self_of_nhds.symm
    rw [MetricBundle.read, h3, map_zero, h4, PiLp.zero_apply, smul_zero, zero_sub]
  have h (s : ℝ) : HasDerivAt
      (fun s => star (PropertyP.transport α s) * q s * PropertyP.transport α s) 0 s := by
    refine (((hα.hasDerivAt_star_transport s).mul (hq s)).mul
      (PropertyP.hasDerivAt_transport hα.continuous s)).congr_deriv ?_
    rw [Pi.mul_apply]
    noncomm_ring
  have h4 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) ℓ 0
  have h5 : U.map (v.1 + ℓ, v.2) = U.map v := by simpa using U.map_add_period hv 1
  rw [PropertyP.transport_zero hα.continuous, star_one, one_mul, mul_one] at h4
  have h6 := congrArg (PropertyP.transport α ℓ * ·) h4
  simp only [← mul_assoc, hα.transport_mul_star, one_mul, q, h5, add_zero] at h6
  exact h6

end FurtherProofs.InstantonKnot.FlatTube
