/-
The boundary terms of the domain of a class of Whitney disks as integrals along arcs of the curves.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edges

/-!
# The boundary terms of the domain of a class

The domain of a class of disks jumps across a curve as often as an arc of the curve passes.  So
its boundary terms are integrals along arcs.

## Main results

* `FurtherProofs.TautFoliation.integral_crossCount_mul`: the integral over the circle of a
  function, weighted by the passages of an arc, is the integral over the arc.
* `FurtherProofs.TautFoliation.edgeIntegral_eq_arcIntegral`
-/

open MeasureTheory Set Filter Topology Manifold FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The passages have period `2π`. -/
theorem crossCount_periodic (s t : ℝ) :
    Function.Periodic (fun θ => crossCount θ s t) (2 * π) := fun θ => by
  have h : ∀ r : ℝ, (r - (θ + 2 * π)) / (2 * π) = (r - θ) / (2 * π) - 1 := fun r => by
    field_simp
    ring
  simp only [crossCount, h, Int.floor_sub_one]
  ring

/-- The integral over one turn of a periodic function, weighted by the passages of an arc, is the
integral over the arc. -/
theorem integral_crossCount_mul {V : ℝ → ℝ} (hV : Continuous V)
    (hp : Function.Periodic V (2 * π)) (s t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, (crossCount θ s t : ℝ) * V θ = ∫ θ in s..t, V θ := by
  set m : ℤ := ⌊(t - s) / (2 * π)⌋ with hm
  set u : ℝ := t - s - m * (2 * π) with hu
  have hπ := Real.two_pi_pos
  have hu0 : 0 ≤ u := by
    have := (le_div_iff₀ hπ).1 (Int.floor_le ((t - s) / (2 * π)))
    rw [hu]
    linarith
  have hu1 : u < 2 * π := by
    have := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((t - s) / (2 * π)))
    rw [hu]
    linarith
  have hint : ∀ x y : ℝ, IntervalIntegrable V volume x y := hV.intervalIntegrable
  have h1 : ∫ θ in (0 : ℝ)..2 * π, (crossCount θ s t : ℝ) * V θ =
      ∫ θ in s..s + 2 * π, (crossCount θ s t : ℝ) * V θ := by
    have h : Function.Periodic (fun θ => (crossCount θ s t : ℝ) * V θ) (2 * π) := fun θ => by
      have h' : crossCount (θ + 2 * π) s t = crossCount θ s t := crossCount_periodic s t θ
      simp only [h', hp θ]
    have := h.intervalIntegral_add_eq 0 s
    rwa [zero_add] at this
  have hs : ∀ θ ∈ Ioc s (s + 2 * π), ⌊(s - θ) / (2 * π)⌋ = -1 := fun θ hθ => by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ hπ]
      linarith [hθ.2]
    · rw [div_lt_iff₀ hπ]
      linarith [hθ.1]
  have h2 : EqOn (fun θ => ((m : ℝ) + 1) * V θ) (fun θ => (crossCount θ s t : ℝ) * V θ)
      (uIoc s (s + u)) := fun θ hθ => by
    rw [uIoc_of_le (by linarith)] at hθ
    have ht : ⌊(t - θ) / (2 * π)⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      constructor <;> nlinarith [hθ.1, hθ.2]
    simp only [crossCount, ht, hs θ ⟨hθ.1, hθ.2.trans (by linarith)⟩]
    push_cast
    ring
  have h3 : EqOn (fun θ => (m : ℝ) * V θ) (fun θ => (crossCount θ s t : ℝ) * V θ)
      (uIoc (s + u) (s + 2 * π)) := fun θ hθ => by
    rw [uIoc_of_le (by linarith)] at hθ
    have ht : ⌊(t - θ) / (2 * π)⌋ = m - 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      push_cast
      constructor <;> nlinarith [hθ.1, hθ.2]
    simp only [crossCount, ht, hs θ ⟨by linarith [hθ.1], hθ.2⟩]
    push_cast
    ring
  have h4 : t = s + u + m • (2 * π) := by
    rw [zsmul_eq_mul, hu]
    ring
  have h5 := hp.intervalIntegral_add_zsmul_eq m (s + u) hint
  rw [← h4, hp.intervalIntegral_add_eq (s + u) s, zsmul_eq_mul] at h5
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (((hint s (s + u)).const_mul _).congr h2) (((hint (s + u) (s + 2 * π)).const_mul _).congr h3),
    ← intervalIntegral.integral_congr_ae (Eventually.of_forall h2),
    ← intervalIntegral.integral_congr_ae (Eventually.of_forall h3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hint s (s + u)) (hint (s + u) t), h5,
    ← intervalIntegral.integral_add_adjacent_intervals (hint s (s + u)) (hint (s + u) (s + 2 * π))]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The boundary terms of a function that, off finitely many points, jumps across a curve as often
as an arc passes. -/
theorem edgeIntegral_eq_arcIntegral {c : Circle → S} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {N : Set S}
    (hN : (range c ∩ N).Finite) {f : S → ℤ} {s t : ℝ}
    (h : ∀ θ, c (Circle.exp θ) ∉ N → HasJump f c θ (crossCount θ s t))
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    edgeIntegral f c η = arcIntegral c η s t := by
  rw [arcIntegral,
    ← integral_crossCount_mul (continuous_velocity hc hη) (periodic_velocity c η) s t]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((countable_angles hinj hN).measure_zero volume)] with θ hθ _
  rw [arcJump_eq (h θ fun hj => hθ ⟨⟨_, rfl⟩, hj⟩)]

end FurtherProofs.TautFoliation
