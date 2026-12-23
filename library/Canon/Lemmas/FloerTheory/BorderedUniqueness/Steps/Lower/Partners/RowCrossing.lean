/-
The jump of a function across a curve, read on a segment along a band.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# Segments along a band

In a positive band a segment of constant height that meets the curves once, where a curve given by
band coordinates crosses that height upwards, finds at its right end the value at its left end
less the jump; where the curve crosses downwards, plus the jump.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.sub_eq_of_band_row`: the values at the two ends.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A segment along a band** that meets `C` only in the middle, on a curve through there with
the coordinates `q`: where the height of `q` increases its ends differ by the opposite of the
jump, where it decreases by the jump. -/
theorem sub_eq_of_band_row {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {q : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hq : HasDerivAt q v θ)
    (hcq : ∀ᶠ t in 𝓝 θ, c (Circle.exp t) = G (q t)) (hq2 : |(q θ).2| < 1) {n : ℤ}
    (hn : HasJump f c θ n) (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {r : ℝ}
    (hr : 0 < r) (hoff : ∀ t ∈ Icc (-r) r, t ≠ 0 → G ((q θ).1 + t, (q θ).2) ∉ C) :
    (0 < v.2 → f (G ((q θ).1 + r, (q θ).2)) - f (G ((q θ).1 - r, (q θ).2)) = -n) ∧
      (v.2 < 0 → f (G ((q θ).1 + r, (q θ).2)) - f (G ((q θ).1 - r, (q θ).2)) = n) := by
  set x₀ := G (q θ) with hx₀
  have hθ : c (Circle.exp θ) = x₀ := hcq.self_of_nhds
  set D := fderiv ℝ (fun p => chartAt ℂ x₀ (G p)) (q θ)
  have hD : HasFDerivAt (fun p => chartAt ℂ x₀ (G p)) D (q θ) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ x₀)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hsrc : c (Circle.exp θ) ∈ (chartAt ℂ x₀).source := hθ ▸ mem_chart_source ℂ x₀
  have hvel : coordVelocity c x₀ (Circle.exp θ) = D v := by
    refine (hasDerivAt_coordVelocity hc hsrc).unique ?_
    refine (hD.comp_hasDerivAt θ hq).congr_of_eventuallyEq (hcq.mono fun t ht => ?_)
    simp only [comp_apply, ht]
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ x₀ (G ((q θ).1 + t, (q θ).2))) (D (1, 0)) 0 :=
    hD.comp_hasDerivAt_of_eq (f := fun t : ℝ => ((q θ).1 + t, (q θ).2)) 0
      (((hasDerivAt_id (0 : ℝ)).const_add (q θ).1).prodMk (hasDerivAt_const _ _)) (by simp)
  have him : (conj (coordVelocity c x₀ (Circle.exp θ)) * D (1, 0)).im =
      -v.2 * HS.bandArea G x₀ (q θ) := by
    have e : signedArea (D v) (D (1, 0)) = -v.2 * HS.bandArea G x₀ (q θ) := by
      rw [Isotopy.signedArea_map]
      simp [HS.bandArea, D]
    rw [hvel, ← e]
    simp [signedArea, Complex.mul_im]
    ring
  have ha := hG.bandArea_pos hpos hq2
  obtain ⟨h1, h2⟩ := HS.sub_eq_of_crossing_path hC hf hinj hc hv hn hloc hsrc hr
    (σ := fun t => G ((q θ).1 + t, (q θ).2))
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn (by simp [hθ, hx₀]) hoff hσ
  rw [him] at h1 h2
  simp only [← sub_eq_add_neg] at h1 h2
  exact ⟨fun hv' => h2 (mul_neg_of_neg_of_pos (neg_neg_of_pos hv') ha),
    fun hv' => h1 (mul_pos (neg_pos.2 hv') ha)⟩

end FloerTheory.BorderedUniqueness.Lower

end
