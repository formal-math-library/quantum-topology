/-
The charts along the two spheres at infinity against their defining maps and the bidiscs.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.ChartInverse
import Canon.Lemmas.Lasagna.SphereSquare.Position.Transverse

/-!
# The charts along the spheres at infinity

The two charts cover the two spheres apart from their common point, the spheres are the zero
sections, and a point of one of the charts off a small tube about its sphere is in a large
bidisc of the plain chart.

## Main results

* `Lasagna.SphereSquare.exists_fibreEndChart_eq`, `Lasagna.SphereSquare.exists_sectionEndChart_eq`:
  the covering.
* `Lasagna.SphereSquare.fibreEndChart_mem_plainChart_image`,
  `Lasagna.SphereSquare.sectionEndChart_mem_plainChart_image`: the bidiscs.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Function

noncomputable section

namespace Lasagna.SphereSquare

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A point `(1 : ξ)` is the north pole for `ξ = 0` only. -/
theorem spherePoint_one_left_eq_northPole {ξ : ℂ} : spherePoint (1, ξ) = northPole ↔ ξ = 0 := by
  refine ⟨fun h => by_contra fun hξ => ?_, fun h => by rw [h, spherePoint_one_zero]⟩
  rw [spherePoint_eq_one (z := ((1 : ℂ), ξ)) hξ] at h
  exact spherePoint_one_ne_northPole _ h

/-- The antipode of `(x : 1)` is `(1 : - x̄)`. -/
theorem spherePoint_one_neg_conj (x : ℂ) : spherePoint (1, -conj x) = -spherePoint (x, 1) := by
  rw [← spherePoint_neg_one_conj, ← spherePoint_mul (c := (-1 : ℂ)) (by simp) (1, -conj x)]
  simp

/-- The sphere `{north} × S²` is the zero section of its chart. -/
theorem fibreEndChart_mem_fibreEnd {z : ℂ × ℂ} : fibreEndChart z ∈ fibreEnd ↔ z.1 = 0 :=
  spherePoint_one_left_eq_northPole

/-- The antidiagonal is the zero section of its chart. -/
theorem sectionEndChart_mem_sectionEnd {z : ℂ × ℂ} : sectionEndChart z ∈ sectionEnd ↔ z.2 = 0 := by
  obtain ⟨x, v⟩ := z
  refine ⟨fun h => by_contra fun hv => ?_, fun h => ?_⟩
  · have hr : sectionEndChart (x, v) ∈ range plainChart :=
      ⟨(x, v⁻¹), plainChart_eq_sectionEndChart hv⟩
    rw [range_plainChart] at hr
    exact hr (Or.inr h)
  · obtain rfl : v = 0 := h
    show spherePoint (1 + x * 0, 0 - conj x) = -spherePoint (x, 1)
    rw [mul_zero, add_zero, zero_sub, spherePoint_one_neg_conj]

/-- The chart along `{north} × S²` covers that sphere away from the antidiagonal. -/
theorem exists_fibreEndChart_eq {p : S2 × S2} (hf : p ∈ fibreEnd) (hs : p ∉ sectionEnd) :
    p ∈ range fibreEndChart := by
  have hf' : p.1 = northPole := hf
  have hq : -p.2 ≠ northPole := fun h => hs (by
    show p.2 = -p.1
    rw [hf', ← h, neg_neg])
  obtain ⟨x, hx⟩ := exists_spherePoint_one_eq hq
  refine ⟨(0, -conj x), Prod.ext (spherePoint_one_zero.trans hf'.symm) ?_⟩
  show spherePoint (1, -conj x) = p.2
  rw [spherePoint_one_neg_conj, hx, neg_neg]

/-- The chart along the antidiagonal covers that sphere away from `{north} × S²`. -/
theorem exists_sectionEndChart_eq {p : S2 × S2} (hs : p ∈ sectionEnd) (hf : p ∉ fibreEnd) :
    p ∈ range sectionEndChart := by
  obtain ⟨x, hx⟩ := exists_spherePoint_one_eq (p := p.1) hf
  refine ⟨(x, 0), Prod.ext hx ?_⟩
  show spherePoint (1 + x * 0, 0 - conj x) = p.2
  rw [mul_zero, add_zero, zero_sub, spherePoint_one_neg_conj, hx]
  exact hs.symm

/-- Off a tube about `{north} × S²` a point of the chart is in the bidisc. -/
theorem fibreEndChart_mem_plainChart_image {ξ w : ℂ} {R : ℝ} (hR : 4 * (‖w‖ + 1) < R)
    (hξw : ‖ξ‖ * (‖w‖ + 1) ≤ 1 / 2) (hξ : R⁻¹ ≤ ‖ξ‖) :
    fibreEndChart (ξ, w) ∈ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} := by
  have hR0 : 0 < R := by nlinarith [norm_nonneg w]
  have hξ0 : 0 < ‖ξ‖ := (inv_pos.2 hR0).trans_le hξ
  have hden : 1 / 2 ≤ ‖w * conj ξ + 1‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-(w * conj ξ))
    rw [norm_one, norm_neg, norm_mul, Complex.norm_conj, sub_neg_eq_add,
      add_comm (1 : ℂ)] at h1
    nlinarith
  have hne : w * conj ξ + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨(ξ⁻¹, endHeight ξ w), ⟨?_, ?_⟩,
    plainChart_eq_fibreEndChart (norm_pos_iff.1 hξ0) hne⟩
  · rw [norm_inv]
    exact (inv_le_comm₀ hξ0 hR0).2 hξ
  · rw [endHeight, norm_div, norm_mul, norm_mul, Complex.norm_conj,
      div_le_iff₀ (by positivity)]
    have h3 : ‖ξ - w‖ ≤ ‖w‖ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      nlinarith [norm_nonneg w]
    nlinarith [mul_le_mul_of_nonneg_right h3 hξ0.le,
      mul_le_mul_of_nonneg_left hden (mul_nonneg hR0.le hξ0.le)]

/-- Off a tube about the antidiagonal a point of the chart is in the bidisc. -/
theorem sectionEndChart_mem_plainChart_image {x v : ℂ} {R : ℝ} (hR : 4 * (‖x‖ + 1) < R)
    (hv : R⁻¹ ≤ ‖v‖) :
    sectionEndChart (x, v) ∈ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} := by
  have hR0 : 0 < R := by nlinarith [norm_nonneg x]
  have hv0 : 0 < ‖v‖ := (inv_pos.2 hR0).trans_le hv
  refine ⟨(x, v⁻¹), ⟨?_, ?_⟩, plainChart_eq_sectionEndChart (norm_pos_iff.1 hv0)⟩
  · show ‖x‖ ≤ R
    nlinarith [norm_nonneg x]
  · rw [norm_inv]
    exact (inv_le_comm₀ hv0 hR0).2 hv

/-- In the thin tube about `{north} × S²` no point of the chart is in the bidisc. -/
theorem fibreEndChart_notMem_plainChart_image {ξ w : ℂ} {R : ℝ} (hR : 4 * (‖w‖ + 1) < R)
    (hξ : ‖ξ‖ < R⁻¹) :
    fibreEndChart (ξ, w) ∉ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} := by
  rintro ⟨z, ⟨hz, -⟩, he⟩
  have hR0 : 0 < R := by nlinarith [norm_nonneg w]
  by_cases h0 : ξ = 0
  · have := range_plainChart.subset (mem_range_self z)
    rw [he] at this
    exact this (Or.inl (fibreEndChart_mem_fibreEnd.2 h0))
  · have hne : w * conj ξ + 1 ≠ 0 := by
      intro h
      have h' : ‖w * conj ξ‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one]
      rw [norm_mul, Complex.norm_conj] at h'
      have := mul_le_mul_of_nonneg_left hξ.le (norm_nonneg w)
      rw [h', ← div_eq_mul_inv, le_div_iff₀ hR0] at this
      linarith [norm_nonneg w]
    rw [← plainChart_eq_fibreEndChart h0 hne] at he
    rw [plainChart_injective he, norm_inv, inv_le_comm₀ (norm_pos_iff.2 h0) hR0] at hz
    linarith

/-- In the thin tube about the antidiagonal no point of the chart is in the bidisc. -/
theorem sectionEndChart_notMem_plainChart_image {x v : ℂ} {R : ℝ} (hR : 0 < R) (hv : ‖v‖ < R⁻¹) :
    sectionEndChart (x, v) ∉ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} := by
  rintro ⟨z, ⟨-, hz⟩, he⟩
  by_cases h0 : v = 0
  · have := range_plainChart.subset (mem_range_self z)
    rw [he] at this
    exact this (Or.inr (sectionEndChart_mem_sectionEnd.2 h0))
  · rw [← plainChart_eq_sectionEndChart h0] at he
    rw [plainChart_injective he, norm_inv, inv_le_comm₀ (norm_pos_iff.2 h0) hR] at hz
    linarith

/-- The chart along the antidiagonal with the transverse coordinate first. -/
def sectionEndChartSwap (z : ℂ × ℂ) : S2 × S2 := sectionEndChart (z.2, z.1)

/-- The swapped chart is injective. -/
theorem sectionEndChartSwap_injective : Injective sectionEndChartSwap := fun _ _ h =>
  Prod.swap_injective (sectionEndChart_injective h)

/-- The swapped chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sectionEndChartSwap :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ sectionEndChartSwap := fun z =>
  IsLocalDiffeomorphAt.comp _ _
    ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph z)
    (isLocalDiffeomorph_sectionEndChart _)

/-- Its differential is that of the chart on swapped vectors. -/
theorem tangentMap_sectionEndChartSwap (ξ x a b : ℂ) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) sectionEndChartSwap ⟨(ξ, x), ((a, b) : ℂ × ℂ)⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) sectionEndChart ⟨(x, ξ), ((b, a) : ℂ × ℂ)⟩ := by
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toContinuousLinearMap
  have hd := ((contMDiff_sectionEndChart (x, ξ)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (f := L) ((ξ, x) : ℂ × ℂ) L.hasMFDerivAt
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) (sectionEndChart ∘ L) (ξ, x) (a, b) = _
  rw [hd.mfderiv]
  rfl

end Lasagna.SphereSquare

end
