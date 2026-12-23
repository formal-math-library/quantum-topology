import Canon.Published2.HigherTangle.Extremum
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The extrema of a turn

In the proofs on the general tangle hypothesis `TangleGeneral.DimensionOne.extremum` is a family of
framed curves that turn once. They are the elementary minima and maxima of
`Published2.HigherTangle.IsExtremum`.

## Main result

* `Published2.Links.TangleExtremum.isExtremum_extremum`
-/

open Set HigherBord HigherTangle TangleGeneral.DimensionOne TangleGeneral.Generation
open scoped ContDiff Real

namespace Published2.Links.TangleExtremum

/-- The line is a smooth parameter of every bounded interval with the middle `0`. -/
theorem exists_parameter {a : ℝ} (ha : 0 < a) : ∃ θ θ' : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ StrictMono θ ∧
    θ 0 = 0 ∧ range θ = Ioo (-a) a ∧ ∀ u, HasDerivAt θ (θ' u) u ∧ θ' u ≠ 0 := by
  have hc : 0 < a / (π / 2) := by positivity
  refine ⟨fun u => a / (π / 2) * Real.arctan u, _, contDiff_const.mul Real.contDiff_arctan,
    Real.arctan_strictMono.const_mul hc, by simp, ?_,
    fun u => ⟨(Real.hasDerivAt_arctan u).const_mul _, by positivity⟩⟩
  rw [show (fun u => a / (π / 2) * Real.arctan u) = (a / (π / 2) * ·) ∘ Real.arctan from rfl,
    range_comp, Real.range_arctan, image_mul_left_Ioo hc]
  congr 1 <;> field_simp

variable {k l : ℕ} (M : Member k l) (up : Bool) (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1)

/-- The points of the extremum over `s` are those of its curve with heights in the box. -/
theorem mem_fibre_extremum_iff (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) :
    v ∈ fibre (extremum M up h).M s ↔
      ∃ τ ∈ Ioo (-(√3 / 2)) (√3 / 2), boxVector ((extremumCurve M up).path (τ, s.1)) = v := by
  have hbox (w : Fin (k + 1) → ℝ) :
      (w, s) ∈ boxFamily (fun _ : Fin (k + 1) => standardIntervals 1 l) ↔ ∀ i, |w i| < 3 := by
    refine forall_congr' fun i => ?_
    rw [abs_lt]
    norm_num [standardIntervals]
  have ha (τ : ℝ) : τ ∈ Ioo (-(√3 / 2)) (√3 / 2) ↔ 4 * τ ^ 2 < 3 := by
    rw [mem_Ioo, ← abs_lt, lt_div_iff₀ two_pos, Real.lt_sqrt (by positivity), mul_pow, sq_abs]
    constructor <;> intro h <;> linarith
  have hlast (τ : ℝ) : |(extremumCurve M up).path (τ, s.1) (Fin.last k)| = 4 * τ ^ 2 := by
    rw [extremumCurve_path_last, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * τ ^ 2)]
    cases up <;> simp [signOf]
  refine (extremumCurve M up).mem_carrier_iff.trans ⟨?_, ?_⟩
  · rintro ⟨hb, τ, hτ⟩
    have hτ : (fun i => v (Sum.inr i)) = (extremumCurve M up).path (τ, s.1) := hτ
    refine ⟨τ, (ha τ).2 ?_, hτ ▸ boxVector_eq v⟩
    rw [← hlast, ← hτ]
    exact (hbox _).1 hb _
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨(hbox _).2 fun i => ?_, τ, rfl⟩
    change |(extremumCurve M up).path (τ, s.1) i| < 3
    cases i using Fin.lastCases with
    | cast i =>
      rw [extremumCurve_path_castSucc, abs_mul]
      have := mul_le_mul (abs_bend_le τ) (h s i) (abs_nonneg _) (by norm_num)
      linarith
    | last => exact (hlast τ).trans_lt ((ha τ).1 hτ)

/-- **The extrema of a turn are elementary minima**, for `up = true`, **or maxima**. -/
theorem isExtremum_extremum :
    HigherTangle.IsExtremum (if up then 1 else -1) (extremum M up h) := by
  intro s
  obtain ⟨θ, θ', hθ, hm, h0, hr, hd⟩ := exists_parameter (a := √3 / 2) (by positivity)
  have hcont : Continuous fun τ : ℝ => boxVector ((extremumCurve M up).path (τ, s.1)) :=
    (boxVectorL k).continuous.comp ((extremumCurve M up).smooth_path.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hinv : Continuous fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) =>
      (extremumCurve M up).coord (fun i => v (Sum.inr i), s.1) :=
    (extremumCurve M up).continuous_coord.comp (by fun_prop)
  have hheight (u : ℝ) : (((if up then 1 else -1 : ℤˣ) : ℤ) : ℝ) *
      boxVector ((extremumCurve M up).path (θ u, s.1)) (Sum.inr (Fin.last k)) = 4 * θ u ^ 2 := by
    rw [boxVector_inr, extremumCurve_path_last]
    cases up <;> simp [signOf]
  refine ⟨fun u => boxVector ((extremumCurve M up).path (θ u, s.1)), ?_, ?_, fun u => ?_, ?_,
    0, fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
  · exact (boxVectorL k).contDiff.comp ((extremumCurve M up).smooth_path.comp
      (hθ.prodMk contDiff_const))
  · have hl : Function.LeftInverse (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) =>
        (extremumCurve M up).coord (fun i => v (Sum.inr i), s.1))
        fun τ => boxVector ((extremumCurve M up).path (τ, s.1)) :=
      fun τ => (extremumCurve M up).coord_path τ s
    exact (hl.isEmbedding hinv hcont).comp
      (hm.isEmbedding_of_ordConnected (hr ▸ ordConnected_Ioo))
  · have h₁ := ((extremumCurve M up).smooth_path.differentiable (by simp)
      (θ u, s.1)).hasFDerivAt.comp_hasDerivAt u ((hd u).1.prodMk (hasDerivAt_const u s.1))
    have h₂ : HasDerivAt (fun u => boxVector ((extremumCurve M up).path (θ u, s.1))) _ u :=
      (boxVectorL k).hasFDerivAt.comp_hasDerivAt u h₁
    rw [h₂.deriv, show ((θ' u, 0) : ℝ × (Fin (l + 1) → ℝ)) = θ' u • (1, 0) by simp, map_smul,
      map_smul, (extremumCurve M up).fderiv_path, ← (extremumCurve M up).line_zero]
    exact smul_ne_zero (hd u).2 ((extremumCurve M up).boxVector_line_ne_zero _)
  · ext v
    rw [mem_fibre_extremum_iff, ← hr, exists_range_iff]
    rfl
  · have h₁ := hm huv
    have h₂ := hm.monotone hv
    rw [h0] at h₂
    simp only [hheight]
    nlinarith
  · have h₁ := hm huv
    have h₂ := hm.monotone hu
    rw [h0] at h₂
    simp only [hheight]
    nlinarith

end Published2.Links.TangleExtremum
