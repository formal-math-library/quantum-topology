/-
Functions on the cylinder over a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GapEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Functions on a cylinder

On the cylinder `ℝ × Y` over a closed three-manifold with a frame the derivatives of a function
together with its part far out bound it in square mean.

## Main results

* `FurtherProofs.MonopoleKnot.frameDeriv_comp_time`: the derivatives of a function of the time.
* `FurtherProofs.MonopoleKnot.exists_integral_sq_le`: the bound.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {e : Fin 3 → (x : Y) → TangentSpace I x}

/-- A smooth function of the time is smooth. -/
theorem contMDiff_comp_time {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × Y => g p.1 :=
  hg.contMDiff.comp contMDiff_fst

/-- The derivatives of a function of the time. -/
theorem frameDeriv_comp_time {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 4) (p : ℝ × Y) :
    frameDeriv (cylinderFrame e) i (fun p => g p.1) p = if i = 0 then deriv g p.1 else 0 := by
  have h := (contMDiff_comp_time (I := I) (Y := Y) hg).mdifferentiableAt (x := p) (by simp)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [frameDeriv_cylinderFrame_zero h, if_pos rfl]
  · rw [frameDeriv_cylinderFrame_succ h, if_neg (Fin.succ_ne_zero i)]
    exact frameDeriv_fun_const e i (g p.1) p.2

/-- A small multiple of the arctangent makes up for a potential which vanishes on a segment. -/
theorem exists_deriv_sub_sq_add_sq_ge {n : ℝ → ℝ} {R : ℝ} (hR : ∀ t, R ≤ |t| → 1 ≤ n t ^ 2) :
    ∃ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ g ∧ 0 < c ∧
      ∀ t, c ≤ deriv g t - g t ^ 2 + n t ^ 2 := by
  set δ : ℝ := 1 / (8 * (1 + R ^ 2)) with hδ
  have hR0 : 0 < 1 + R ^ 2 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (8 * (1 + R ^ 2)) = 1 := by
    rw [hδ]
    field_simp
  refine ⟨fun t => δ * Real.arctan t, 4 * δ ^ 2, contDiff_const.mul Real.contDiff_arctan,
    by positivity, fun t => ?_⟩
  have h1 : deriv (fun t => δ * Real.arctan t) t = δ * (1 / (1 + t ^ 2)) :=
    ((Real.hasDerivAt_arctan t).const_mul δ).deriv
  have h2 : (δ * Real.arctan t) ^ 2 ≤ 4 * δ ^ 2 := by
    have h3 : |Real.arctan t| ≤ 2 := abs_le.2 ⟨by
      linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four], by
      linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
    have h4 : Real.arctan t ^ 2 ≤ 2 ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
    nlinarith [sq_nonneg δ]
  have h5 : 0 < 1 + t ^ 2 := by positivity
  rw [h1]
  rcases le_total R |t| with ht | ht
  · have h6 : 0 ≤ δ * (1 / (1 + t ^ 2)) := by positivity
    have h7 := hR t ht
    have h8 : δ ≤ 1 / 8 := by nlinarith [sq_nonneg R]
    nlinarith
  · have h6 : 8 * δ ≤ 1 / (1 + t ^ 2) := by
      rw [le_div_iff₀ h5]
      have : t ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le t]) ((le_abs_self t).trans ht)
      nlinarith
    nlinarith [sq_nonneg (n t), mul_le_mul_of_nonneg_left h6 hδ0.le]

variable [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [BoundarylessManifold I Y] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

/-- **The derivatives and the part far out bound a function** in square mean. -/
theorem exists_integral_sq_le (he : IsLocalFrameOn I E ∞ e univ) {n : ℝ → ℝ}
    (hn : ContDiff ℝ ∞ n) {R : ℝ} (hR : ∀ t, R ≤ |t| → 1 ≤ n t ^ 2) :
    ∃ K : ℝ, ∀ φ : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ p, φ p ^ 2 ∂frameVolume (cylinderFrame e) ≤ K * ∫ p, ∑ i,
        frameDeriv (cylinderFrame e) i φ p ^ 2 + n p.1 ^ 2 * φ p ^ 2
          ∂frameVolume (cylinderFrame e) := by
  obtain ⟨g, c, hg, hc, hgc⟩ := exists_deriv_sub_sq_add_sq_ge hR
  refine ⟨c⁻¹, fun φ hφ hφc => integral_sq_le_of_forall_le (isLocalFrameOn_cylinderFrame he) 0
    (contMDiff_comp_time hg) (contMDiff_comp_time (hn.pow 2)) hc (fun p => ?_) hφ hφc⟩
  have h : frameDivergence (isLocalFrameOn_cylinderFrame he) 0 p = 0 :=
    frameDivergence_cylinderFrame he 0 p
  rw [frameDeriv_comp_time hg, if_pos rfl, h, zero_mul, add_zero]
  exact hgc p.1

end FurtherProofs.MonopoleKnot
