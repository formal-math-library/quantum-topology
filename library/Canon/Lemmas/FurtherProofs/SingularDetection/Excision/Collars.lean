/-
The collars of the tori about a knot and about its meridian.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.CutLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The collars of the tori about a knot and about its meridian

Two tori in a 3-manifold with coordinates in the circle times an annulus have collars, and so have
the tori about a knot and about its meridian if the annulus is thin.

## Main definitions and results

* `SingularDetection.isCollarPair_of_isSolidChart`: pairs of collars from charts.
* `SingularDetection.thinAnnulus`, `SingularDetection.exists_collarHeight`: thin annuli and collars
  that lie in them.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare
open Set Filter Topology Metric Real
open SingularInstanton (greatDisk)
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace FurtherProofs.SingularDetection

/-- Two disjoint charts over an annulus about the unit circle in which the curve is the positive
half line over `1` give a pair of collars. -/
theorem isCollarPair_of_isSolidChart {X : TwistedLink} {Ψ : Fin 2 → Circle → ℂ → X.Y} {U : Set ℂ}
    (h : ∀ i, IsSolidChart X.orientation (Ψ i) U) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ s, 0 < deriv k s) (hU : ∀ s (b : Circle), (rexp (-k s) : ℂ) * b ∈ U)
    (hinj : ∀ i p q z w, z ∈ U → w ∈ U → Ψ i p z = Ψ i q w → p = q ∧ z = w)
    (hd : ∀ p q z w, z ∈ U → w ∈ U → Ψ 0 p z ≠ Ψ 1 q w)
    (hlink : ∀ i p z, z ∈ U → Ψ i p z ∉ X.link)
    (hcurve : ∀ i p z, z ∈ U → (Ψ i p z ∈ X.curve ↔ p = 1 ∧ 0 ≤ z)) :
    IsCollarPair X {(1, 1)} fun i q => Ψ i q.1.1 (rexp (-k q.2) * q.1.2) := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (h i).isCollar hk hk' hU (hinj i) fun _ => rfl
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩
      exact hlink i _ _ (hU _ _)
    · ext ⟨⟨a, b⟩, s⟩
      rw [mem_preimage, hcurve i _ _ (hU _ _), exp_mul_nonneg_iff, circle_nonneg_iff]
      simp
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    exact hd _ _ _ _ (hU _ _) (hU _ _) h.symm

/-- An annulus about the unit circle, so thin that the circles about the knot and about its meridian
lie in the parts of the plane where the diffeomorphism is a translation. -/
def thinAnnulus (m δ : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ |Real.log ‖z‖| < m / 2 ∧ rexp m - δ ≤ rexp m * ‖z‖ ∧
    rexp (-m) * ‖z‖ ≤ rexp (-m) + δ}

/-- The heights of the collars. -/
theorem exists_collarHeight {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ s, 0 < deriv k s) ∧ k 0 = 0 ∧ (∀ s, |k s| ≤ 1) ∧
      (∀ s, |k s / m| ≤ 1 / 8) ∧ ∀ s (b : Circle), (rexp (-k s) : ℂ) * b ∈ thinAnnulus m δ := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 ∧ |t / m| < 1 / 8 ∧ |t| < m / 2 ∧
      rexp m - δ < rexp m * rexp (-t) ∧ rexp (-m) * rexp (-t) < rexp (-m) + δ := by
    have hc {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (h : f 0 < r) : ∀ᶠ t in 𝓝 0, f t < r :=
      hf.continuousAt.eventually_lt_const h
    have h1 : Continuous fun t : ℝ => rexp m * rexp (-t) := by fun_prop
    exact (hc (by fun_prop) (by simp)).and ((hc (by fun_prop) (by simp)).and
      ((hc (by fun_prop) (by simpa using half_pos hm)).and
        ((h1.continuousAt.eventually_const_lt (by simpa using hδ)).and
          (hc (by fun_prop) (by simpa using hδ)))))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 (s : ℝ) := h2 (y := ε / 2 * arctan s) (by
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (half_pos hε).le]
    have h3 : |arctan s| < π / 2 := abs_lt.2 (arctan_mem_Ioo s)
    calc ε / 2 * |arctan s| < ε / 2 * 2 :=
          mul_lt_mul_of_pos_left (by linarith [pi_le_four]) (half_pos hε)
      _ = ε := div_mul_cancel₀ ε two_ne_zero)
  refine ⟨fun s => ε / 2 * arctan s, contDiff_const.mul contDiff_arctan, fun s => ?_, by simp,
    fun s => (h3 s).1.le, fun s => (h3 s).2.1.le, fun s b => ?_⟩
  · rw [((hasDerivAt_arctan s).const_mul _).deriv]
    positivity
  · obtain ⟨-, -, h4, h5, h6⟩ := h3 s
    have h7 : ‖(rexp (-(ε / 2 * arctan s)) : ℂ) * b‖ = rexp (-(ε / 2 * arctan s)) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    refine ⟨norm_pos_iff.1 (by rw [h7]; exact exp_pos _), ?_, ?_, ?_⟩
    · rwa [h7, Real.log_exp, abs_neg]
    · rw [h7]; exact h5.le
    · rw [h7]; exact h6.le

end FurtherProofs.SingularDetection
