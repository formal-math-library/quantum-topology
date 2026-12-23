/-
The state integral of a triangulation as an integral over the logarithmic shapes.
-/
import Canon.KnotResurgence.StateIntegral
import Canon.Lemmas.Supplements.KnotResurgence.AngleContinuation
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Prefactor

/-!
# The state integral as an integral over the logarithmic shapes

Dimofte and Garoufalidis integrate over the logarithmic shapes `Z` of the tetrahedra, along the
lines at the angles of a strict angle structure.  Where their integral converges, it is the state
integral, up to factors that do not depend on the shapes.

## Main results

* `NeumannZagierDatum.hasStateIntegral_iff`: there the state integral is not only a continuation.
* `NeumannZagierDatum.hasReducedValue_of_hasShapeIntegral`: the integral over the shapes alone.
* `NeumannZagierDatum.hasReducedValue_of_hasStateIntegral`: the integral with the factor in front of
  it that Dimofte and Garoufalidis have.
-/

noncomputable section

open Complex FurtherTheorems.StateIntegral

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}
  {s : ℂ}

/-- The integer parameters in the factor by which the two integrands differ. -/
theorem shapeFactor_eq (hb : b ≠ 0) : shapeFactor D b l m =
    shapeFactor D b 0 0 * exp (-(π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b))) := by
  have h : ∑ j, (m j / b ^ 2 - l j) * (π * I * (1 + b ^ 2)) =
      -(π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [shapeFactor, shapeFactor, gaussianFactor, gaussianFactor, ← exp_add, h]
  simp

/-- **Where the integral over the shapes converges**, the state integral is an integral with the
parameters `l` and `m` itself, and not only the analytic continuation of others. -/
theorem hasStateIntegral_iff {s' : ℂ} (h : HasShapeIntegral D b l m s') :
    D.HasStateIntegral b l m s ↔ FurtherTheorems.StateIntegral.HasStateIntegral D.quadraticMatrix 1
      (fun j => l j + shift D j / 2) (fun j => m j - shift D j / 2) b s := by
  obtain ⟨hb, hB, ⟨θ, ⟨θ'', hθ, hg⟩, hi⟩, -⟩ := h
  have h₁ := (integrable_integrand_iff (p := (θ, θ'')) hb hB hg fun j =>
    ⟨(hθ j).1, by linarith [(hθ j).2]⟩).1 hi
  rw [← Supplements.StateIntegral.isContinued_iff (p := (θ, θ'')) hb hB hg
    (fun j => Supplements.StateIntegral.margin_zero_pos hb (hθ j)) h₁]
  simp only [div_eq_inv_mul (b := (2 : ℂ))]
  exact and_iff_right hB

/-- **The integral over the logarithmic shapes** is the state integral without the factor that the
poles contribute, up to a number that depends only on `b`. -/
theorem hasReducedValue_of_hasShapeIntegral (h : HasShapeIntegral D b l m s) :
    D.HasReducedValue b l m (s / ((2 * π) ^ Fintype.card ι * shapeFactor D b 0 0)) := by
  refine (hasStateIntegral_iff h).2 (cast (congrArg _ ?_) h.hasStateIntegral)
  rw [shapeFactor_eq (Complex.ne_zero_of_re_pos h.1), exp_neg]
  field_simp

/-- **The state integral of Dimofte and Garoufalidis**, with the factor in front of it, is the state
integral without the factor that the poles contribute, up to a number that depends only on `b`. -/
theorem hasReducedValue_of_hasStateIntegral
    (h : FurtherTheorems.NeumannZagierIntegral.HasStateIntegral D b l m s) :
    D.HasReducedValue b l m (s / (FurtherTheorems.NeumannZagierIntegral.prefactor D b *
      ((2 * π) ^ Fintype.card ι * shapeFactor D b 0 0))) := by
  rw [← div_div]
  exact hasReducedValue_of_hasShapeIntegral
    (FurtherTheorems.NeumannZagierIntegral.hasStateIntegral_iff.1 h)

end NeumannZagierDatum

end
