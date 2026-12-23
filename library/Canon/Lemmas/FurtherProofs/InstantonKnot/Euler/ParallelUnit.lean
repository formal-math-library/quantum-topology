/-
Sections of imaginary units and connections for which they are parallel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# Parallel sections of imaginary units

A bundle of quaternion algebras which is given by a complex line has a smooth section of imaginary
units.  Each such section is parallel for a connection.  For this connection the imaginary part of
the bundle is the sum of a trivial real line and of a complex line.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsUnitSection F s`: sections of imaginary units.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsParallelUnit F A s`: those which are parallel.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.exists_isUnitSection`: bundles of lines.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsUnitSection.exists_isParallelUnit`: the
  connection.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {s : M → ℍ[ℝ]}

/-- The section `s` is smooth, and its values are imaginary units. -/
structure IsUnitSection (F : QuaternionBundle T) (s : M → ℍ[ℝ]) : Prop where
  isSmooth : F.IsSmooth s
  norm_eq_one (x : M) : ‖s x‖ = 1
  re_eq_zero (x : M) : (s x).re = 0

/-- The section `s` of imaginary units is parallel for the connection `A`. -/
structure IsParallelUnit (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (s : M → ℍ[ℝ]) : Prop extends F.IsUnitSection s where
  covForm_eq_zero (x : M) : F.covForm A s x = 0

/-- The square of an imaginary unit. -/
theorem IsUnitSection.mul_self (h : F.IsUnitSection s) (x : M) : s x * s x = -1 := by
  have h1 := Quaternion.self_mul_star (s x)
  have h2 : star (s x) = -s x := Quaternion.star_eq_neg.2 (h.re_eq_zero x)
  rw [h2, mul_neg, Quaternion.normSq_eq_norm_mul_self, h.norm_eq_one, mul_one] at h1
  rw [← neg_eq_iff_eq_neg, h1]
  rfl

/-- **Bundles of complex lines** have a section of imaginary units. -/
theorem IsOfLine.exists_isUnitSection {m : ℕ} {P : M → Matrix (Fin m) (Fin m) ℂ}
    (h : F.IsOfLine P) : ∃ s, F.IsUnitSection s := by
  obtain ⟨U, -, hU, -, hi, -⟩ := h
  have h1 : ofPair Complex.I 0 * ofPair Complex.I 0 = -1 := by ext <;> simp
  have hs (x : M) : U x (ofPair Complex.I 0) * U x (ofPair Complex.I 0) = -1 := by
    have h2 : U x 1 = 1 := by
      have h3 := hU x 1 1
      rw [mul_one] at h3
      exact (mul_eq_left₀ (by simp)).1 h3.symm
    rw [← hU, h1, map_neg, h2]
  have hn (x : M) : ‖U x (ofPair Complex.I 0)‖ = 1 := by
    have h2 := congrArg norm (hs x)
    rw [norm_mul, norm_neg, norm_one] at h2
    nlinarith [norm_nonneg (U x (ofPair Complex.I 0))]
  refine ⟨_, hi, hn, fun x => Quaternion.sq_eq_neg_normSq.1 ?_⟩
  rw [sq, hs, Quaternion.normSq_eq_norm_mul_self, hn, mul_one, Quaternion.coe_one]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- Half the transform of the zero form by a section of imaginary units is a connection for which
the section is parallel. -/
theorem IsUnitSection.isParallelUnit (h : F.IsUnitSection s) :
    F.IsConnection ((2⁻¹ : ℝ) • F.gaugeTransform s 0) ∧
      F.IsParallelUnit ((2⁻¹ : ℝ) • F.gaugeTransform s 0) s := by
  refine ⟨(isConnection_zero.gaugeTransform ⟨h.isSmooth, h.norm_eq_one⟩).const_smul _, h,
    fun x => ?_⟩
  ext i : 1
  have h1 := h.mul_self x
  have h2 : (s x)⁻¹ = -s x := inv_eq_of_mul_eq_one_right (by rw [mul_neg, h1, neg_neg])
  have h3 : F.deriv i s x * s x + s x * F.deriv i s x = 0 := by
    have h4 := deriv_mul (i := i) (h.isSmooth.isDiffAt x) (h.isSmooth.isDiffAt x)
    rw [← h4, funext h.mul_self, MetricBundle.deriv_neg (isSmooth_one.isDiffAt x), deriv_one,
      neg_zero]
  rw [covForm_apply, Pi.smul_apply, PiLp.smul_apply, gaugeTransform_apply, Pi.zero_apply,
    PiLp.zero_apply, mul_zero, zero_mul, zero_add, h2, Ring.lie_def]
  have h4 : s x * (s x * F.deriv i s x) = -F.deriv i s x := by rw [← mul_assoc, h1, neg_one_mul]
  have h5 : s x * F.deriv i s x * s x = F.deriv i s x := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left h3, mul_neg, h4, neg_neg]
  rw [smul_mul_assoc, mul_smul_comm, neg_mul, neg_mul, mul_neg, h4, h5, neg_neg, ← smul_sub]
  module

/-- **A section of imaginary units is parallel** for a connection. -/
theorem IsUnitSection.exists_isParallelUnit (h : F.IsUnitSection s) :
    ∃ A, F.IsConnection A ∧ F.IsParallelUnit A s :=
  ⟨_, h.isParallelUnit⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
