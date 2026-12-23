/-
The covariant derivative bounds test sections in `L⁴` and `L¹²`, and near a connection with a gap.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FarGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Lengths

/-!
# The covariant derivative and the inequality of Sobolev

In dimension four a bound of test sections by the covariant derivative in `L²` gives one in `L⁴`,
and the same holds for sections with covariant derivative in `L²`.  The constants do not depend on
the connection, since the length of a section changes at most as fast as the covariant derivative.
So connections which are close in `L⁴` to one with a gap have a gap.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.eLpNorm_four_le`: the bound in `L⁴`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.of_near`: connections which are close.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCovariantJet.eLpNorm_twelve_le`: the bound in
  `L¹²` for covariant derivatives in `L⁴`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {φ η : M → ℍ[ℝ]} {ζ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {C S δ : ℝ≥0}

/-- The length of a test section changes at most as fast as its covariant derivative. -/
theorem IsTest.isLengthBound (hφ : F.IsTest φ) (hA : ∀ x i, (A x i).re = 0) :
    IsLengthBound I T.frame φ (F.covForm A φ) where
  contMDiff := hφ.isSmooth.contMDiff_norm_sq
  hasCompactSupport := hφ.hasCompactSupport
  abs_frameDeriv_le i x := by
    rw [← abs_norm (F.covForm A φ x i)]
    exact hφ.isSmooth.abs_frameDeriv_norm_sq_le (g := fun i x => ‖F.covForm A φ x i‖)
      (fun i x => F.abs_inner_deriv_le φ (hA x i)) i x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- **The covariant derivative bounds test sections in `L⁴`.** -/
theorem HasGap.eLpNorm_four_le (h : F.HasGap A C) (hS : IsSobolevPiece I T.frame univ S)
    (hA : ∀ x i, (A x i).re = 0) (hφ : F.IsTest φ) : eLpNorm φ 4 T.volume ≤
      ((S + 1) * (C ^ 2 + 1) : ℝ≥0) * eLpNorm (F.covForm A φ) 2 T.volume := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (((hφ.isLengthBound hA).eLpNorm_four_sq_le
    hS).trans ((mul_le_mul' le_rfl (add_le_add (pow_le_pow_left' (h φ hφ) 2) le_rfl)).trans ?_))
  rw [mul_pow, mul_pow, ← add_one_mul, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  norm_cast
  exact le_self_pow₀ (one_le_mul le_add_self le_add_self) two_ne_zero

namespace IsCovariantJet

/-- **The bound in `L⁴`.** -/
theorem eLpNorm_four_le (hη : F.IsCovariantJet A η ζ) (hS : IsSobolevPiece I T.frame univ S)
    (hA : ∀ x i, (A x i).re = 0) : eLpNorm η 4 T.volume ≤
      (S + 1) * (eLpNorm η 2 T.volume + 3 * eLpNorm ζ 2 T.volume) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hη.exists_seq
  exact eLpNorm_four_le_of_isLengthBound hS (fun k => (hφ k).isLengthBound hA) h1 h2

/-- **The bound in `L¹²`.** -/
theorem eLpNorm_twelve_le (hη : F.IsCovariantJet A η ζ) (hS : IsSobolevPiece I T.frame univ S)
    (hA : ∀ x i, (A x i).re = 0) : eLpNorm η 12 T.volume ≤
      (S + 1) * (eLpNorm η 4 T.volume + 3 * eLpNorm ζ 4 T.volume) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hη.exists_seq
  exact eLpNorm_twelve_le_of_isLengthBound hS (fun k => (hφ k).isLengthBound hA) h1 h2

end IsCovariantJet

variable [T2Space M] [BoundarylessManifold I M]

/-- **Connections which are close in `L⁴` have a gap.** -/
theorem HasGap.of_near (h : F.HasGap A C) (hS : IsSobolevPiece I T.frame univ S)
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K))
    (hB : ∀ K : Set M, IsCompact K → MemLp B ∞ (T.volume.restrict K))
    (hm : AEStronglyMeasurable (B - A) T.volume) (h0 : ∀ x i, (A x i).re = 0)
    (hδ : eLpNorm (B - A) 4 T.volume ≤ δ) (hsmall : 4 * (δ * ((S + 1) * (C ^ 2 + 1))) ≤ 1) :
    F.HasGap B (2 * C) := h.of_eLpNorm_sub_le hA hB fun φ hφ => by
  have h1 : eLpNorm (F.covForm B φ - F.covForm A φ) 2 T.volume ≤
      ENNReal.ofReal 2 * eLpNorm (fun x => ‖(B - A) x‖ * ‖φ x‖) 2 T.volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_covForm_sub_le A B φ x
  have h2 := eLpNorm_mul_le_two (μ := T.volume) hm.enorm (hφ.memLp 4).1.enorm
  rw [eLpNorm_enorm, eLpNorm_enorm] at h2
  have h3 : eLpNorm (fun x => ‖(B - A) x‖ * ‖φ x‖) 2 T.volume =
      eLpNorm (fun x => ‖(B - A) x‖ₑ * ‖φ x‖ₑ) 2 T.volume :=
    eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp)
  rw [h3, ENNReal.ofReal_ofNat] at h1
  refine h1.trans ((mul_le_mul' le_rfl (h2.trans
    (mul_le_mul' hδ (h.eLpNorm_four_le hS h0 hφ)))).trans ?_)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul' (ENNReal.le_inv_iff_mul_le.2 ?_) le_rfl
  have h4 := ENNReal.coe_le_coe.2
    (le_of_eq_of_le (by ring : 2 * δ * ((S + 1) * (C ^ 2 + 1)) * 2 = _) hsmall)
  simpa using h4

end FurtherProofs.InstantonKnot.QuaternionBundle
