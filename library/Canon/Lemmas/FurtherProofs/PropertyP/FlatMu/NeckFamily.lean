/-
The layers of the slice term of a neck at a peak.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionZero

/-!
# The loops of a neck as a flat family

## Main result

* `FurtherProofs.PropertyP.IsNeckPeak.isFlatFamily`: the layers are a flat family.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [T2Space N] [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {B : Fin 3 → N → ℍ[ℝ]} {σ : ℤˣ} {κ : Fin 2 → ℝ → ℝ → ℝ}

/-- The distance from the sign `-σ`. -/
theorem norm_sub_coe_neg_sign (σ : ℤˣ) (X : ℍ[ℝ]) :
    ‖X - ((-((σ : ℤ) : ℝ) : ℝ) : ℍ[ℝ])‖ = ‖σ • X + 1‖ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · simp [norm_sub_rev, neg_add_eq_sub]

/-- The layers of loops of a neck are a flat family for a peak. -/
theorem IsNeckPeak.isFlatFamily (hB : IsNeckPeak he σ up B)
    (hN : IsFramedNeck I e pairTwist d d' up low) (hκ : IsLoopProfile κ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) :
    IsFlatFamily (hN.layer he hκ) (-((σ : ℤ) : ℝ)) B ε where
  sq_eq_one := by rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  isConnection := hB.isConnection
  curvature_eq_zero := hB.curvature_eq_zero
  speed_eq_one k := rfl
  holonomy_eq k y hy := by
    obtain ⟨C, -, h⟩ := hN.exists_norm_holonomy_add_one_le he σ
    have h1 := h κ hκ B 0 hB.isConnection le_rfl
      (fun i j y => by rw [hB.curvature_eq_zero, norm_zero]) k y hy
    have h2 : σ • baseTransport (formPullback he up B)
        ((0, ringPoint) - sheetBasis (loopDirection k)) = -1 := hB.neckHolonomy_eq k
    rw [h2, neg_add_cancel, norm_zero, mul_zero, add_zero, norm_le_zero_iff] at h1
    have h3 := congrArg (σ • ·) (eq_neg_of_add_eq_zero_left h1)
    simp only [smul_smul, Int.units_mul_self, one_smul] at h3
    rw [h3]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  weight_mem k y := by
    by_cases hy : y ∈ (hN.layer he hκ k).region
    · obtain ⟨g, x, hx, rfl⟩ := hy
      rw [(hN.layer he hκ k).weight_smul, hN.weight_up (widePlane_subset (loopPart_subset hx)),
        neg_mul, ← zsmul_eq_mul, ← Units.smul_def]
      obtain ⟨h1, h2⟩ := h k x.1 (loopPosition k x.2)
      exact ⟨neg_nonneg.2 h2, neg_le.1 h1⟩
    · rw [show (hN.layer he hκ k).weight y = 0 from coordinateWeight_eq_zero hy, mul_zero]
      exact ⟨le_rfl, hε⟩

end FurtherProofs.PropertyP
