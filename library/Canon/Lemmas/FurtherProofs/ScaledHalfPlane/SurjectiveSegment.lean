/-
Segments of operators on the half plane with marked points that become onto.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Surjective
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SurjectivePath

/-!
# Segments of operators that become onto

Two operators on the half plane with the same boundary condition that are onto and have a positive
index are joined by operators that are onto: one change of the term of order zero, in a compact part
of the open half plane, suffices for the whole segment between them.

## Main result

* `ScaledHalfPlane.exists_common_change`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C M : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {B₀ B₁ : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The terms of order zero of a segment are bounded together. -/
theorem scale_mul_norm_segment_le (hX : IsMarking X)
    (hM₀ : ∀ z ∈ upperHalf \ X, scale X z * ‖B₀ z‖ ≤ M)
    (hM₁ : ∀ z ∈ upperHalf \ X, scale X z * ‖B₁ z‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ)
    (hz : z ∈ upperHalf \ X) : scale X z * ‖((1 - t) • B₀ + t • B₁) z‖ ≤ M := by
  have hs := (scale_pos hX.1 (z := z) hz.2).le
  calc scale X z * ‖((1 - t) • B₀ + t • B₁) z‖
      ≤ scale X z * ((1 - t) * ‖B₀ z‖ + t * ‖B₁ z‖) := by
        gcongr
        refine (norm_add_le _ _).trans_eq ?_
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.1,
          Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    _ = (1 - t) * (scale X z * ‖B₀ z‖) + t * (scale X z * ‖B₁ z‖) := by ring
    _ ≤ (1 - t) * M + t * M := add_le_add
      (mul_le_mul_of_nonneg_left (hM₀ z hz) (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left (hM₁ z hz) ht.1)
    _ = M := by ring

/-- The operators of a segment. -/
theorem operator_add_smul_sub (hX : IsMarking X) (hB₀ : ContinuousOn B₀ (upperHalf \ X))
    (hB₁ : ContinuousOn B₁ (upperHalf \ X)) (hM₀ : ∀ z ∈ upperHalf \ X, scale X z * ‖B₀ z‖ ≤ M)
    (hM₁ : ∀ z ∈ upperHalf \ X, scale X z * ‖B₁ z‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    operator X w F B₀ + t • (operator X w F B₁ - operator X w F B₀) =
      operator X w F ((1 - t) • B₀ + t • B₁) := by
  have hB : ContinuousOn ((1 - t) • B₀ + t • B₁) (upperHalf \ X) :=
    (hB₀.const_smul (1 - t)).add (hB₁.const_smul t)
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [coeFn_operator (isBoundedField_symbol hX hB
      (scale_mul_norm_segment_le hX hM₀ hM₁ ht)) ξ,
    coeFn_operator (isBoundedField_symbol hX hB₀ hM₀) ξ,
    coeFn_operator (isBoundedField_symbol hX hB₁ hM₁) ξ,
    Lp.coeFn_add (operator X w F B₀ ξ) (t • (operator X w F B₁ ξ - operator X w F B₀ ξ)),
    Lp.coeFn_smul t (operator X w F B₁ ξ - operator X w F B₀ ξ),
    Lp.coeFn_sub (operator X w F B₁ ξ) (operator X w F B₀ ξ)] with z e e0 e1 e2 e3 e4
  rw [add_apply, smul_apply, sub_apply, e, e2, Pi.add_apply, e3, Pi.smul_apply, e4, Pi.sub_apply,
    e0, e1]
  simp only [symbol_apply, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply]
  module

/-- An operator changed by a multiple of a term of order zero with compact support. -/
theorem operator_add_smul (hX : IsMarking X) (hB₀ : ContinuousOn B₀ (upperHalf \ X))
    (hM : ∀ z ∈ upperHalf \ X, scale X z * ‖B₀ z‖ ≤ M) {b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hb : Continuous b) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im})
    (h0 : ∀ z ∉ K, b z = 0) {P : sections X w F →L[ℝ] Lp (Fin d → ℂ) 4 (area X w)}
    (hP : ∀ ξ, P ξ =ᵐ[area X w] fun z => scale X z • b z (ξ.1 z).1) (t : ℝ) :
    operator X w F B₀ + t • P = operator X w F (B₀ + t • b) := by
  have hbt : Continuous (t • b) := hb.const_smul t
  refine operator_add hX hB₀ hM hbt hK hKi (fun z hz => ?_) fun ξ => ?_
  · rw [Pi.smul_apply, h0 z hz]
    exact ContinuousLinearMap.ext fun _ => smul_zero t
  · filter_upwards [Lp.coeFn_smul t (P ξ), hP ξ] with z h1 h2
    rw [smul_apply, h1, Pi.smul_apply, h2, smul_comm]
    rfl

/-- **One change for a segment of operators.** -/
theorem exists_common_change (hX : IsMarking X) (hw : IsWeight X C w)
    (hB₀ : ContDiffOn ℝ ∞ B₀ (upperHalf \ X)) (hB₁ : ContDiffOn ℝ ∞ B₁ (upperHalf \ X))
    (hM₀ : ∀ z ∈ upperHalf \ X, scale X z * ‖B₀ z‖ ≤ M)
    (hM₁ : ∀ z ∈ upperHalf \ X, scale X z * ‖B₁ z‖ ≤ M)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContDiff ℝ ∞ b →
      HasCompactSupport b → tsupport b ⊆ {z | 0 < z.im} →
        (operator X w F ((1 - t) • B₀ + t • B₁ + b)).IsFredholm ∧
          1 ≤ (operator X w F ((1 - t) • B₀ + t • B₁ + b)).toLinearMap.index)
    (h0 : Function.Surjective (operator X w F B₀)) (h1 : Function.Surjective (operator X w F B₁)) :
    ∃ b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ {z | 0 < z.im} ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        Function.Surjective (operator X w F ((1 - t) • B₀ + t • B₁ + b)) ∧
        Function.Surjective (operator X w F (B₀ + t • b)) ∧
        Function.Surjective (operator X w F (B₁ + t • b)) := by
  have : CompleteSpace (sections X w F) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hBt (t : ℝ) : ContDiffOn ℝ ∞ ((1 - t) • B₀ + t • B₁) (upperHalf \ X) := by
    have h := (hB₀.const_smul (1 - t)).add (hB₁.const_smul t)
    exact h
  have hMt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) := scale_mul_norm_segment_le hX hM₀ hM₁ ht
  set D := operator X w F B₀
  set N := operator X w F B₁ - D with hN
  have hseg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      D + t • N = operator X w F ((1 - t) • B₀ + t • B₁) :=
    operator_add_smul_sub hX hB₀.continuousOn hB₁.continuousOn hM₀ hM₁ ht
  have hts {b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {K : Set ℂ} (hK : IsCompact K)
      (hb0 : ∀ z ∉ K, b z = 0) : tsupport b ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h => hz (hb0 z h)) hK.isClosed
  have hF' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P ∈ terms X w F, (D + t • N + P).IsFredholm ∧
      1 ≤ (D + t • N + P).toLinearMap.index := by
    rintro t ht P ⟨b, hb, ⟨K, hK, hKi, hb0⟩, hP⟩
    rw [hseg ht, operator_add hX (hBt t).continuousOn (hMt ht) hb.continuous hK hKi hb0 hP]
    exact hF t ht b hb (hK.of_isClosed_subset (isClosed_tsupport b) (hts hK hb0))
      ((hts hK hb0).trans hKi)
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P ∈ terms X w F, ∀ k, (D + t • N + P) k = 0 → k ≠ 0 →
      ∀ ℓ : Lp (Fin d → ℂ) 4 (area X w) →L[ℝ] ℝ, ℓ ≠ 0 → (∀ x, ℓ ((D + t • N + P) x) = 0) →
        ∃ Q ∈ terms X w F, ℓ (Q k) ≠ 0 := by
    rintro t ht P ⟨b, hb, ⟨K, hK, hKi, hb0⟩, hP⟩ k hk hk0 ℓ hℓ0 hℓ
    rw [hseg ht, operator_add hX (hBt t).continuousOn (hMt ht) hb.continuous hK hKi hb0 hP]
      at hk hℓ
    obtain ⟨M', hM'⟩ := exists_scale_mul_norm_add_le hX (hMt ht) hb.continuous hK hKi hb0
    exact exists_mem_terms_ne_zero hX hw ((hBt t).add hb.contDiffOn) hM' hk hk0 hℓ0 hℓ
  have h1' : Function.Surjective (D + N) := by rwa [hN, add_sub_cancel]
  obtain ⟨P, ⟨b, hb, ⟨K, hK, hKi, hb0⟩, hP⟩, hs⟩ := exists_common_add _ hF' hL h0 h1'
  refine ⟨b, hb, hK.of_isClosed_subset (isClosed_tsupport b) (hts hK hb0),
    (hts hK hb0).trans hKi, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [← operator_add hX (hBt t).continuousOn (hMt ht) hb.continuous hK hKi hb0 hP, ← hseg ht]
    exact (hs t ht).1
  · rw [← operator_add_smul hX hB₀.continuousOn hM₀ hb.continuous hK hKi hb0 hP]
    exact (hs t ht).2.1
  · rw [← operator_add_smul hX hB₁.continuousOn hM₁ hb.continuous hK hKi hb0 hP,
      ← add_sub_cancel D (operator X w F B₁)]
    exact (hs t ht).2.2

end ScaledHalfPlane

end
