/-
The segment between the derivatives of the section of a neck at two zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionZero

/-!
# The segment between two derivatives of the section

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_le_of_add_eq_zero`: the derivatives on the
  segment are injective.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {ν : Type*} [Fintype ν]
  {γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ} {σ : ℤˣ}

/-- **The segment between the derivatives of the section at two zeros** is injective, up to the
curvature, after a change of the values by unit quaternions. -/
theorem IsFramedNeck.exists_norm_le_of_add_eq_zero (hN : IsFramedNeck I e pairTwist d d' up low)
    (hs : IsNeckSection he σ up low d d' γ w) : ∃ C, 0 ≤ C ∧ ∀ B, IsNeckPeak he σ up B → ∀ k l,
      ∃ p r : ℍ[ℝ], ‖p‖ = 1 ∧ ‖r‖ = 1 ∧ ∀ κ (hκ : IsLoopProfile κ) a δ t ζ,
        IsConnection I pairTwist a → (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → t ∈ Icc (0 : ℝ) 1 →
          (1 - t) • (p * sectionDeriv he σ low d d' γ w B a k ζ * r) +
            t • sectionDeriv he σ low d d' γ w B a l ζ = 0 →
              (∀ i, ∀ y ∈ (hN.layer he hκ i).region,
                ‖(hN.layer he hκ i).holonomyDeriv B a y‖ ≤ C * δ) ∧ ‖ζ‖ ≤ C * δ := by
  obtain ⟨C₁, hC₁, h₁⟩ := hN.exists_norm_sectionDeriv_sub_le hs
  obtain ⟨C₂, hC₂, h₂⟩ := hN.exists_norm_le_sectionDeriv hs
  refine ⟨C₂ * (1 + C₁), by positivity, fun B hB k l => ?_⟩
  obtain ⟨p, r, hp, hr, h⟩ := h₁ B hB k l
  refine ⟨p, r, hp, hr, fun κ hκ a δ t ζ ha hδ ht h0 => ?_⟩
  have h3 := h a δ ha hδ ζ
  set S := sectionDeriv he σ low d d' γ w B a k ζ
  set S' := sectionDeriv he σ low d d' γ w B a l ζ
  have h4 : p * S * r = -(t • (S' - p * S * r)) := by
    linear_combination (norm := module) h0
  have h5 : ‖S‖ ≤ C₁ * δ := by
    have h6 : ‖p * S * r‖ = ‖S‖ := by rw [norm_mul, norm_mul, hp, hr, one_mul, mul_one]
    rw [← h6, h4, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h3
  have h6 : C₂ * (δ + ‖S‖) ≤ C₂ * (1 + C₁) * δ :=
    (mul_le_mul_of_nonneg_left (add_le_add_right h5 δ) hC₂).trans_eq (by ring)
  obtain ⟨h7, h8⟩ := h₂ κ hκ B a δ hB ha hδ k ζ
  exact ⟨fun i y hy => (h7 i y hy).trans h6, h8.trans h6⟩

end FurtherProofs.PropertyP
