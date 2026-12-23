/-
The derivatives of the section of a neck at two zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionDeriv

/-!
# The derivatives of the section at two zeros

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_sectionDeriv_sub_le`: they differ by unit
  quaternions, up to the curvature.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {ν : Type*} [Fintype ν]
  {γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ} {σ : ℤˣ} {B : Fin 3 → N → ℍ[ℝ]}

theorem norm_sub_mul_mul_le {S S' L L' p p' r r' t t' : ℍ[ℝ]} {ε ε' : ℝ} (hp : ‖p‖ = 1)
    (hp' : ‖p'‖ = 1) (hr : ‖r‖ = 1) (hr' : ‖r'‖ = 1) (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1)
    (h : ‖S - p * L * r‖ ≤ ε) (h' : ‖S' - p' * L' * r'‖ ≤ ε) (hL : ‖L' - t * L * t'‖ ≤ ε') :
    ‖S' - (p' * t * p⁻¹) * S * (r⁻¹ * t' * r')‖ ≤ 2 * ε + ε' := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (hr.trans_ne one_ne_zero)
  have h1 : S' - (p' * t * p⁻¹) * S * (r⁻¹ * t' * r') = (S' - p' * L' * r') +
      p' * (L' - t * L * t') * r' - (p' * t * p⁻¹) * (S - p * L * r) * (r⁻¹ * t' * r') := by
    have h2 : (p' * t * p⁻¹) * (p * L * r) * (r⁻¹ * t' * r') = p' * (t * L * t') * r' := by
      simp only [mul_assoc]
      rw [inv_mul_cancel_left₀ hp0, mul_inv_cancel_left₀ hr0]
    rw [mul_sub _ S, sub_mul _ _ (r⁻¹ * t' * r'), h2, mul_sub p', sub_mul _ _ r']
    abel
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul, norm_inv, hp, hp', hr, hr', ht, ht', mul_one, one_mul, inv_one]
  linarith

namespace IsFramedNeck

variable (hN : IsFramedNeck I e pairTwist d d' up low)
include hN

/-- **The derivatives at two zeros** differ by unit quaternions, up to the curvature. -/
theorem exists_norm_sectionDeriv_sub_le [CompactSpace N] (hs : IsNeckSection he σ up low d d' γ w) :
    ∃ C, 0 ≤ C ∧ ∀ B, IsNeckPeak he σ up B → ∀ k l, ∃ p r : ℍ[ℝ], ‖p‖ = 1 ∧ ‖r‖ = 1 ∧
      ∀ a δ, IsConnection I pairTwist a → (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → ∀ ζ,
        ‖sectionDeriv he σ low d d' γ w B a l ζ - p * sectionDeriv he σ low d d' γ w B a k ζ * r‖ ≤
          C * δ := by
  obtain ⟨C₂, hC₂, h₂⟩ := hN.exists_norm_neckCircle_mul_sub_le he σ
  obtain ⟨C₃, hC₃, h₃⟩ := hN.exists_norm_sectionDeriv_sub_zeroTurn_le hs
  refine ⟨2 * C₃ + C₂, by positivity, fun B hB k l => ?_⟩
  obtain ⟨hTn, hJn, hT, hJ, hTJ⟩ := hB.relations hN
  obtain ⟨p, r, hp, hr, hpr⟩ := hB.exists_zeroTurn_eq hN k
  obtain ⟨p', r', hp', hr', hpr'⟩ := hB.exists_zeroTurn_eq hN l
  have key : ∃ t t' : ℍ[ℝ], ‖t‖ = 1 ∧ ‖t'‖ = 1 ∧ ∀ a δ, IsConnection I pairTwist a →
      (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → ∀ ζ,
        ‖wordDeriv (neckTurn he low (pairTwist (d' 2)) B) l.2 (neckHolonomyDeriv he σ up B a 1)
            (neckHolonomyDeriv he σ up B a 0) ζ -
          t * wordDeriv (neckTurn he low (pairTwist (d' 2)) B) k.2 (neckHolonomyDeriv he σ up B a 1)
            (neckHolonomyDeriv he σ up B a 0) ζ * t'‖ ≤ C₂ * δ := by
    have h1 : l.2 = k.2 ∨ l.2 = k.2 + 1 := by
      generalize l.2 = m
      generalize k.2 = n
      decide +revert
    rcases h1 with h1 | h1
    · refine ⟨1, 1, norm_one, norm_one, fun a δ ha hδ ζ => ?_⟩
      rw [h1, one_mul, mul_one, sub_self, norm_zero]
      exact mul_nonneg hC₂ ((norm_nonneg _).trans (hδ 0 0 (up (0, ringPoint))))
    · refine ⟨_, neckCircle he up (pairTwist (d 0)) B * neckTurn he low (pairTwist (d' 2)) B, hTn,
        by rw [norm_mul, hTn, hJn, one_mul], fun a δ ha hδ ζ => ?_⟩
      have hu := fun i => (h₂ B a δ hB ha hδ i).trans_eq (by ring : C₂ * δ = 2 * (C₂ * δ / 2))
      rw [h1]
      exact (norm_wordDeriv_sub_le hT hTn hJ hJn hTJ (hu 1) (hu 0) k.2 ζ).trans_eq (by ring)
  obtain ⟨t, t', ht, ht', key⟩ := key
  refine ⟨p' * t * p⁻¹, r⁻¹ * t' * r', by simp [hp, hp', ht], by simp [hr, hr', ht'],
    fun a δ ha hδ ζ => ?_⟩
  have h4 := h₃ B a δ hB ha hδ k ζ
  have h5 := h₃ B a δ hB ha hδ l ζ
  rw [hpr] at h4
  rw [hpr'] at h5
  exact (norm_sub_mul_mul_le hp hp' hr hr' ht ht' h4 h5 (key a δ ha hδ ζ)).trans_eq (by ring)

end IsFramedNeck

end FurtherProofs.PropertyP
