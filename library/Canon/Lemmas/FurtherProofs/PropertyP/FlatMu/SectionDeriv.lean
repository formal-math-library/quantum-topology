/-
The derivative of the section of a neck bounds the variations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckZeros
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.WordModel

/-!
# The derivative of the section is injective

## Main definition

* `FurtherProofs.PropertyP.sectionDeriv`: the derivative in the connection and along the slice.

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_le_sectionDeriv`: the bound.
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
  {he : IsLocalFrameOn I E ∞ e univ} {σ : ℤˣ} {B a : Fin 3 → N → ℍ[ℝ]}

/-- The holonomies of a peak on the lower sheet and round the circle. -/
theorem IsNeckPeak.relations (hB : IsNeckPeak he σ up B)
    (hN : IsFramedNeck I e pairTwist d d' up low) :
    ‖neckCircle he up (pairTwist (d 0)) B‖ = 1 ∧ ‖neckTurn he low (pairTwist (d' 2)) B‖ = 1 ∧
      neckCircle he up (pairTwist (d 0)) B * neckCircle he up (pairTwist (d 0)) B = -1 ∧
      neckTurn he low (pairTwist (d' 2)) B * neckTurn he low (pairTwist (d' 2)) B = -1 ∧
      neckCircle he up (pairTwist (d 0)) B * neckTurn he low (pairTwist (d' 2)) B =
        -(neckTurn he low (pairTwist (d' 2)) B * neckCircle he up (pairTwist (d 0)) B) := by
  obtain ⟨C, hC, hpair⟩ := hN.exists_isNeckPair he
  have h := (hpair B 0 hB.isConnection le_rfl fun i j y => by
    rw [hB.curvature_eq_zero, norm_zero]).isNeckTransport
  rw [mul_zero, mul_zero] at h
  have h1 := norm_le_zero_iff.1 h.T_J
  have h2 := eq_neg_of_add_eq_zero_left h1
  exact ⟨h.norm_T, h.norm_J, mul_self_eq_neg_one_of_anticommute h.norm_T
    (norm_ne_zero_iff.1 (h.norm_J.trans_ne one_ne_zero)) h2, eq_neg_of_add_eq_zero_left
      (norm_le_zero_iff.1 h.J_J), h2⟩

theorem IsNeckPeak.re_neckHolonomyDeriv (hB : IsNeckPeak he σ up B)
    (hN : IsFramedNeck I e pairTwist d d' up low) (ha : IsConnection I pairTwist a) (k : Fin 2) :
    (neckHolonomyDeriv he σ up B a k).re = 0 := by
  have h1 := (hN.hasDerivAt_neckHolonomy he σ hB.isConnection ha k).norm_sq
  have h2 : ∀ r : ℝ, ‖neckHolonomy he σ up (B + r • a) k‖ ^ 2 = 1 := fun r => by
    have h3 := norm_segmentTransport (hN.isSheet_up.isSheetConnection (he := he) hN.isTwist
      ((hB.isConnection.line ha).isConnection r)).isConnectionOn (segment_sub_sheetBasis_subset k)
    exact (congrArg (· ^ 2) ((norm_units_zsmul _ _).trans h3)).trans (one_pow 2)
  simp only [h2, zero_smul, add_zero, hB.neckHolonomy_eq] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  simpa [Quaternion.inner_def] using h3

/-- The derivative of the section at a zero, in the connection and along the slice. -/
def sectionDeriv (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (low : ℝ × ℂ → N)
    (d d' : Fin 3 → Fin 2 → ℤˣ) (γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint)))
    (w : ν → N → ℝ) (B a : Fin 3 → N → ℍ[ℝ]) (k : (Fin 2 × Fin 2) × Fin 2) (ζ : ℂ) : ℍ[ℝ] :=
  transportSumDeriv pairTwist γ w B a (neckZero d d' up k) +
    zeroTurn he σ up low d d' B k (wordDeriv (neckTurn he low (pairTwist (d' 2)) B) k.2 0 0 ζ)

theorem wordDeriv_add (J u v : ℍ[ℝ]) (n : Fin 2) (ζ : ℂ) :
    wordDeriv J n u v 0 + wordDeriv J n 0 0 ζ = wordDeriv J n u v ζ := by
  fin_cases n
  · simp [wordDeriv]
    noncomm_ring
  · simp [wordDeriv]
    noncomm_ring

/-- The map between the values is the multiplication by unit quaternions. -/
theorem IsNeckPeak.exists_zeroTurn_eq (hB : IsNeckPeak he σ up B)
    (hN : IsFramedNeck I e pairTwist d d' up low) (k : (Fin 2 × Fin 2) × Fin 2) :
    ∃ p r : ℍ[ℝ], ‖p‖ = 1 ∧ ‖r‖ = 1 ∧ ∀ x, zeroTurn he σ up low d d' B k x = p * x * r := by
  obtain ⟨-, hJ, -, hJ2, -⟩ := hB.relations hN
  have hE := norm_segmentTransport (hN.isSheet_up.isSheetConnection (he := he) hN.isTwist
    hB.isConnection).isConnectionOn (segment_wordZero_subset k.2)
  refine ⟨pairTwist (d 0) ^ (k.1.1 : ℕ) * (pairTwist (d' 2) ^ (k.1.2 : ℕ) *
    baseTransport (formPullback he up B) (0, wordZero k.2)),
      signTurn σ (neckTurn he low (pairTwist (d' 2)) B) (wordZero k.2) *
        neckTurn he low (pairTwist (d' 2)) B ^ (k.1.2 : ℕ), ?_, ?_, fun x => ?_⟩
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pairTwist, norm_pairTwist, one_pow, one_pow,
      one_mul, one_mul]
    exact hE
  · rw [norm_mul, norm_signTurn hJ hJ2, norm_pow, hJ, one_pow, mul_one]
  · simp only [zeroTurn, turnValue, mul_assoc]

namespace IsFramedNeck

variable [T2Space N] [CompactSpace N] (hN : IsFramedNeck I e pairTwist d d' up low)

omit [T2Space N] in
include hN in
/-- The derivative of the section in terms of the holonomies at the base point. -/
theorem exists_norm_sectionDeriv_sub_zeroTurn_le (hs : IsNeckSection he σ up low d d' γ w) :
    ∃ C, 0 ≤ C ∧ ∀ B a δ, IsNeckPeak he σ up B → IsConnection I pairTwist a →
      (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → ∀ k ζ,
        ‖sectionDeriv he σ low d d' γ w B a k ζ - zeroTurn he σ up low d d' B k
          (wordDeriv (neckTurn he low (pairTwist (d' 2)) B) k.2 (neckHolonomyDeriv he σ up B a 1)
            (neckHolonomyDeriv he σ up B a 0) ζ)‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := hN.exists_norm_transportSumDeriv_sub_le he hs
  refine ⟨C, hC, fun B a δ hB ha hδ k ζ => (congrArg norm ?_).trans_le (h B a δ hB ha hδ k)⟩
  obtain ⟨p, r, -, -, hpr⟩ := hB.exists_zeroTurn_eq hN k
  rw [sectionDeriv, ← wordDeriv_add (neckTurn he low (pairTwist (d' 2)) B)
    (neckHolonomyDeriv he σ up B a 1) (neckHolonomyDeriv he σ up B a 0) k.2 ζ]
  simp only [hpr, mul_add, add_mul]
  abel

/-- **The derivative of the section bounds** the first variations of the holonomies and the
displacement of the point. -/
theorem exists_norm_le_sectionDeriv (hs : IsNeckSection he σ up low d d' γ w) :
    ∃ C, 0 ≤ C ∧ ∀ κ (hκ : IsLoopProfile κ) B a δ, IsNeckPeak he σ up B →
      IsConnection I pairTwist a → (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → ∀ k ζ,
        (∀ i, ∀ y ∈ (hN.layer he hκ i).region, ‖(hN.layer he hκ i).holonomyDeriv B a y‖ ≤
          C * (δ + ‖sectionDeriv he σ low d d' γ w B a k ζ‖)) ∧
        ‖ζ‖ ≤ C * (δ + ‖sectionDeriv he σ low d d' γ w B a k ζ‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hN.exists_norm_holonomyDeriv_le he σ
  obtain ⟨C₂, hC₂, h₂⟩ := hN.exists_norm_neckCircle_mul_sub_le he σ
  obtain ⟨C₃, hC₃, h₃⟩ := hN.exists_norm_sectionDeriv_sub_zeroTurn_le hs
  refine ⟨C₁ + C₂ + 2 * C₃ + 2, by positivity, fun κ hκ B a δ hB ha hδ k ζ => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 (up (0, ringPoint)))
  obtain ⟨hTn, hJn, hT, hJ, hTJ⟩ := hB.relations hN
  obtain ⟨p, r, hp, hr, hpr⟩ := hB.exists_zeroTurn_eq hN k
  have hu := fun i => (h₂ B a δ hB ha hδ i).trans_eq (by ring : C₂ * δ = 2 * (C₂ * δ / 2))
  obtain ⟨h4, h5, h6⟩ := norm_le_norm_wordDeriv hT hTn hJn hTJ (hu 1) (hu 0)
    (hB.re_neckHolonomyDeriv hN ha 1) (hB.re_neckHolonomyDeriv hN ha 0) k.2 ζ
  have h7 := h₃ B a δ hB ha hδ k ζ
  rw [hpr] at h7
  set S := sectionDeriv he σ low d d' γ w B a k ζ
  set L := wordDeriv (neckTurn he low (pairTwist (d' 2)) B) k.2 (neckHolonomyDeriv he σ up B a 1)
    (neckHolonomyDeriv he σ up B a 0) ζ
  have h8 : ‖L‖ ≤ ‖S‖ + C₃ * δ := by
    have h9 : ‖p * L * r‖ = ‖L‖ := by rw [norm_mul, norm_mul, hp, hr, one_mul, mul_one]
    rw [← h9]
    linarith [norm_sub_norm_le (p * L * r) S, norm_sub_rev S (p * L * r)]
  have h9 : ∀ C, 0 ≤ C → 0 ≤ C * ‖S‖ := fun C hC => mul_nonneg hC (norm_nonneg _)
  have h10 : ∀ i, ‖neckHolonomyDeriv he σ up B a i‖ ≤ 2 * (‖L‖ + C₂ * δ / 2) := fun i => by
    fin_cases i
    exacts [h5, h4]
  refine ⟨fun i y hy => ?_, ?_⟩
  · nlinarith [h₁ κ hκ B a δ hB ha hδ i y hy, h10 i, h9 C₁ hC₁, h9 C₂ hC₂, h9 C₃ hC₃]
  · nlinarith [h9 C₁ hC₁, h9 C₂ hC₂, h9 C₃ hC₃, mul_nonneg hC₁ hδ0, mul_nonneg hC₂ hδ0,
      mul_nonneg hC₃ hδ0, norm_nonneg S]

end IsFramedNeck

end FurtherProofs.PropertyP
