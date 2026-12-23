/-
The zeros of the section of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionTurn

/-!
# The zeros of the section

For a peak of the slice term the section has eight zeros in the slice at the time zero.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.transportSum_eq_zero_iff`: the zeros.
* `FurtherProofs.PropertyP.IsFramedNeck.injective_neckZero`: they are different.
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

theorem wordZero_mem_sheet (n : Fin 2) : (0, wordZero n) ∈ sheet :=
  segment_wordZero_subset n (right_mem_segment ℝ _ _)

omit [TopologicalSpace N] in
theorem neckZero_mem_neckSlice (k : (Fin 2 × Fin 2) × Fin 2) :
    neckZero d d' up k ∈ neckSlice (Fin 2 → ℤˣ) up low :=
  ⟨_, 0, _, wordZero_mem_sheet k.2, rfl⟩

namespace IsFramedNeck

variable (hN : IsFramedNeck I e pairTwist d d' up low)
include hN

/-- **The zeros of the section** of a peak in the slice. -/
theorem transportSum_eq_zero_iff (hs : IsNeckSection he σ up low d d' γ w)
    (hB : IsNeckPeak he σ up B) {y : N} (hy : y ∈ neckSlice (Fin 2 → ℤˣ) up low) :
    transportSum pairTwist γ w B y = 0 ↔ ∃ k, y = neckZero d d' up k := by
  obtain ⟨C₁, hC₁, hpair⟩ := hN.exists_isNeckPair he
  obtain ⟨C₂, hC₂, h₂⟩ := hs.exists_norm_sub_le
  have h0 : ∀ i j y, ‖curvature he B i j y‖ ≤ 0 := fun i j y => by
    rw [hB.curvature_eq_zero, norm_zero]
  have h := (hpair B 0 hB.isConnection le_rfl h0).isNeckTransport
  rw [mul_zero, mul_zero] at h
  have hval : ∀ r i z, (0, z) ∈ sheetCell → ‖transportSum pairTwist γ w B
      (neckElement d d' r • ![up, low] i (0, z))‖ =
        ‖neckValue he σ up low (pairTwist (d' 2)) B i (0, z)‖ := fun r i z hz => by
    have h1 := h₂ B 0 hB.isConnection le_rfl h0 r i z hz
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
    have h4 := dist_turnValue (norm_pairTwist (d 0)) (norm_pairTwist (d' 2)) h.norm_J r
      (neckValue he σ up low (pairTwist (d' 2)) B i (0, z)) 0
    rw [turnValue, turnValue, mul_zero, zero_mul, mul_zero, dist_zero_right, dist_zero_right] at h4
    rw [h1]
    exact h4
  have hup : ∀ z, (0, z) ∈ sheetCell → ‖neckValue he σ up low (pairTwist (d' 2)) B 0 (0, z)‖ =
      ‖stepWord (-1) (-1) (neckTurn he low (pairTwist (d' 2)) B) z‖ := fun z hz => by
    have h1 : ‖neckValue he σ up low (pairTwist (d' 2)) B 0 (0, z)‖ =
        ‖stepWord (neckHolonomy he σ up B 1) (neckHolonomy he σ up B 0)
          (neckTurn he low (pairTwist (d' 2)) B) z‖ := by
      obtain ⟨-, hJ, -, hJ2, -⟩ := hB.relations hN
      show ‖_ * (_ * signTurn σ (neckTurn he low (pairTwist (d' 2)) B) z)‖ = _
      rw [norm_mul, norm_mul, h.norm_up (sheetCell_subset hz), one_mul, norm_signTurn hJ hJ2,
        mul_one]
      rfl
    rw [h1, hB.neckHolonomy_eq, hB.neckHolonomy_eq]
  constructor
  · intro hy0
    obtain ⟨g, i, u, hu, rfl⟩ := hN.exists_mem_sliceCore hy
    obtain ⟨r, rfl⟩ := hN.exists_neckElement_eq g
    have hu' : (0, u) ∈ sheetCell := exists_mem_sheetPiece hu
    have h1 := hval r i u hu'
    rw [hy0, norm_zero] at h1
    fin_cases i
    · have h2 := hup u hu'
      obtain ⟨n, rfl⟩ := exists_eq_wordZero (hB.relations hN).2.2.2.1
        (norm_eq_zero.1 (h2.symm.trans h1.symm))
      exact ⟨(r, n), rfl⟩
    · have h2 := h.one_le_norm_sheetValue (σ := σ) hu'
      have h3 : ‖neckValue he σ up low (pairTwist (d' 2)) B 1 (0, u)‖ = 0 := h1.symm
      rw [neckValue] at h3
      linarith
  · rintro ⟨k, rfl⟩
    have h1 := hval k.1 0 (wordZero k.2) (wordZero_mem_sheetCell k.2)
    rw [hup _ (wordZero_mem_sheetCell k.2), stepWord_wordZero, norm_zero] at h1
    exact norm_eq_zero.1 h1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [BoundarylessManifold I N] in
/-- The zeros are different. -/
theorem injective_neckZero : Function.Injective (neckZero d d' up) := by
  have hinj : Function.Injective (neckElement d d') :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hN.exists_neckElement_eq, rfl⟩).1
  intro k l h
  have h1 : ((neckElement d d' l.1)⁻¹ * neckElement d d' k.1) • up (0, wordZero k.2) =
      up (0, wordZero l.2) := by
    rw [mul_smul, inv_smul_eq_iff]
    exact h
  obtain ⟨m, n, r, h2⟩ := hN.isSheet_up.exists_eq_add _ _ _ (wordZero_mem_sheet k.2)
    (wordZero_mem_sheet l.2) h1
  have h3 : stepCenter l.2 = stepCenter k.2 + n := by
    simpa [latticeVector, wordZero] using congrArg (fun x : ℝ × ℂ => x.2.re) h2
  have h4 : k.2 = l.2 := by
    generalize k.2 = i at h3
    generalize l.2 = j at h3
    have h5 : ∀ i, stepCenter i ∈ Icc (2 / 5 : ℝ) (3 / 5) := fun i => by
      fin_cases i <;> norm_num [stepCenter]
    have h6 : n = 0 := by
      have h7 : (-1 : ℝ) < n := by linarith [(h5 i).2, (h5 j).1]
      have h8 : (n : ℝ) < 1 := by linarith [(h5 i).1, (h5 j).2]
      have h7' : -1 < n := by exact_mod_cast h7
      have h8' : n < 1 := by exact_mod_cast h8
      omega
    rw [h6, Int.cast_zero, add_zero] at h3
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [stepCenter] at h3
  rw [h4] at h1
  exact Prod.ext (hinj (inv_mul_eq_one.1 (hN.isTwist.eq_one_of_smul_eq _ _ h1)).symm) h4

end IsFramedNeck

end FurtherProofs.PropertyP
