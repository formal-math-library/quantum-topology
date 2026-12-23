/-
The section of a neck bounds the holonomies of the loops of its slice term.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LoopBound

/-!
# The section and the loops of the slice term

## Main definition

* `FurtherProofs.PropertyP.IsNeckSection`: the paths and weights of the section.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isNeckSection`: there are such paths and weights.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_holonomy_add_one_le_section`: the bound.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x}

/-- Paths and weights whose sum of transports is the section of the neck for the sign `σ`, up to the
curvature of the connection. -/
structure IsNeckSection {ν : Type*} [Fintype ν] (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ)
    (up low : ℝ × ℂ → N) (d d' : Fin 3 → Fin 2 → ℤˣ)
    (γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))) (w : ν → N → ℝ) : Prop where
  isTransportWeight : IsTransportWeight γ w
  exists_norm_sub_le : ∃ C, 0 ≤ C ∧ ∀ A δ, IsConnection I pairTwist A → 0 ≤ δ →
    (∀ i j y, ‖curvature he A i j y‖ ≤ δ) → ∀ r i z, (0, z) ∈ sheetCell →
      ‖transportSum pairTwist γ w A (neckElement d d' r • ![up, low] i (0, z)) -
        translateValue he σ up low d d' A r i (0, z)‖ ≤ C * δ

/-- Every point of the upper sheet has a translate in the unit cell. -/
theorem exists_add_latticeVector_mem_Ico (x : ℝ × ℂ) : ∃ l m n : ℤ,
    (x + latticeVector l m n).1 ∈ Ico (0 : ℝ) 1 ∧ (x + latticeVector l m n).2.re ∈ Ico (0 : ℝ) 1 ∧
      (x + latticeVector l m n).2.im ∈ Ico (0 : ℝ) 1 := by
  have hf : ∀ {r s : ℝ}, s = r - ⌊r⌋ → s ∈ Ico (0 : ℝ) 1 := fun h =>
    h ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact ⟨-⌊x.1⌋, -⌊x.2.re⌋, -⌊x.2.im⌋, hf (r := x.1) (by simp [latticeVector, sub_eq_add_neg]),
    hf (r := x.2.re) (by simp [latticeVector, sub_eq_add_neg]),
    hf (r := x.2.im) (by simp [latticeVector, sub_eq_add_neg])⟩

namespace IsFramedNeck

variable [T2Space N] (hN : IsFramedNeck I e pairTwist d d' up low)
  (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ)

/-- The holonomies of all loops are nearly those at the base point. -/
theorem exists_norm_holonomy_add_one_le : ∃ C, 0 ≤ C ∧ ∀ κ (hκ : IsLoopProfile κ) A δ,
    IsConnection I pairTwist A → 0 ≤ δ → (∀ i j y, ‖curvature he A i j y‖ ≤ δ) →
      ∀ k, ∀ y ∈ (hN.layer he hκ k).region,
      ‖σ • (hN.layer he hκ k).holonomy A y + 1‖ ≤ ‖σ • baseTransport (formPullback he up A)
        ((0, ringPoint) - sheetBasis (loopDirection k)) + 1‖ + C * δ := by
  obtain ⟨C, hC, hpair⟩ := hN.exists_isNeckPair he
  refine ⟨41 * C, by positivity, fun κ hκ A δ hA hδ0 hδ k y hy => ?_⟩
  have h := hpair A δ hA hδ0 hδ
  have hq : ∀ g, pairTwist g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [norm_pairTwist])
  have hconj : ∀ g, ∀ z ∈ (hN.layer he hκ k).region,
      ‖σ • (hN.layer he hκ k).holonomy A (g • z) + 1‖ =
        ‖σ • (hN.layer he hκ k).holonomy A z + 1‖ := fun g z hz => by
    have h1 : σ • (pairTwist g * (hN.layer he hκ k).holonomy A z * (pairTwist g)⁻¹) + 1 =
        pairTwist g * (σ • (hN.layer he hκ k).holonomy A z + 1) * (pairTwist g)⁻¹ := by
      rw [mul_add, add_mul, mul_one, mul_inv_cancel₀ (hq g), mul_smul_comm, smul_mul_assoc]
    rw [(hN.layer he hκ k).holonomy_smul_point hq hA hz, h1, norm_mul, norm_mul, norm_inv,
      norm_pairTwist, inv_one, one_mul, mul_one]
  have hreg : ∀ z ∈ loopPart k, up z ∈ (hN.layer he hκ k).region := fun z hz =>
    ⟨1, z, hz, one_smul _ _⟩
  obtain ⟨g, x, hx, rfl⟩ := hy
  rw [hconj g _ (hreg x hx)]
  obtain ⟨l, m, n, h1, h2, h3⟩ := exists_add_latticeVector_mem_Ico x
  have hs := widePlane_subset (loopPart_subset hx)
  have hx' := add_latticeVector_mem_loopPart hx l m n
  rw [← hconj (d 0 ^ l * (d 1 ^ m * d 2 ^ n)) _ (hreg x hx), ← hN.isSheet_up.apply_add hs]
  generalize x + latticeVector l m n = w at h1 h2 h3 hx'
  have hw : ‖w‖ ≤ 2 := by
    refine max_le (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) ?_
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h2.1, abs_of_nonneg h3.1]
    linarith [h2.2, h3.2]
  have hW : ∀ s : ℝ, w + s • sheetBasis (loopDirection k) ∈ sheet := fun s =>
    widePlane_subset (loopPart_subset (add_mem_loopPart hx' s))
  rw [hN.holonomy_up hx', loopTransport_eq_segmentTransport h.up hW]
  have h4 := hx' 0
  have h5 := hx' 1
  have h6 : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → 1 / 5 < |r - (0 : ℤ)| → 1 / 5 < |r - (1 : ℤ)| →
      r ∈ Ioo (7 / 50 : ℝ) (43 / 50) := fun {r} hr hr0 hr1 => by
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hr.1] at hr0
    rw [Int.cast_one, abs_of_neg (by linarith [hr.2])] at hr1
    exact ⟨by linarith, by linarith⟩
  have key := fun {W : Set (ℝ × ℂ)} {τ : ℝ × ℂ} (hW : IsCoreStrip W) (hwW : w ∈ W) (hw' : w + τ ∈ W)
      (hτ : ‖τ‖ ≤ 1) hV hd =>
    norm_smul_segmentTransport_add_one_le σ h.up h.nonneg h.curvature_up hW hwW hw' (by linarith) hτ
      (V := baseTransport (formPullback he up A) ((0, ringPoint) - τ)) hV hd
  fin_cases k
  · have hw1 : w ∈ coreVertical := h6 h2 h4 h5
    exact (key isCoreStrip_coreVertical hw1 (τ := (0, Complex.I))
      (by simpa [coreVertical] using hw1) (by simp [Prod.norm_def]) h.norm_V
      (h.dist_up_I hw1 (by linarith))).trans_eq (by
        rw [← mul_assoc]
        rfl)
  · have hw1 : w ∈ coreHorizontal := h6 h3 h4 h5
    exact (key isCoreStrip_coreHorizontal hw1 (τ := (0, 1)) (by simpa [coreHorizontal] using hw1)
      (by simp [Prod.norm_def]) h.norm_U (h.dist_up_one hw1 (by linarith))).trans_eq (by
        rw [← mul_assoc]
        rfl)

variable {σ} in
/-- **The section bounds the holonomies** of the loops, at every point of the slice. -/
theorem exists_norm_holonomy_add_one_le_section {ν : Type*} [Fintype ν]
    {γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ}
    (hs : IsNeckSection he σ up low d d' γ w) : ∃ C, 0 ≤ C ∧ ∀ κ (hκ : IsLoopProfile κ) A δ,
      IsConnection I pairTwist A → 0 ≤ δ → (∀ i j y, ‖curvature he A i j y‖ ≤ δ) →
        ∀ y ∈ neckSlice (Fin 2 → ℤˣ) up low, ∀ k,
        ∀ z ∈ (hN.layer he hκ k).region,
          ‖σ • (hN.layer he hκ k).holonomy A z + 1‖ ≤
            C * (δ + ‖transportSum pairTwist γ w A y‖) := by
  obtain ⟨C₁, hC₁, hpair⟩ := hN.exists_isNeckPair he
  obtain ⟨C₂, hC₂, h₂⟩ := hs.exists_norm_sub_le
  obtain ⟨C₃, hC₃, h₃⟩ := hN.exists_norm_holonomy_add_one_le he σ
  refine ⟨8 * (C₂ + 3 * (856 * C₁)) + C₃ + 8, by positivity,
    fun κ hκ A δ hA hδ0 hδ y hy k z hz => ?_⟩
  have h := (hpair A δ hA hδ0 hδ).isNeckTransport
  obtain ⟨g, i, u, hu, rfl⟩ := hN.exists_mem_sliceCore hy
  obtain ⟨r, rfl⟩ := hN.exists_neckElement_eq g
  obtain ⟨a, b, hab⟩ := exists_mem_sheetPiece hu
  have h1 : ‖translateValue he σ up low d d' A r i (0, u)‖ =
      ‖neckValue he σ up low (pairTwist (d' 2)) A i (0, u)‖ := by
    have h4 := dist_turnValue (norm_pairTwist (d 0)) (norm_pairTwist (d' 2)) h.norm_J r
      (neckValue he σ up low (pairTwist (d' 2)) A i (0, u)) 0
    rw [turnValue, turnValue, mul_zero, zero_mul, mul_zero, dist_zero_right, dist_zero_right] at h4
    exact h4
  have h2 := h₂ A δ hA hδ0 hδ r i u ⟨a, b, hab⟩
  have h4 := norm_sub_norm_le (translateValue he σ up low d d' A r i (0, u))
    (transportSum pairTwist γ w A (neckElement d d' r • ![up, low] i (0, u)))
  rw [← norm_neg, neg_sub] at h2
  obtain ⟨hU, hV⟩ := h.norm_smul_add_one_le (σ := σ) ⟨a, b, hab⟩ i
  have h5 := h₃ κ hκ A δ hA hδ0 hδ k z hz
  have h6 : ‖σ • baseTransport (formPullback he up A)
      ((0, ringPoint) - sheetBasis (loopDirection k)) + 1‖ ≤
        8 * (‖neckValue he σ up low (pairTwist (d' 2)) A i (0, u)‖ + 3 * (856 * (C₁ * δ))) := by
    fin_cases k
    exacts [hV, hU]
  have h7 := mul_nonneg (by positivity : 0 ≤ 8 * (C₂ + 3 * (856 * C₁)) + C₃)
    (norm_nonneg (transportSum pairTwist γ w A (neckElement d d' r • ![up, low] i (0, u))))
  nlinarith

omit [T2Space N] in
include hN in
theorem exists_isNeckSection [T2Space N] [SigmaCompactSpace N] : ∃ (ν : Type) (_ : Fintype ν)
    (γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))) (w : ν → N → ℝ),
      IsNeckSection he σ up low d d' γ w := by
  obtain ⟨s, ⟨ν, _, γ, w, hw, hs⟩, C, hC, h⟩ := hN.exists_section he σ
  exact ⟨ν, _, γ, w, hw, C, hC, fun A δ hA hδ0 hδ r i z hz => by
    rw [← hs A hA]
    exact h A δ hA hδ0 hδ r i z hz⟩

end IsFramedNeck

end FurtherProofs.PropertyP
