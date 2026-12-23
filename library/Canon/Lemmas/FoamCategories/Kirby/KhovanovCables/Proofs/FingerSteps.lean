/-
The birth and the closing of a thin finger.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ClosingFinger
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerBirth
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerSaddle
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthPieces

/-!
# The birth and the closing of a thin finger

A thin finger is born as a round circle over a flat spot of the link, and it closes up there by a
saddle.

## Main results

* `FoamCat.KirbyColour.IsThin.exists_isBirthStep`, `FoamCat.KirbyColour.IsThin.exists_isSaddleStep`.
-/

open scoped Manifold ContDiff Topology
open Diagram Set Filter
open KhRTwo (mirrorRecord)
open Lasagna.GlTwo
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

noncomputable section

namespace FoamCat.KirbyColour

theorem restProfile_lt_half {t : ℝ} (ht : t < 1 / 2) : restProfile t < 1 / 2 := by
  rw [restProfile_eq_of_le (by linarith)]
  rcases le_total t 0 with h | h
  · linarith [mul_nonpos_of_nonpos_of_nonneg h (Knot.smoothStep_nonneg (1 / 8) (1 / 4) t)]
  · linarith [mul_le_of_le_one_right h (Knot.smoothStep_le_one (1 / 8) (1 / 4) t)]

theorem half_lt_restProfile {t : ℝ} (ht : 1 / 2 < t) : 1 / 2 < restProfile t := by
  have h := restProfile_lt_half (show 1 - t < 1 / 2 by linarith)
  rw [restProfile_one_sub] at h
  linarith

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ} {i : Fin n}
  {y : Parallel m → ℝ} {ε r : ℝ} {T : Knot.Tube L} {w : EuclideanSpace ℝ (Fin 3)} {θ₀ d : ℝ}

namespace IsThin

variable (h : IsThin ε r i y) (hy : ArePlaces y) (hT : T.IsRibbon ε)
include h hT

omit hT in
theorem lt_abs_arctan (l : Fin (m i)) : 3 / 2 * r < |Real.arctan (y ⟨i, l⟩)| := by
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs]
  nlinarith [h.apart l, h.pos]

/-- **The finger is born as a circle.** -/
theorem exists_isBirthStep (hf : IsFlatSpot T i w (θ₀ + 2 * (2 * ε * r)) d) (hd : d ≤ 1 / 2)
    (hd' : 3 / 2 * (ε * r) ≤ d) {X Y : DrawnLink} {B : Knot.LinkCobordism X.link Y.link}
    (hB : (h.family hy T θ₀).IsPathCobordism (timePath 0 (1 / 3)) (L := ⟨_, X.link⟩)
      (M := ⟨_, Y.link⟩) B) : ∃ s, s.kind = .birth ∧
        Knot.IsBirthStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism B) s := by
  have hr := h.pos
  have hε := h.width_pos
  have hεr := mul_pos hε hr
  have hv : ∀ t θ, fingerHeight ε r θ₀ ((timePath 0 (1 / 3) t).2, θ) =
      r ^ 2 * (2 * restProfile (restProfile t) - 1) -
        angleSquare (θ - θ₀ - 2 * (2 * ε * r)) / ε ^ 2 := fun t θ => by
    have h1 := restProfile_mem_Icc t
    simp only [fingerHeight, timePath]
    rw [growth_of_le (by linarith [h1.2])]
    ring_nf
  refine exists_isBirthStep_of_fingerSet hT hf (y := y)
    (v := fun t θ => fingerHeight ε r θ₀ ((timePath 0 (1 / 3) t).2, θ))
    (R := fun t => (ε * r) ^ 2 * (2 * restProfile (restProfile t) - 1)) (ρ := 3 / 2 * (ε * r))
    (τ := 1 / 2) (fun t ht p => ?_) (by positivity) hd' (fun l => ?_) ?_ (by norm_num)
    (fun t ht s hs => ?_) (fun t ht θ hθ => ?_) (fun t θ => (h.isGrowth θ₀).periodic _ θ)
    fun t ht => ⟨?_, fun h' => ?_, fun h' => ?_⟩
  · rw [hB.1]
    exact h.mem_family_iff hy T
  · have := mul_lt_mul_of_pos_left (h.lt_abs_arctan l) hε
    linarith
  · nlinarith [h.le_half]
  · rw [hv, show θ₀ + 2 * (2 * ε * r) + s - θ₀ - 2 * (2 * ε * r) = s by ring,
      angleSquare_of_abs_le (hs.trans hd)]
    field_simp
  · rw [hv]
    obtain ⟨k, hk⟩ := exists_int_abs_le_pi (θ - θ₀ - 2 * (2 * ε * r))
    have h1 := le_angleSquare hf.pos.le hd (by
      rw [← sub_sub] at hθ
      exact (hθ k).le) hk
    rw [periodic_angleSquare.sub_int_mul_eq k] at h1
    have h2 : r ^ 2 < angleSquare (θ - θ₀ - 2 * (2 * ε * r)) / ε ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have h3 := restProfile_mem_Icc (restProfile t)
    nlinarith [h3.2]
  · have h3 := restProfile_mem_Icc (restProfile t)
    nlinarith [h3.2]
  · exact mul_neg_of_pos_of_neg (pow_pos hεr 2)
      (by linarith [restProfile_lt_half (restProfile_lt_half h')])
  · exact mul_pos (pow_pos hεr 2) (by linarith [half_lt_restProfile (half_lt_restProfile h')])

/-- **The finger closes up by a saddle.** -/
theorem exists_isSaddleStep {β t₁ : ℝ} (hf : IsFlatSpot T i w (θ₀ - β / 2) d)
    (ht₁ : 7 / 8 ≤ 3 * t₁ - 1) (ht₁' : t₁ ≤ 1)
    (hend : fingerEnd (2 * ε * r) t₁ = 2 * Real.pi - β) (hβ : 4 * (2 * ε * r) ≤ β) (hβ₁ : β ≤ 1)
    (hβd : β / 2 + 2 * ε * r ≤ d) {X Y : DrawnLink} {C : Knot.LinkCobordism X.link Y.link}
    (hC : (h.family hy T θ₀).IsPathCobordism (timePath t₁ 1) (L := ⟨_, X.link⟩)
      (M := ⟨_, Y.link⟩) C) : ∃ s, s.kind = .saddle ∧
        Knot.IsSaddleStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism C) s := by
  have hr := h.pos
  have hδ := h.length_pos
  obtain ⟨τ, hτ, hprof⟩ := exists_closing_time (ε := ε) hδ h.short ht₁ ht₁' hend hβ hβ₁ hr
  have e : ∀ q, θ₀ - β / 2 + (β / 2 + 2 * ε * r) * q - θ₀ =
      -β / 2 + (β / 2 + 2 * ε * r) * q := fun q => by ring
  refine exists_isSaddleStep_of_fingerSet hT hf (y := y)
    (v := fun t θ => fingerHeight ε r θ₀ ((timePath t₁ 1 t).2, θ)) (c := 3 / 2 * r)
    (ℓ := β / 2 + 2 * ε * r) (fun t ht p => ?_) (by positivity)
    (by linarith [h.le_half, Real.pi_gt_three]) h.lt_abs_arctan (by linarith) hβd hτ
    (fun t θ => (h.isGrowth θ₀).periodic _ θ) (fun t ht θ hθ => ?_) (fun t ht s hs => ?_)
    (.inr fun t ht => ?_)
  · rw [hC.1]
    exact h.mem_family_iff hy T
  · have h0 : t₁ ∈ Icc t₁ 1 := ⟨le_rfl, ht₁'⟩
    have h1 : (1 : ℝ) ∈ Icc t₁ 1 := ⟨ht₁', le_rfl⟩
    have hθ' : ∀ k : ℤ, β / 2 + 2 * ε * r < |θ - θ₀ + β / 2 - k * (2 * Real.pi)| := fun k => by
      have := hθ k
      rwa [show θ - (θ₀ - β / 2) = θ - θ₀ + β / 2 by ring] at this
    exact (growth_eq_of_gap hδ h.short ht₁ hend (timePath_mem h0 h1 t).1 hθ').trans
      (growth_eq_of_gap hδ h.short ht₁ hend (timePath_mem h0 h1 0).1 hθ').symm
  · refine ((h.isGrowth θ₀).le_sq _ _).trans_lt ?_
    nlinarith
  · simpa only [fingerHeight, timePath, e] using hprof t ht

end IsThin

end FoamCat.KirbyColour

end
