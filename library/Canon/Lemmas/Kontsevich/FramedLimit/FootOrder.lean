/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.HeightBound

/-!
# The order of the feet on a knot and on its push-off

Let `K_u` be the push-offs of a framed Morse knot `K` whose framing is horizontal to first order at
the critical points of the height.  On one edge, take a point of `K` of height `t` and a point of
`K_u` of height `t'`.  If the distance of the two heights is large compared to `u` times the
distance of `t'` to the nearer end of the edge, then the order of the two parameters is that of the
heights, along or against the direction of the edge.

## Main results

* `IsPushFamily.exists_abs_height_edgeParam_sub_le`: the height on `K` of the point of `K_u` of a
  given height.
* `IsPushFamily.exists_edgeParam_lt_iff`: the order of the two parameters.
-/

open Set

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

namespace IsPushFamily

/-- The parameter of the point of height `t` of an edge of `K_u` is the parameter of a point of `K`
whose height differs from `t` at most by a constant times `u` times the distance of `t` to the
nearer end of the edge. -/
theorem exists_abs_height_edgeParam_sub_le (h : IsPushFamily K G s up ξ δ) :
    ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ δ' ≤ δ ∧ ∀ u ∈ Ioo 0 δ', ∀ (e : Fin c) (t : ℝ),
      (pushPicture G s up ξ 0).Alive e t →
        |(G 0).height 0 (edgeParam (G u) s e t) - t| ≤
          C * u * endDist (pushPicture G s up ξ 0) e t := by
  obtain ⟨C, hC, hCle⟩ := h.exists_abs_height_sub_le
  refine ⟨2 * C, min δ (2 * C)⁻¹, by positivity, lt_min h.pos (by positivity), min_le_left _ _,
    fun u hu e t ht => ?_⟩
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have hP := h.presentsBy huδ
  have ht' : (pushPicture G s up ξ u).Alive e t := (h.alive_iff huδ e t).2 ht
  have hx := hP.edgeParam_mem ht'
  have h1 := hCle u huδ e _ hx
  rw [hP.height_edgeParam ht', abs_of_pos hu.1] at h1
  have h2 := endDist_le_add (pushPicture G s up ξ 0) e
    ((G 0).height 0 (edgeParam (G u) s e t)) t
  have hCu : C * u ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (hu.2.le.trans (min_le_right δ (2 * C)⁻¹)) hC.le
    refine this.trans_eq ?_
    field_simp
  have hCu0 : 0 ≤ C * u := by have := hu.1; positivity
  rw [abs_sub_comm] at h1
  have key : ∀ {a b d r : ℝ}, a ≤ r * b → b ≤ d + a → r ≤ 1 / 2 → 0 ≤ r → 0 ≤ a →
      a ≤ 2 * r * d := fun {a b d r} h3 h4 h5 h6 h7 => by
    nlinarith [mul_le_mul_of_nonneg_left h4 h6, mul_nonneg (sub_nonneg.2 h5) h7]
  exact (key h1 h2 hCu hCu0 (abs_nonneg _)).trans_eq (by rw [mul_assoc 2 C u])

/-- **The order of the feet.**  When the heights `t` and `t'` of an edge are not too near to each
other, the order of the point of `K` of height `t` and the point of `K_u` of height `t'` is that of
the heights on an ascending edge and the opposite one on a descending edge. -/
theorem exists_edgeParam_lt_iff (h : IsPushFamily K G s up ξ δ) :
    ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ δ' ≤ δ ∧ ∀ u ∈ Ioo 0 δ', ∀ (e : Fin c) (t t' : ℝ),
      (pushPicture G s up ξ 0).Alive e t → (pushPicture G s up ξ 0).Alive e t' →
        C * u * endDist (pushPicture G s up ξ 0) e t' < |t - t'| →
          edgeParam (G 0) s e t ≠ edgeParam (G u) s e t' ∧
          (edgeParam (G 0) s e t < edgeParam (G u) s e t' ↔ if up e then t < t' else t' < t) := by
  obtain ⟨C, δ', hC, hδ', hδ'δ, hle⟩ := h.exists_abs_height_edgeParam_sub_le
  refine ⟨C, δ', hC, hδ', hδ'δ, fun u hu e t t' ht ht' hsep => ?_⟩
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu.2.trans_le hδ'δ⟩
  have hP := h.presentsBy h.zero_mem
  have hx := hP.edgeParam_mem ht
  have hx' := (h.presentsBy huδ).edgeParam_mem ((h.alive_iff huδ e t').2 ht')
  have hht := hP.height_edgeParam ht
  have h1 := (hle u hu e t' ht').trans_lt hsep
  rw [abs_lt] at h1
  have key : ∀ {y : ℝ}, -|t - t'| < y - t' ∧ y - t' < |t - t'| →
      t ≠ y ∧ (t < y ↔ t < t') ∧ (y < t ↔ t' < t) := by
    intro y hy
    rcases abs_cases (t - t') with h2 | h2
    · exact ⟨by rintro rfl; linarith [hy.2], ⟨fun _ => by linarith [hy.2], fun _ => by linarith⟩,
        ⟨fun _ => by linarith [hy.1], fun _ => by linarith [hy.2]⟩⟩
    · exact ⟨by rintro rfl; linarith [hy.1], ⟨fun _ => by linarith, fun _ => by linarith [hy.1]⟩,
        ⟨fun _ => by linarith [hy.1], fun _ => by linarith⟩⟩
  obtain ⟨hne, hlt, hgt⟩ := key h1
  refine ⟨fun heq => hne (hht.symm.trans (congrArg _ heq)), ?_⟩
  cases he : up e
  · refine ((hP.strictAntiOn_height he).lt_iff_gt (Ioo_subset_Icc_self hx')
      (Ioo_subset_Icc_self hx)).symm.trans ((iff_of_eq (congrArg _ hht)).trans (hgt.trans ?_))
    simp
  · refine ((hP.strictMonoOn_height he).lt_iff_lt (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hx')).symm.trans ((iff_of_eq (congrArg (· < _) hht)).trans
        (hlt.trans ?_))
    simp

end IsPushFamily

end Kontsevich.FramedLimit

end
