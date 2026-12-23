/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamilyBasic
import Canon.Lemmas.Kontsevich.FramedLimit.Separated
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The heights of a knot and of its push-offs

Let the framing of a Morse knot `K` be horizontal to first order at the critical points of the
height.  Then a point of an edge of `K`, moved by `u` along the framing, changes its height at most
by a constant times `u` times the distance of its height to the nearer end of the edge.

## Main results

* `Kontsevich.FramedLimit.exists_abs_le_mul_abs_sub`: near a non-degenerate critical point of a
  function, another function that vanishes to first order is bounded by its variation.
* `IsPushFamily.exists_abs_height_sub_le`: the bound of the change of the height.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-- The distance to the nearer end changes at most by the change of the height. -/
theorem endDist_le_add (M : Picture) (e : Fin M.c) (t t' : ℝ) :
    endDist M e t ≤ endDist M e t' + |t - t'| := by
  unfold endDist
  rw [← min_add_add_right]
  exact min_le_min (by linarith [le_abs_self (t - t')]) (by linarith [neg_abs_le (t - t')])

/-- A number bounded by multiples of the distances of the height of a point of an edge to the
heights of the two ends of its arc is bounded by the same multiple of the distance to the nearer
end. -/
theorem le_mul_endDist {M : Picture} {K : Knot3} {s : Fin (M.c + 1) → ℝ} (hP : M.PresentsBy K s)
    {e : Fin M.c} {x : ℝ} (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) {r C : ℝ} (hC : 0 ≤ C)
    (h1 : r ≤ C * |K.height 0 x - K.height 0 (s e.castSucc)|)
    (h2 : r ≤ C * |K.height 0 x - K.height 0 (s e.succ)|) :
    r ≤ C * endDist M e (K.height 0 x) := by
  obtain ⟨hlo, hhi⟩ := hP.alive_height hx
  unfold endDist
  rw [mul_min_of_nonneg _ _ hC]
  rw [hP.lo e] at hlo ⊢
  rw [hP.hi e] at hhi ⊢
  rcases le_total (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) with hle | hle
  · rw [min_eq_left hle] at hlo ⊢
    rw [max_eq_right hle] at hhi ⊢
    rw [abs_of_pos (sub_pos.2 hlo)] at h1
    rw [abs_of_neg (sub_neg.2 hhi), neg_sub] at h2
    exact le_min h1 h2
  · rw [min_eq_right hle] at hlo ⊢
    rw [max_eq_left hle] at hhi ⊢
    rw [abs_of_pos (sub_pos.2 hlo)] at h2
    rw [abs_of_neg (sub_neg.2 hhi), neg_sub] at h1
    exact le_min h2 h1

/-- Let `a` be a non-degenerate critical point of `f` and let `n` vanish to first order at `a`.  On
a compact set on which `f` takes the value `f a` only at `a`, the product of `n` with a continuous
function `ρ` is bounded by a multiple of `f - f a`. -/
theorem exists_abs_le_mul_abs_sub {f n ρ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hn : ContDiff ℝ ∞ n)
    (hρ : Continuous ρ) {S : Set ℝ} (hS : IsCompact S) {a : ℝ} (hfa : deriv f a = 0)
    (hfa' : deriv (deriv f) a ≠ 0) (hna : n a = 0) (hna' : deriv n a = 0)
    (hne : ∀ x ∈ S, x ≠ a → f x ≠ f a) : ∃ C, ∀ x ∈ S, |ρ x * n x| ≤ C * |f x - f a| := by
  obtain ⟨k, hk, hfk, hka⟩ := MorseReparam.exists_contDiff_sq_mul hf hfa
  obtain ⟨l, hl, hnl, -⟩ := MorseReparam.exists_contDiff_sq_mul hn hna'
  have hk0 : ∀ x ∈ S, k x ≠ 0 := by
    intro x hx h0
    by_cases hxa : x = a
    · rw [hxa] at h0
      exact hfa' (by rw [hka, h0, mul_zero])
    · exact hne x hx hxa (sub_eq_zero.1 (by rw [hfk, h0, mul_zero]))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun x => ρ x * l x / k x)
    ((hρ.mul hl.continuous).continuousOn.div hk.continuous.continuousOn hk0)
  refine ⟨C, fun x hx => ?_⟩
  have h1 : ρ x * n x = ρ x * l x / k x * (f x - f a) := by
    have := hk0 x hx
    rw [hfk, ← sub_zero (n x), ← hna, hnl]
    field_simp
  rw [h1, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (abs_nonneg _)

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

namespace IsPushFamily

/-- The height of a point of the push-off. -/
theorem height_eq_add (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) (x : ℝ) :
    (G u).height 0 x = (G 0).height 0 x + u * (‖K.framing 0 x‖⁻¹ * K.framing 0 x 2) := by
  show G u 0 x 2 = G 0 0 x 2 + _
  rw [h.apply_eq u hu, h.zero]
  show (K.toLink 0 x + (u / ‖K.framing 0 x‖) • K.framing 0 x) 2 = _
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- **The change of the height.**  A point of an edge, moved by `u` along the framing, changes its
height at most by a constant times `u` times the distance to the nearer end of the edge. -/
theorem exists_abs_height_sub_le (h : IsPushFamily K G s up ξ δ) :
    ∃ C, 0 < C ∧ ∀ u ∈ Ioo (-δ) δ, ∀ (e : Fin c), ∀ x ∈ Ioo (s e.castSucc) (s e.succ),
      |(G u).height 0 x - (G 0).height 0 x| ≤
        C * |u| * endDist (pushPicture G s up ξ 0) e ((G 0).height 0 x) := by
  have hP := h.presentsBy h.zero_mem
  have hf : ContDiff ℝ ∞ ((G 0).height 0) := (G 0).contDiff_height 0
  have hv : ContDiff ℝ ∞ (K.framing 0) := K.contDiff_framing' 0
  have hn : ContDiff ℝ ∞ fun x => K.framing 0 x 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hv
  have hv0 : ∀ x, K.framing 0 x ≠ 0 := fun x h0 => K.not_tangent' 0 x 0 (by rw [h0, zero_smul])
  have hρ : Continuous fun x => ‖K.framing 0 x‖⁻¹ :=
    hv.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hv0 x)
  have hinj : ∀ e : Fin c, InjOn ((G 0).height 0) (Icc (s e.castSucc) (s e.succ)) := by
    intro e
    cases he : up e
    · exact (hP.strictAntiOn_height he).injOn
    · exact (hP.strictMonoOn_height he).injOn
  have hend : ∀ (e : Fin c) (j : Fin (c + 1)), s j ∈ Icc (s e.castSucc) (s e.succ) →
      deriv ((G 0).height 0) (s j) = 0 → ∃ C, ∀ x ∈ Icc (s e.castSucc) (s e.succ),
        |‖K.framing 0 x‖⁻¹ * K.framing 0 x 2| ≤
          C * |(G 0).height 0 x - (G 0).height 0 (s j)| := fun e j hj hcrit =>
    exists_abs_le_mul_abs_sub hf hn hρ isCompact_Icc hcrit
      (h.isArcData.nondeg 0 h.zero_mem _ hcrit) (h.framing_eq_zero j)
      (h.deriv_framing_eq_zero j) fun x hx hne heq => hne (hinj e hx hj heq)
  have hle : ∀ e : Fin c, s e.castSucc ≤ s e.succ := fun e =>
    (hP.strictMono Fin.castSucc_lt_succ).le
  choose C₁ hC₁ using fun e : Fin c => hend e e.castSucc (left_mem_Icc.2 (hle e))
    (hP.deriv_height_castSucc e)
  choose C₂ hC₂ using fun e : Fin c => hend e e.succ (right_mem_Icc.2 (hle e))
    (h.isArcData.deriv_height_succ h.zero_mem e)
  obtain ⟨C, hC⟩ := (finite_range fun e => max (C₁ e) (C₂ e)).bddAbove
  refine ⟨max C 1, by positivity, fun u hu e x hx => ?_⟩
  have hx' := Ioo_subset_Icc_self hx
  have hCe : max (C₁ e) (C₂ e) ≤ max C 1 := (hC (mem_range_self e)).trans (le_max_left _ _)
  rw [h.height_eq_add hu, add_sub_cancel_left, abs_mul, mul_comm (max C 1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
  have hmax : 0 ≤ max C 1 := by positivity
  exact le_mul_endDist hP hx hmax ((hC₁ e x hx').trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans hCe) (abs_nonneg _))) ((hC₂ e x hx').trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCe) (abs_nonneg _)))

end IsPushFamily

end Kontsevich.FramedLimit

end
