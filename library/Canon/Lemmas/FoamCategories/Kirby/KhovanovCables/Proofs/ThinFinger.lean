/-
The family of links of a thin growing finger.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthFunction

/-!
# Thin growing fingers

A finger that is born round the core of a component of a link, near a given angle, and grows once
round the component stays between the neighbouring parallels of a cable if it is thin.  The links
with the parallels and the finger form a family, whose parameters are regular except for the birth
of the finger and the meeting of its ends.

## Main definitions

* `FoamCat.KirbyColour.IsThin ε r i y`: the finger of the half width `r` is thin.
* `FoamCat.KirbyColour.fingerHeight ε r θ₀`: its squared half width, begun near the angle `θ₀`.
* `FoamCat.KirbyColour.IsThin.family`: the family of links.

## Main results

* `FoamCat.KirbyColour.eventually_isThin`: every narrow enough finger is thin.
* `FoamCat.KirbyColour.IsThin.isRegular`: the regular times.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

/-- A growing finger may begin at another angle. -/
theorem IsGrowth.translate {r : ℝ} {g : ℝ × ℝ → ℝ} (hg : IsGrowth r g) (θ₀ : ℝ) :
    IsGrowth r fun p => g (p.1, p.2 - θ₀) where
  contDiff := hg.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  periodic t θ := by rw [← hg.periodic t (θ - θ₀), add_sub_right_comm]
  monotone θ := hg.monotone (θ - θ₀)
  neg θ := hg.neg _
  eq_sq t ht θ := hg.eq_sq t ht _
  regular p h0 e := by
    refine hg.regular _ h0 (ContinuousLinearMap.ext fun v => ?_)
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, p.2 - θ₀) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const θ₀)
    have h2 := ((hg.contDiff.differentiable (by simp) (p.1, p.2 - θ₀)).hasFDerivAt.comp p h1).fderiv
    exact (DFunLike.congr_fun h2 v).symm.trans (DFunLike.congr_fun e v)

/-- **Fingers that differ near an angle only** are the same off the ribbon there. -/
theorem mem_fingerSet_of_still {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube L} {m : Fin n → ℕ} {i : Fin n} {y : Parallel m → ℝ} {v v' : ℝ → ℝ}
    {θ₁ η r : ℝ} (hr : 0 ≤ r) (hle : ∀ θ, v θ ≤ r ^ 2)
    (hstill : ∀ θ, (∀ k : ℤ, η < |θ - θ₁ - k * (2 * Real.pi)|) → v θ = v' θ ∨ v θ < 0)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : ∀ θ x : ℝ, |θ - θ₁| ≤ η → |Real.arctan x| ≤ r → T i (θ, (x : ℂ)) ∈ K)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ K) (h : p ∈ fingerSet T i y v) :
    p ∈ fingerSet T i y v' := by
  rcases h with h | ⟨θ, x, hx, rfl⟩
  · exact .inl h
  have h1 : ∀ k : ℤ, η < |θ - θ₁ - k * (2 * Real.pi)| := by
    by_contra! h2
    obtain ⟨k, hk⟩ := h2
    have h3 := hK (θ - k * (2 * Real.pi)) x (by rwa [sub_right_comm])
      (abs_le_of_sq_le_sq (hx.trans_le (hle θ)) hr)
    rw [(show Function.Periodic (fun u => T i (u, (x : ℂ))) (2 * Real.pi) from
      fun u => T.periodic i u _).sub_int_mul_eq k] at h3
    exact hp h3
  rcases hstill θ h1 with h2 | h2
  · exact .inr ⟨θ, x, hx.trans h2, rfl⟩
  · exact absurd (hx ▸ sq_nonneg _) h2.not_ge

variable {n : ℕ} {m : Fin n → ℕ}

/-- The finger of the half width `r` round the component `i` is **thin**: it stays between the
parallels at the places `y`, and its ends are short. -/
structure IsThin (ε r : ℝ) (i : Fin n) (y : Parallel m → ℝ) : Prop where
  width_pos : 0 < ε
  pos : 0 < r
  short : 2 * ε * r ≤ 1 / 6
  le_half : r ≤ 1 / 2
  apart : ∀ l, 3 * r ^ 2 < Real.arctan (y ⟨i, l⟩) ^ 2

/-- The squared half width of the finger that is born near the angle `θ₀`. -/
def fingerHeight (ε r θ₀ : ℝ) (p : ℝ × ℝ) : ℝ := growth ε r (2 * ε * r) (p.1, p.2 - θ₀)

variable {ε r : ℝ} {i : Fin n} {y : Parallel m → ℝ}

/-- **Narrow fingers are thin.** -/
theorem eventually_isThin (hε : 0 < ε) (hy : ∀ l, y ⟨i, l⟩ ≠ 0) :
    ∀ᶠ r in 𝓝[>] 0, IsThin ε r i y := by
  have h0 : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) := fun hf h =>
    (hf.tendsto' 0 0 h).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (h0 (f := fun r => 2 * ε * r) (by fun_prop) (by simp)).eventually_lt_const
      (show (0 : ℝ) < 1 / 6 by norm_num),
    (h0 continuous_id rfl).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_all.2 fun l => (h0 (f := fun r => 3 * r ^ 2) (by fun_prop)
      (by simp)).eventually_lt_const
        (sq_pos_of_ne_zero (Real.arctan_eq_zero_iff.not.2 (hy l)))] with r h2 h3 h4 h5
  exact ⟨hε, h2, h3.le, h4.le, h5⟩

namespace IsThin

variable (h : IsThin ε r i y)
include h

theorem length_pos : 0 < 2 * ε * r := mul_pos (mul_pos two_pos h.width_pos) h.pos

theorem lt : 3 * r ^ 2 < (Real.pi / 2) ^ 2 := by
  nlinarith [h.pos, h.le_half, Real.pi_gt_three]

theorem isGrowth (θ₀ : ℝ) : IsGrowth r (fingerHeight ε r θ₀) :=
  (isGrowth_growth h.length_pos h.short h.width_pos h.pos
    (by nlinarith [mul_pos h.width_pos h.pos, sq_nonneg (ε * r)])).translate θ₀

/-- **The links with the finger.** -/
def family (hy : ArePlaces y) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
    (θ₀ : ℝ) : LevelFamily (ℝ × ℝ) :=
  ((h.isGrowth θ₀).isFinger hy h.lt h.apart).family T

variable (hy : ArePlaces y) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {θ₀ : ℝ}

theorem mem_family_iff {t : ℝ} {p : R3} : ((0, t), p) ∈ (h.family hy T θ₀).carrier ↔
    p ∈ fingerSet T i y fun θ => fingerHeight ε r θ₀ (t, θ) := by
  refine (((h.isGrowth θ₀).isFinger hy h.lt h.apart).mem_family_iff T).trans ?_
  simp only [growthHeight_zero]

/-- The differential of the squared half width in the angle. -/
theorem fderiv_ne_zero {t θ : ℝ} (ht : 7 / 8 ≤ 3 * t)
    (ht' : fingerEnd (2 * ε * r) t ≤ 2 * Real.pi - 2 * (2 * ε * r))
    (h0 : fingerHeight ε r θ₀ (t, θ) = 0) : fderiv ℝ (fingerHeight ε r θ₀) (t, θ) (0, 1) ≠ 0 := by
  intro e
  have h1 := ((h.isGrowth θ₀).contDiff.differentiable (by simp) (t, θ)).hasFDerivAt
  have h2 : HasDerivAt (fun x => fingerHeight ε r θ₀ (t, x + θ₀)) 0 (θ - θ₀) := by
    have h3 := HasFDerivAt.comp_hasDerivAt (l := fingerHeight ε r θ₀) (f := fun x => (t, x + θ₀))
      (θ - θ₀) (by simpa using h1)
      ((hasDerivAt_const (θ - θ₀) t).prodMk ((hasDerivAt_id' (θ - θ₀)).add_const θ₀))
    rw [e] at h3
    exact h3
  simp only [fingerHeight, add_sub_cancel_right] at h2
  have h3 : 2 * (ε * r) ^ 2 ≤ (2 * ε * r) ^ 2 := by
    nlinarith [mul_pos h.width_pos h.pos, sq_nonneg (ε * r)]
  rcases le_or_gt (3 * t - 2) (1 / 8) with h4 | h4
  · exact not_hasDerivAt_of_le h.length_pos h.short h.width_pos h.pos h3 ht h4 h0 h2
  · exact not_hasDerivAt_of_ge h.length_pos h.short h.pos (by linarith) ht' h0 h2

/-- **The finger is a link** once it is born and until its ends meet. -/
theorem isRegular {t : ℝ} (ht : 7 / 8 ≤ 3 * t) (ht₁ : t < 2)
    (ht' : fingerEnd (2 * ε * r) t ≤ 2 * Real.pi - 2 * (2 * ε * r)) :
    (h.family hy T θ₀).IsRegular (0, t) := by
  refine ((h.isGrowth θ₀).isFinger hy h.lt h.apart).isRegular T ht₁ fun θ h0 => ?_
  rw [growthHeight_zero] at h0
  rw [show (((0 : ℝ × ℝ), (1 : ℝ)) : (ℝ × ℝ) × ℝ) = ((0, 0), 1) from rfl,
    (h.isGrowth θ₀).fderiv_growthHeight]
  simpa using h.fderiv_ne_zero ht ht' h0

end IsThin

end FoamCat.KirbyColour

end
