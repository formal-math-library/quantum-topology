/-
Thin growing fingers, drawn.
-/
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.FreeAngles
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ThinFinger
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.LevelLink

/-!
# Thin growing fingers, drawn

When both ends of a thin growing finger lie where no other point of the picture is over them, its
link can be drawn.

## Main results

* `FoamCat.KirbyColour.IsThin.exists_drawnLink`: the link at such a time.
-/

open scoped Manifold ContDiff Topology
open Diagram Set Filter
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}

variable {T : Knot.Tube L} {i : Fin n} {y : Parallel m → ℝ}

/-- No other point of a thin finger is over such a place, also some turns later. -/
theorem IsClear.eq {κ θ₁ : ℝ} (h : IsClear T i y κ θ₁) {v : ℝ → ℝ} (hv : ∀ θ, v θ ≤ κ ^ 2)
    (hκ : 0 ≤ κ) {θ x : ℝ} {k : ℤ} (hθ : |θ - θ₁ - k * (2 * Real.pi)| ≤ κ)
    (hx : Real.arctan x ^ 2 = v θ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ fingerSet T i y v)
    (e : vertProj p = vertProj (T i (θ, (x : ℂ)))) : p = T i (θ, (x : ℂ)) := by
  have hper : T i (θ - k * (2 * Real.pi), (x : ℂ)) = T i (θ, (x : ℂ)) :=
    (show Function.Periodic (fun u => T i (u, (x : ℂ))) (2 * Real.pi) from
      fun u => T.periodic i u _).sub_int_mul_eq k
  have habs : ∀ {θ x : ℝ}, Real.arctan x ^ 2 = v θ → |Real.arctan x| ≤ κ := fun h =>
    abs_le_of_sq_le_sq (h.trans_le (hv _)) hκ
  obtain ⟨h1, h2⟩ := h (θ - k * (2 * Real.pi)) x (by rwa [sub_right_comm]) (habs hx)
  rw [hper] at h1 h2
  rcases hp with ⟨a, θ', rfl⟩ | ⟨θ', x', hx', rfl⟩
  exacts [absurd e (h1 a θ'), h2 θ' x' (habs hx') e]

/-- The cosine is small away from the multiples of the full turn. -/
theorem exists_int_abs_le_of_cos {δ x : ℝ} (hδ : 0 ≤ δ) (hx : Real.cos δ ≤ Real.cos x) :
    ∃ k : ℤ, |x - k * (2 * Real.pi)| ≤ δ := by
  obtain ⟨k, hk⟩ := exists_int_abs_le_pi x
  refine ⟨k, not_lt.1 fun h => hx.not_gt ?_⟩
  rw [← Real.cos_sub_int_mul_two_pi x k, ← Real.cos_abs (x - k * (2 * Real.pi))]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ hk h

/-- Outside the windows the share is constant nearby. -/
theorem eventually_turnShare_eq {δ x : ℝ} (hx : Real.cos x < Real.cos δ) :
    ∀ᶠ x' in 𝓝 x, turnShare δ x' = turnShare δ x := by
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff_ball.1
    (Real.continuous_cos.continuousAt.eventually_lt_const hx)
  filter_upwards [Metric.ball_mem_nhds x he] with x' hx'
  refine turnShare_eq_of_forall fun t ht => windowBump_eq_zero_iff.2 (h t ?_).le
  rw [Real.ball_eq_Ioo] at hx' ⊢
  exact ordConnected_Ioo.uIcc_subset hx'
    (by rw [← Real.ball_eq_Ioo]; exact Metric.mem_ball_self he) ht

namespace IsThin

variable {ε r : ℝ} (h : IsThin ε r i y) {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {ε₀ δ₀ : ℝ}
  (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ₀) (hT : T.IsRibbon ε) (hε : 2 * ε ≤ ε₀)
  (hy : ArePlaces y) {θ₀ κ : ℝ} (hκ : r ≤ κ) (hκ' : 3 * (2 * ε * r) ≤ κ)
  (h0 : IsClear T i y κ θ₀)
include h hD hg hT hε hκ hκ' h0

/-- **The link of the finger can be drawn** when its end is at a clear place. -/
theorem exists_drawnLink {t : ℝ} (ht : 7 / 8 ≤ 3 * t) (ht₁ : t < 2)
    (ht' : fingerEnd (2 * ε * r) t ≤ 2 * Real.pi - 2 * (2 * ε * r))
    (hend : 3 * t - 1 ≤ 1 / 8 ∨ 7 / 8 ≤ 3 * t - 1 ∧
      IsClear T i y κ (θ₀ + fingerEnd (2 * ε * r) t)) :
    ∃ X : DrawnLink, (h.family hy T θ₀).IsLevelLink (0, t) ⟨_, X.link⟩ := by
  have hr := h.pos
  have hδ := h.length_pos
  have hκ0 : 0 ≤ κ := hr.le.trans hκ
  obtain ⟨L₀, hL₀⟩ := LevelFamily.exists_isLevelLink (h.isRegular hy T (θ₀ := θ₀) ht ht₁ ht')
  set v : ℝ → ℝ := fun θ => fingerHeight ε r θ₀ (t, θ) with hv
  have hcar : L₀.2.carrier = fingerSet T i y v :=
    hL₀.1.trans (Set.ext fun p => h.mem_family_iff hy T)
  have hle : ∀ θ, v θ ≤ κ ^ 2 := fun θ =>
    ((h.isGrowth θ₀).le_sq t θ).trans (pow_le_pow_left₀ hr.le hκ 2)
  have hvs : ContDiff ℝ ∞ v := (h.isGrowth θ₀).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hreg : ∀ θ, v θ = 0 → deriv v θ ≠ 0 := fun θ hθ => by
    have h1 := HasFDerivAt.comp_hasDerivAt (l := fingerHeight ε r θ₀) θ
      (((h.isGrowth θ₀).contDiff.differentiable (by simp) (t, θ)).hasFDerivAt)
      ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
    have h2 : deriv v θ = fderiv ℝ (fingerHeight ε r θ₀) (t, θ) (0, 1) := h1.deriv
    rw [h2]
    exact h.fderiv_ne_zero ht ht' hθ
  have hclear : ∀ θ x, Real.arctan x ^ 2 = v θ → (∀ᶠ θ' in 𝓝 θ, v θ' = v θ) ∨
      ∀ p ∈ fingerSet T i y v, vertProj p = vertProj (T i (θ, (x : ℂ))) → p = T i (θ, (x : ℂ)) := by
    intro θ x hx
    rcases hend with h1 | ⟨h1, hend⟩
    · -- the round circle lies near the first place
      refine .inr fun p hp e => ?_
      obtain ⟨k, hk⟩ := exists_int_abs_le_pi (θ - θ₀ - 2 * (2 * ε * r))
      refine h0.eq hle hκ0 (k := k) ?_ hx hp e
      have h2 : 0 ≤ v θ := hx ▸ sq_nonneg _
      have h3 : angleSquare (θ - θ₀ - 2 * (2 * ε * r)) ≤ (ε * r) ^ 2 := by
        rw [hv] at h2
        simp only [fingerHeight, growth_of_le h1, restProfile_of_ge ht] at h2
        have h4 : angleSquare (θ - θ₀ - 2 * (2 * ε * r)) / ε ^ 2 ≤ r ^ 2 := by linarith
        rw [div_le_iff₀ (pow_pos hT.1 2)] at h4
        linarith
      rw [← periodic_angleSquare.sub_int_mul_eq k] at h3
      have h5 : |θ - θ₀ - 2 * (2 * ε * r) - k * (2 * Real.pi)| < 2 * ε * r := by
        by_contra! h5
        have h6 := le_angleSquare hδ.le (by linarith [h.short]) h5 hk
        nlinarith [mul_pos hT.1 hr]
      rw [abs_lt] at h5
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · by_cases h2 : Real.cos (θ - θ₀) < Real.cos (2 * ε * r)
      · by_cases h3 : Real.cos (θ - θ₀ - fingerEnd (2 * ε * r) t) < Real.cos (2 * ε * r)
        · left
          have h4 : ∀ᶠ θ' in 𝓝 θ,
              turnShare (2 * ε * r) (θ' - θ₀) = turnShare (2 * ε * r) (θ - θ₀) :=
            (by fun_prop : Continuous fun θ' : ℝ => θ' - θ₀).continuousAt.eventually
              (eventually_turnShare_eq h2)
          have h5 : ∀ᶠ θ' in 𝓝 θ, turnShare (2 * ε * r) (θ' - θ₀ - fingerEnd (2 * ε * r) t) =
              turnShare (2 * ε * r) (θ - θ₀ - fingerEnd (2 * ε * r) t) :=
            (by fun_prop : Continuous fun θ' : ℝ => θ' - θ₀ - fingerEnd (2 * ε * r) t).continuousAt
              |>.eventually (eventually_turnShare_eq h3)
          filter_upwards [h4, h5] with θ' h6 h7
          simp only [hv, fingerHeight, growth_of_ge h1, turningWave, h6, h7]
        · obtain ⟨k, hk⟩ := exists_int_abs_le_of_cos hδ.le (not_lt.1 h3)
          exact .inr fun p hp e => hend.eq hle hκ0 (k := k)
            (by rw [← sub_sub]; linarith) hx hp e
      · obtain ⟨k, hk⟩ := exists_int_abs_le_of_cos hδ.le (not_lt.1 h2)
        exact .inr fun p hp e => h0.eq hle hκ0 (k := k) (by linarith) hx hp e
  obtain ⟨E, hE⟩ := exists_isProjectionOf_fingerSet hD hg hT hε hvs hreg hclear hcar
  obtain ⟨D', g, hD', hA, hdraw⟩ := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hE
  exact ⟨⟨D', hD', hA, L₀.1, L₀.2, g, hdraw⟩, hL₀⟩

end IsThin

end FoamCat.KirbyColour

end
