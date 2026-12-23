/-
Quotients of holomorphic functions near a simple zero of the denominator.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SimpleZeros

/-!
# Quotients near a simple zero

Two holomorphic functions on a disc, the second of which is a multiple of the first, which has one
simple zero there, are stable in the following sense.  Close to them are two functions of which the
first has one zero, a simple one, and the second is there close to zero; when this value is
subtracted the quotient is holomorphic and close to the given one.

## Main results

* `SymplecticKhovanov.exists_quotient_near`: this statement.
-/

open Set Metric Complex
open scoped Topology

namespace SymplecticKhovanov

/-- The quotient of the difference quotients at a simple zero of the denominator. -/
theorem diffContOnCl_div_dslope {α β : ℂ → ℂ} {a₀ a : ℂ} {R : ℝ} (hR : 0 < R)
    (hα : DiffContOnCl ℂ α (ball a₀ R)) (hβ : DiffContOnCl ℂ β (ball a₀ R)) (ha : a ∈ ball a₀ R)
    (hzero : ∀ z ∈ closedBall a₀ R, α z = 0 ↔ z = a) (hd : deriv α a ≠ 0) :
    DiffContOnCl ℂ (fun z => dslope β a z / dslope α a z) (ball a₀ R) := by
  have hcl : closure (ball a₀ R) = closedBall a₀ R := closure_ball a₀ hR.ne'
  have hds : ∀ {f : ℂ → ℂ}, DiffContOnCl ℂ f (ball a₀ R) →
      DiffContOnCl ℂ (dslope f a) (ball a₀ R) := fun {f} hf => by
    refine ⟨(differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 hf.differentiableOn, ?_⟩
    rw [hcl, continuousOn_dslope (closedBall_mem_nhds_of_mem ha)]
    exact ⟨hcl ▸ hf.continuousOn, hf.differentiableAt isOpen_ball ha⟩
  have h0 : ∀ z ∈ closure (ball a₀ R), dslope α a z ≠ 0 := fun z hz => by
    rcases eq_or_ne z a with rfl | hza
    · rwa [dslope_same]
    · rw [dslope_of_ne _ hza, slope_def_field, (hzero a (ball_subset_closedBall ha)).2 rfl,
        sub_zero]
      exact div_ne_zero (fun h => hza ((hzero z (hcl ▸ hz)).1 h)) (sub_ne_zero.2 hza)
  simp only [div_eq_mul_inv]
  exact (hds hβ).smul ((hds hα).inv h0)

/-- **Quotients near a simple zero** of the denominator. -/
theorem exists_quotient_near {α₀ β₀ c₀ : ℂ → ℂ} {a₀ m : ℂ} {R : ℝ} (hR : 0 < R)
    (hα₀ : DiffContOnCl ℂ α₀ (ball a₀ R)) (hβ₀ : DiffContOnCl ℂ β₀ (ball a₀ R))
    (hm : HasDerivAt α₀ m a₀) (hm0 : m ≠ 0) (hzero : ∀ z ∈ closedBall a₀ R, α₀ z = 0 ↔ z = a₀)
    (hc₀ : ContinuousOn c₀ (closedBall a₀ R)) (hq : ∀ z ∈ closedBall a₀ R, β₀ z = α₀ z * c₀ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ α β : ℂ → ℂ, DiffContOnCl ℂ α (ball a₀ R) → DiffContOnCl ℂ β (ball a₀ R) →
      (∀ z ∈ closedBall a₀ R, ‖α z - α₀ z‖ < δ ∧ ‖β z - β₀ z‖ < δ) →
      ∃ a ∈ ball a₀ R, a ∈ ball a₀ ε ∧ (∀ z ∈ closedBall a₀ R, α z = 0 ↔ z = a) ∧ deriv α a ≠ 0 ∧
        ‖β a‖ < ε ∧ DiffContOnCl ℂ (fun z => dslope β a z / dslope α a z) (ball a₀ R) ∧
        ∀ z ∈ closedBall a₀ R, ‖dslope β a z / dslope α a z - c₀ z‖ < ε := by
  have hcl : closure (ball a₀ R) = closedBall a₀ R := closure_ball a₀ hR.ne'
  -- the quotient is holomorphic
  have hc₀d : DiffContOnCl ℂ c₀ (ball a₀ R) := by
    refine ⟨(differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds
      (mem_ball_self hR))).1 ⟨fun z hz => ?_, hc₀.continuousAt (closedBall_mem_nhds a₀ hR)⟩,
        hcl ▸ hc₀⟩
    have hz0 : α₀ z ≠ 0 := fun h => hz.2 ((hzero z (ball_subset_closedBall hz.1)).1 h)
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.congr_of_eventuallyEq
      ((hβ₀.differentiableAt isOpen_ball hz.1).div (hα₀.differentiableAt isOpen_ball hz.1) hz0) ?_)
    filter_upwards [isOpen_ball.mem_nhds hz.1, (hα₀.differentiableAt isOpen_ball
      hz.1).continuousAt.eventually_ne hz0] with w hw hw0
    rw [Pi.div_apply, hq w (ball_subset_closedBall hw), mul_div_cancel_left₀ _ hw0]
  obtain ⟨δ₁, hδ₁, hnear⟩ := exists_simple_zero_near hR hα₀ hm hm0 hzero hε
  obtain ⟨M, hM⟩ := (isCompact_closedBall a₀ R).exists_bound_of_continuousOn hc₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a₀ (mem_closedBall_self hR.le))
  obtain ⟨k, hk, hkm⟩ : ∃ k, 0 < k ∧ ∀ z ∈ sphere a₀ R, k ≤ ‖α₀ z‖ :=
    (isCompact_sphere a₀ R).exists_forall_le' ((hcl ▸ hα₀.continuousOn).norm.mono
      sphere_subset_closedBall) fun z hz => norm_pos_iff.2 fun h => by
        rw [(hzero z (sphere_subset_closedBall hz)).1 h] at hz
        exact hR.ne (by simpa using hz)
  obtain ⟨δ, hδ, hδ1, hδk, hδε, hδM⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ k / 2 ∧ 2 * (δ * (1 + M)) ≤ ε ∧
      8 * (δ * (1 + M)) ≤ ε * k := by
    refine ⟨min (min δ₁ (k / 2)) (min (ε / (2 * (1 + M))) (ε * k / (8 * (1 + M)))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h := (min_le_right (min δ₁ (k / 2)) _).trans (min_le_left (ε / (2 * (1 + M)))
        (ε * k / (8 * (1 + M))))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    · have h := (min_le_right (min δ₁ (k / 2)) _).trans (min_le_right (ε / (2 * (1 + M)))
        (ε * k / (8 * (1 + M))))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
  refine ⟨δ, hδ, fun α β hα hβ hclose => ?_⟩
  obtain ⟨a, haε, haR, ha0, had, -⟩ := hnear α hα fun z hz => (hclose z hz).1.trans_le hδ1
  have haC := ball_subset_closedBall haR
  have hβa : ‖β a‖ < δ * (1 + M) := by
    have h1 : ‖α₀ a‖ < δ := by
      have := (hclose a haC).1
      rwa [(ha0 a haC).2 rfl, zero_sub, norm_neg] at this
    have h2 : ‖β₀ a‖ ≤ δ * M := by
      rw [hq a haC, norm_mul]
      exact mul_le_mul h1.le (hM a haC) (norm_nonneg _) hδ.le
    linarith [norm_le_norm_add_norm_sub' (β a) (β₀ a), (hclose a haC).2]
  have hdiff := diffContOnCl_div_dslope hR hα hβ haR ha0 had
  refine ⟨a, haR, haε, ha0, had, by linarith [norm_nonneg (β a)], hdiff, fun z hz => ?_⟩
  refine (norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hdiff.sub hc₀d) (C := ε / 2)
    (fun w hw => ?_) (hcl ▸ hz)).trans_lt (half_lt_self hε)
  rw [frontier_ball a₀ hR.ne'] at hw
  have hwC := sphere_subset_closedBall hw
  have hwa : w ≠ a := by
    rintro rfl
    exact (mem_ball.1 haR).ne hw
  have hαw : k / 2 ≤ ‖α w‖ := by
    have h1 := hkm w hw
    have h2 := (hclose w hwC).1
    rw [norm_sub_rev] at h2
    linarith [norm_le_norm_add_norm_sub' (α₀ w) (α w)]
  have hαw0 : α w ≠ 0 := norm_pos_iff.1 (by linarith)
  have e1 : dslope β a w / dslope α a w - c₀ w =
      ((β w - β₀ w) - β a + (α₀ w - α w) * c₀ w) / α w := by
    rw [dslope_of_ne _ hwa, dslope_of_ne _ hwa, slope_def_field, slope_def_field, (ha0 a haC).2 rfl,
      hq w hwC]
    have h3 : w - a ≠ 0 := sub_ne_zero.2 hwa
    field_simp
    ring
  rw [Pi.sub_apply, e1, norm_div, div_le_iff₀ (by linarith)]
  have h4 : ‖(α₀ w - α w) * c₀ w‖ ≤ δ * M := by
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul (hclose w hwC).1.le (hM w hwC) (norm_nonneg _) hδ.le
  have h5 := norm_add_le ((β w - β₀ w) - β a) ((α₀ w - α w) * c₀ w)
  have h6 := norm_sub_le (β w - β₀ w) (β a)
  have h7 := mul_le_mul_of_nonneg_left hαw (half_pos hε).le
  nlinarith [(hclose w hwC).2]

end SymplecticKhovanov
