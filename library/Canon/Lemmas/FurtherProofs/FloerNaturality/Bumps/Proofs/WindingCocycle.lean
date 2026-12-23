/-
A local cocycle of the lower body of the bend model that winds round the handle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals

/-!
# The winding cocycle of a bend

The lower body of the model of a bend is a half space with a handle. Where `-1/2 < p 0` it meets the
plane `p 2 = 0` in a disc, which cuts the handle. The cocycle that counts the passages through this
disc winds once along the negative oval of the level.

## Main results

* `FurtherProofs.FloerNaturality.exists_windingCocycle`: the cocycle.
-/

open Set Filter FloerAnalysis Canon.BirthModel
open scoped Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- In the lower body the points of the plane `p 2 = 0` with `-1/2 < p 0` are near the origin. -/
theorem spec_of_height_nonpos {p : E3} (hp : height 1 (-1) 0 p ≤ 0) (h0 : -1 / 2 < p 0)
    (h2 : p 2 = 0) : 0 ≤ p 0 ∧ ‖p‖ < 3 := by
  have hc := cutoff_mem_Icc p
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [BendLevel.norm_sq_eq, BendLevel.planeSq, h2]
    ring
  have h : p 0 ^ 3 / 3 + (1 - 2 * cutoff p) * p 0 + p 1 ^ 2 ≤ 0 := by
    rw [height, coeff, h2] at hp
    linarith
  have hpos : 0 ≤ p 0 := by
    by_contra! hneg
    have h1 : cutoff p = 1 := cutoff_eq_one (by
      rw [hn]
      nlinarith [mul_nonneg hc.1 (neg_nonneg.2 hneg.le), mul_pos_of_neg_of_neg hneg hneg])
    rw [h1] at h
    nlinarith [mul_pos_of_neg_of_neg hneg hneg, sq_nonneg (p 1)]
  have h3 : p 0 ^ 2 ≤ 3 := by
    by_contra! hlt
    have h4 : 0 < p 0 := hpos.lt_of_ne fun h => by rw [← h] at hlt; norm_num at hlt
    nlinarith [mul_le_mul_of_nonneg_right hc.2 hpos, mul_pos h4 (sub_pos.2 hlt), sq_nonneg (p 1)]
  refine ⟨hpos, lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩
  rw [hn]
  nlinarith [mul_le_mul_of_nonneg_right hc.2 hpos, pow_nonneg hpos 3]

/-- **The winding cocycle of a bend.** -/
theorem exists_windingCocycle : ∃ Λ : E3 → E3 → Multiplicative ℤ,
    IsLocalCocycle (fun p q : {p : E3 | height 1 (-1) 0 p ≤ 0} => Λ p q) ∧
    (∀ p, height 1 (-1) 0 p ≤ 0 → 3 ≤ ‖p‖ → ∀ᶠ q in 𝓝[{q | height 1 (-1) 0 q ≤ 0}] p, Λ p q = 1) ∧
    ∀ {G : Type} [Group G] (g : G), Killed (fun p q => zpowersHom G g (Λ p q))
      {p : E3 | height 1 (-1) 0 p = 0 ∧ ‖p‖ < 128} → g = 1 := by
  classical
  let s : E3 → ℤ := fun p => if 0 ≤ p 2 then 1 else 0
  let Λ : E3 → E3 → ℤ := fun p q => if -1 / 2 < p 0 ∧ -1 / 2 < q 0 then s q - s p else 0
  have hs : ∀ p : E3, p 2 ≠ 0 → ∀ᶠ q in 𝓝 p, s q = s p := fun p hp => by
    have hc : ContinuousAt (fun q : E3 => q 2) p := by fun_prop
    rcases hp.lt_or_gt with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with q hq
      simp [s, not_le.2 hq, not_le.2 h]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with q hq
      simp [s, hq.le, h.le]
  have hΛ : ∀ p : E3, (-1 / 2 < p 0 → p 2 ≠ 0) → ∀ᶠ q in 𝓝 p, Λ p q = 0 := fun p hp => by
    by_cases h : -1 / 2 < p 0
    · filter_upwards [hs p (hp h)] with q hq
      simp [Λ, hq]
    · exact .of_forall fun q => if_neg fun h' => h h'.1
  have hc0 : Continuous fun q : E3 => q 0 := by fun_prop
  refine ⟨fun p q => .ofAdd (Λ p q), ⟨fun p => by simp [Λ], fun p => ?_⟩, fun p hp hn => ?_,
    fun {G} _ g ⟨u, hu⟩ => ?_⟩
  · rcases lt_or_ge (-1 / 2 : ℝ) (p.1 0) with h | h
    · have h1 : ∀ᶠ q : {p : E3 | height 1 (-1) 0 p ≤ 0} in 𝓝 p, -1 / 2 < q.1 0 :=
        (hc0.comp continuous_subtype_val).continuousAt.eventually (lt_mem_nhds h)
      filter_upwards [h1, h1.eventually_nhds] with q hq hq'
      filter_upwards [hq'] with r hr
      rw [← ofAdd_add]
      simp [Λ, h, hq, hr]
    · have h1 : ∀ᶠ q : {p : E3 | height 1 (-1) 0 p ≤ 0} in 𝓝 p, q.1 0 < 0 :=
        (hc0.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds (by
          show p.1 0 < 0
          linarith))
      filter_upwards [h1] with q hq
      have h2 : ∀ᶠ r : {p : E3 | height 1 (-1) 0 p ≤ 0} in 𝓝 q, Λ q r = 0 :=
        continuous_subtype_val.continuousAt.eventually (hΛ q fun h3 h4 =>
          hq.not_ge (spec_of_height_nonpos q.2 h3 h4).1)
      filter_upwards [h2] with r hr
      rw [← ofAdd_add, hr]
      simp [Λ, not_lt.2 h]
  · filter_upwards [nhdsWithin_le_nhds (hΛ p fun h3 h4 =>
      (spec_of_height_nonpos hp h3 h4).2.not_ge hn)] with q hq
    rw [hq, ofAdd_zero]
  · let γ : ℝ → E3 := fun θ => BendLevel.ovalLoop (-1) 2 (Circle.exp θ)
    set S := {p : E3 | height 1 (-1) 0 p = 0 ∧ ‖p‖ < 128}
    have hγ : Continuous γ := (BendLevel.contMDiff_ovalLoop (-1) 2).continuous.comp
      Circle.exp.continuous
    have hspec := fun θ => BendLevel.ovalLoop_spec (.inr ⟨rfl, rfl⟩) (Circle.exp θ)
    have hnorm : ∀ θ : ℝ, ‖(Circle.exp θ : ℂ)‖ = 1 := fun θ => Circle.norm_coe _
    have hγ0 : ∀ θ, γ θ 0 = -(√3 / 2 * (1 + Real.cos θ)) := fun θ => by
      show ovalDisc (-1) 2 (Circle.exp θ) 0 = _
      rw [ovalDisc_apply_zero (by decide), BendLevel.squash_eq_of_norm_le (hnorm θ).le,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      ring
    have hγ2 : ∀ θ, γ θ 2 = Real.sin θ * √(ovalWidth (Real.cos θ)) := fun θ => by
      show ovalDisc (-1) 2 (Circle.exp θ) 2 = _
      rw [ovalDisc_apply_self (by decide), BendLevel.squash_eq_of_norm_le (hnorm θ).le,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hW : ∀ θ, 0 < √(ovalWidth (Real.cos θ)) := fun θ =>
      Real.sqrt_pos.2 (ovalWidth_pos ((Real.abs_cos_le_one θ).trans one_le_two))
    have hS : ∀ θ, γ θ ∈ S := fun θ =>
      ⟨(hspec θ).1, (norm_ovalDisc_le (by norm_num) _ _).trans_lt (by norm_num)⟩
    have hu' : ∀ θ, ∀ᶠ η in 𝓝 θ, u (γ θ) = zpowersHom G g (.ofAdd (Λ (γ θ) (γ η))) * u (γ η) :=
      fun θ => (tendsto_nhdsWithin_iff.2 ⟨hγ.tendsto θ, .of_forall hS⟩).eventually (hu _ (hS θ))
    have hconst : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ∀ η ∈ Ioo (-Real.pi) Real.pi,
        u (γ θ) = u (γ η) := fun θ hθ η hη => by
      refine isPreconnected_Ioo.induction₂ (fun a b => u (γ a) = u (γ b)) (fun a ha => ?_)
        (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hθ hη
      have h1 : ∀ᶠ b in 𝓝 a, Λ (γ a) (γ b) = 0 := hγ.continuousAt.eventually (hΛ _ fun h h2 => by
        rw [hγ2] at h2
        have h3 := (mul_eq_zero.1 h2).resolve_right (hW a).ne'
        obtain rfl : a = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt ha.1 ha.2).1 h3
        rw [hγ0, Real.cos_zero] at h
        nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
      filter_upwards [nhdsWithin_le_nhds (hu' a), nhdsWithin_le_nhds h1] with b hb hb'
      simpa [hb'] using hb
    have he : Circle.exp Real.pi = -1 := Subtype.ext (by simp)
    have hπ : γ Real.pi = 0 :=
      (congrArg (BendLevel.ovalLoop (-1) 2) he).trans (BendLevel.ovalLoop_neg_one _ _)
    have hπ' : γ (-Real.pi) = 0 := (congrArg (BendLevel.ovalLoop (-1) 2) (by
      rw [Circle.exp_neg, he, inv_neg, inv_one])).trans (BendLevel.ovalLoop_neg_one _ _)
    have h1 : ∀ᶠ η in 𝓝 Real.pi, -1 / 2 < γ η 0 := (hc0.comp hγ).continuousAt.eventually
      (lt_mem_nhds (by show -1 / 2 < γ Real.pi 0; rw [hπ]; norm_num))
    have h2 := (continuous_neg.tendsto Real.pi).eventually (hu' (-Real.pi))
    obtain ⟨η, ⟨⟨h3, h4⟩, h5, h6⟩, h7⟩ := ((((hu' Real.pi).and h2).and (h1.and
      (lt_mem_nhds Real.pi_pos))).filter_mono (nhdsWithin_le_nhds (s := Iio Real.pi))).and
        self_mem_nhdsWithin |>.exists
    have h8 : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi h6 h7
    have h9 : 0 ≤ γ η 2 := by
      rw [hγ2]
      positivity
    have h10 : ¬0 ≤ γ (-η) 2 := not_le.2 (by
      rw [hγ2, Real.sin_neg, neg_mul]
      exact neg_neg_of_pos (mul_pos h8 (hW _)))
    have h11 : -1 / 2 < γ (-η) 0 := by rwa [hγ0, Real.cos_neg, ← hγ0]
    have h0 : (-1 / 2 : ℝ) < (0 : E3) 0 := by norm_num
    rw [hπ, show Λ 0 (γ η) = 0 by simp [Λ, s, h5, h9]] at h3
    rw [hπ', show Λ 0 (γ (-η)) = -1 by simp [Λ, s, h10, h11]; norm_num, h3,
      hconst η ⟨by linarith, h7⟩ (-η) ⟨neg_lt_neg h7, by linarith⟩] at h4
    simpa using h4

end FurtherProofs.FloerNaturality

end
