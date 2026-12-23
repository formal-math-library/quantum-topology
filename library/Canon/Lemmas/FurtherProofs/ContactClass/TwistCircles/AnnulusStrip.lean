/-
A twist of an annulus carries slowly climbing arcs that cross it off a level arc.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Band
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PlaneTwist
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TwistSurface

/-!
# A strip across an annulus

A strip runs across an annulus that no other strip meets.  The twist of the annulus turns the arcs
of the strip to the right.  So it carries an arc that climbs slowly past a level off the arc at this
level.

## Main definitions

* `FurtherProofs.ContactClass.IsAnnulusStrip`: the strip runs straight across the annulus.

## Main results

* `FurtherProofs.ContactClass.IsAnnulusStrip.exists_annulusTwist_ne`
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The strip `F i₀` *runs straight across the annulus* `A`: over the first coordinates in
`[s₁, s₂]` it has the radius `r` and an angle proportional to the second coordinate, and the
middle of the strip is in the inside of the annulus.  No other point of the strips is in the
annulus. -/
structure IsAnnulusStrip {M κ : Type*} (A : ℂ → M) (F : κ → ℝ × ℝ → M) (i₀ : κ) (s₁ s₂ e : ℝ)
    (r : ℝ → ℝ) : Prop where
  /-- The middle of the strip is over the interval. -/
  half_mem : 1 / 2 ∈ Ioo s₁ s₂
  /-- The angle grows with the second coordinate. -/
  pos : 0 < e
  /-- The radius grows with the first coordinate. -/
  monotoneOn : MonotoneOn r (Icc s₁ s₂)
  /-- The radius is continuous in the middle. -/
  continuousAt : ContinuousAt r (1 / 2)
  /-- The middle is inside the annulus. -/
  radius_mem : r (1 / 2) ∈ Ioo 1 2
  /-- The strip in the coordinates of the annulus. -/
  apply_eq : ∀ s ∈ Icc s₁ s₂, ∀ u ∈ Icc (-1 : ℝ) 1,
    F i₀ (s, u) = A (r s * Complex.exp ((e * u : ℝ) * Complex.I))
  /-- The radii are those of the domain of the annulus. -/
  radius_mem_domain : ∀ s ∈ Icc s₁ s₂, r s ∈ Ioo (1 / 2) 3
  /-- No other point of the strips is in the annulus. -/
  eq_of_apply_eq : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 →
    F i p = A z → i = i₀ ∧ p.1 ∈ Icc s₁ s₂

namespace IsAnnulusStrip

variable {M κ : Type*} {A : ℂ → M} {F : κ → ℝ × ℝ → M} {i₀ : κ} {s₁ s₂ e : ℝ} {r : ℝ → ℝ}
  (h : IsAnnulusStrip A F i₀ s₁ s₂ e r)

include h

/-- **The twist carries slowly climbing arcs off the level.** -/
theorem exists_annulusTwist_ne (hA : InjOn A {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3})
    (hF : InjOn (F i₀) (Icc 0 1 ×ˢ Icc (-1) 1)) (c : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      annulusTwist A (F i₀ (s, stripHeight (slowHeight c ε k (π * s)))) ≠
        F i₀ (s', stripHeight c) := by
  have hp := Real.pi_pos
  have hu : ∀ v, stripHeight v ∈ Icc (-1 : ℝ) 1 := fun v => abs_le.1 (abs_stripHeight_lt v).le
  -- an interval about the middle inside the annulus
  obtain ⟨η, hη, hη1, hηr⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ ∀ s, |s - 1 / 2| ≤ η →
      s ∈ Icc s₁ s₂ ∧ r s ∈ Ioo 1 2 := by
    have h1 : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), s ∈ Icc s₁ s₂ ∧ r s ∈ Ioo 1 2 :=
      Filter.Eventually.and (Icc_mem_nhds h.half_mem.1 h.half_mem.2)
        (h.continuousAt (isOpen_Ioo.mem_nhds h.radius_mem))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (η / 2) (1 / 2), by positivity, min_le_right _ _, fun s hs => h2 ?_⟩
    rw [Real.dist_eq]
    exact hs.trans_lt ((min_le_left (η / 2) (1 / 2)).trans_lt (half_lt_self hη))
  have ha := hηr (1 / 2 - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη])
  have hb := hηr (1 / 2 + η) (by rw [add_sub_cancel_left, abs_of_pos hη])
  set σ : ℝ → ℝ := fun s => Real.smoothTransition (r s - 1) with hσ
  have hσa : 0 < σ (1 / 2 - η) := Real.smoothTransition.pos_of_pos (sub_pos.2 ha.2.1)
  have hσb : σ (1 / 2 + η) < 1 := Real.smoothTransition.lt_one_of_lt_one
      (sub_lt_iff_lt_add.2 (hb.2.2.trans_le (by norm_num)))
  have hσ1 : ∀ s, σ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hσ0 : ∀ s, 0 ≤ σ s := fun s => Real.smoothTransition.nonneg _
  have hm : 0 < Real.sin (π * η) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_right hp (hη1.trans_lt (by norm_num)))
  -- the heights are close to the level
  obtain ⟨ζ, hζ, hζu⟩ : ∃ ζ > 0, ∀ v, |v - c| < ζ → |e * (stripHeight v - stripHeight c)| <
      2 * π * min (σ (1 / 2 - η)) (1 - σ (1 / 2 + η)) := by
    have hc : ContinuousAt (fun v => |e * (stripHeight v - stripHeight c)|) c :=
      (continuous_const.mul (contDiff_stripHeight.continuous.sub
        continuous_const)).abs.continuousAt
    have h1 := hc.eventually_lt (g := fun _ => 2 * π * min (σ (1 / 2 - η)) (1 - σ (1 / 2 + η)))
      continuousAt_const (by
        rw [sub_self, mul_zero, abs_zero]
        exact mul_pos (by positivity) (lt_min hσa (sub_pos.2 hσb)))
    obtain ⟨ζ, hζ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ζ, hζ, fun v hv => h2 (by rwa [Real.dist_eq])⟩
  refine ⟨min 1 (min (ζ / 2) (Real.sin (π * η))), lt_min one_pos (lt_min (by positivity) hm),
    fun ε hε k hk s hs s' hs' heq => ?_⟩
  obtain ⟨hε0, hε'⟩ := hε
  have hε1 := hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hk1 : |k| < 1 := (abs_lt.2 hk).trans_le (min_le_left _ _)
  have hk2 : |k| < Real.sin (π * η) :=
    (abs_lt.2 hk).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hk3, hk4⟩ := abs_lt.1 hk2
  set v := slowHeight c ε k (π * s) with hv
  have hvc : |v - c| < ζ := by
    have h1 : v - c = ε * (k - Real.cos (π * s)) := by
      rw [hv, slowHeight]
      exact add_sub_cancel_left _ _
    have h2 : |k - Real.cos (π * s)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      linarith [Real.abs_cos_le_one (π * s)]
    rw [h1, abs_mul, abs_of_pos hε0]
    nlinarith [abs_nonneg (k - Real.cos (π * s))]
  have hsmall := hζu v hvc
  -- before the middle the height is below the level, after it above
  have hcosmono : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Real.cos (π * x) < Real.cos (π * y) → y < x := fun {x y} hx hy hxy => by
    by_contra! hle
    refine absurd hxy (not_lt.2 (Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_))
    · exact ⟨mul_nonneg hp.le hx.1, mul_le_of_le_one_right hp.le hx.2⟩
    · exact ⟨mul_nonneg hp.le hy.1, mul_le_of_le_one_right hp.le hy.2⟩
    · exact mul_le_mul_of_nonneg_left hle hp.le
  have hlow : v ≤ c → s < 1 / 2 + η := fun hvc => by
    refine hcosmono (x := 1 / 2 + η)
        ⟨add_nonneg (by norm_num) hη.le, le_sub_iff_add_le'.1 (hη1.trans (by norm_num))⟩
        hs ?_
    rw [show π * (1 / 2 + η) = π * η + π / 2 by ring, Real.cos_add_pi_div_two]
    rw [hv, slowHeight] at hvc
    have : k - Real.cos (π * s) ≤ 0 := by
      by_contra! h0
      exact hvc.not_gt (lt_add_of_pos_right _ (mul_pos hε0 h0))
    exact hk3.trans_le (sub_nonpos.1 this)
  have hhigh : c ≤ v → 1 / 2 - η < s := fun hvc => by
    refine hcosmono hs (y := 1 / 2 - η) ⟨sub_nonneg.2 hη1, sub_le_iff_le_add.2
        (le_add_of_le_of_nonneg (by norm_num) hη.le)⟩ ?_
    rw [show π * (1 / 2 - η) = π / 2 - π * η by ring, Real.cos_pi_div_two_sub]
    rw [hv, slowHeight] at hvc
    have : 0 ≤ k - Real.cos (π * s) := by
      by_contra! h0
      exact hvc.not_gt (add_lt_of_le_of_neg le_rfl (mul_neg_of_pos_of_neg hε0 h0))
    exact (sub_nonneg.1 this).trans_lt hk4
  have hnorm : ∀ s ∈ Icc s₁ s₂, ∀ u : ℝ, ‖(r s : ℂ) * Complex.exp ((u : ℝ) * Complex.I)‖ = r s :=
    fun s hs u => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_of_le_of_lt (by norm_num) (h.radius_mem_domain s hs).1)]
  by_cases hin : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ F i₀ (s, stripHeight v) = A z
  · obtain ⟨z, hz1, hz2, hz⟩ := hin
    have hs12 := (h.eq_of_apply_eq i₀ _ ⟨hs, hu v⟩ z hz1 hz2 hz).2
    obtain rfl : r s * Complex.exp ((e * stripHeight v : ℝ) * Complex.I) = z := by
      refine hA ?_ ⟨lt_of_lt_of_le (by norm_num) hz1, hz2.trans_lt (by norm_num)⟩
          ((h.apply_eq s hs12 _ (hu v)).symm.trans hz)
      rw [mem_ofPred_eq, hnorm s hs12]
      exact h.radius_mem_domain s hs12
    rw [hnorm s hs12] at hz1 hz2
    rw [hz, annulusTwist_apply hA (by rw [hnorm s hs12]; exact lt_of_lt_of_le (by norm_num) hz1)
        (by rw [hnorm s hs12]; exact
        hz2.trans_lt (by norm_num))]
      at heq
    have hs12' := (h.eq_of_apply_eq i₀ _ ⟨hs', hu c⟩ _ (by rwa [norm_planeTwist, hnorm s hs12])
      (by rwa [norm_planeTwist, hnorm s hs12]) heq.symm).2
    rw [h.apply_eq s' hs12' _ (hu c)] at heq
    have heq' := hA (by
        rw [mem_ofPred_eq, norm_planeTwist, hnorm s hs12]
        exact h.radius_mem_domain s hs12) (by
        rw [mem_ofPred_eq, hnorm s' hs12']
        exact h.radius_mem_domain s' hs12') heq
    have hr : r s = r s' := by
      have := congrArg norm heq'
      rwa [norm_planeTwist, hnorm s hs12, hnorm s' hs12'] at this
    have hr0 : (r s : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le hz1 : 0 < r s).ne'
    obtain ⟨n, hn⟩ : ∃ n : ℤ, e * (stripHeight v - stripHeight c) = 2 * π * (σ s + n) := by
      rw [planeTwist, hnorm s hs12, ← hr, mul_left_comm, ← Complex.exp_add] at heq'
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hr0 heq')
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      simp only [hσ]
      linarith
    obtain ⟨h1, h2⟩ := abs_lt.1 hsmall
    rw [hn] at h1 h2
    have h3 : σ s + n < min (σ (1 / 2 - η)) (1 - σ (1 / 2 + η)) :=
      lt_of_mul_lt_mul_left h2 (by positivity)
    have h4 : -min (σ (1 / 2 - η)) (1 - σ (1 / 2 + η)) < σ s + n := by
      refine lt_of_mul_lt_mul_left (a := 2 * π) ?_ (by positivity)
      linarith
    have hmono : ∀ {x y : ℝ}, x ∈ Icc s₁ s₂ → y ∈ Icc s₁ s₂ → x ≤ y → σ x ≤ σ y :=
      fun hx hy hxy => Real.smoothTransition.monotone
          (sub_le_sub (h.monotoneOn hx hy hxy) (by norm_num))
    rcases lt_trichotomy v c with hvc | hvc | hvc
    · have h5 := hmono hs12 hb.1 (hlow hvc.le).le
      have h6 : σ s + n < 0 := by
        have := mul_neg_of_pos_of_neg h.pos (sub_neg.2 (strictMono_stripHeight hvc))
        rw [hn] at this
        exact neg_of_mul_neg_right this (by positivity)
      have h7 : (-1 : ℝ) < n := by linarith [min_le_right (σ (1 / 2 - η)) (1 - σ (1 / 2 + η))]
      have h8 : (0 : ℤ) ≤ n := by
        have : (-1 : ℤ) < n := by exact_mod_cast h7
        omega
      have h9 : (0 : ℝ) ≤ n := by exact_mod_cast h8
      exact h6.not_ge (add_nonneg (hσ0 s) h9)
    · have h5 := hmono ha.1 hs12 (hhigh hvc.ge).le
      have h6 := hmono hs12 hb.1 (hlow hvc.le).le
      have h7 : σ s + n = 0 := by
        rw [hvc, sub_self, mul_zero] at hn
        exact (mul_eq_zero.1 hn.symm).resolve_left (by positivity)
      have h8 : (-1 : ℤ) < n ∧ n < 0 := by
        constructor <;> have : (n : ℝ) = -σ s := by linarith
        · exact_mod_cast
            (neg_lt.2 (((neg_le_iff_add_nonneg.2 h7.ge).trans h6).trans_lt hσb) : (-1 : ℝ) < n)
        · exact_mod_cast ((lt_add_of_pos_left _ (hσa.trans_le h5)).trans_eq h7 : (n : ℝ) < 0)
      omega
    · have h5 := hmono ha.1 hs12 (hhigh hvc.le).le
      have h6 : 0 < σ s + n := by
        have := mul_pos h.pos (sub_pos.2 (strictMono_stripHeight hvc))
        rw [hn] at this
        exact pos_of_mul_pos_right this (by positivity)
      have h7 : (n : ℝ) < 0 := by linarith [min_le_left (σ (1 / 2 - η)) (1 - σ (1 / 2 + η))]
      have h8 : n ≤ -1 := by
        have : n < 0 := by exact_mod_cast h7
        omega
      have h9 : (n : ℝ) ≤ -1 := by exact_mod_cast h8
      exact h9.not_gt (neg_lt.2 ((neg_lt_iff_pos_add.2 h6).trans_le (hσ1 s)))
  · have h1 : annulusTwist A (F i₀ (s, stripHeight v)) = F i₀ (s, stripHeight v) :=
      annulusTwist_eq_self fun z hz1 hz2 hz => hin ⟨z, hz1, hz2, hz.symm⟩
    have h2 := hF ⟨hs, hu v⟩ ⟨hs', hu c⟩ (h1.symm.trans heq)
    have hvc : v = c := strictMono_stripHeight.injective (Prod.ext_iff.1 h2).2
    have h3 := hηr s (abs_le.2
        ⟨le_sub_iff_add_le'.2 (hhigh hvc.ge).le, sub_le_iff_le_add'.2 (hlow hvc.le).le⟩)
    refine hin ⟨_, ?_, ?_, h.apply_eq s h3.1 _ (hu v)⟩
    · rw [hnorm s h3.1]
      exact h3.2.1.le
    · rw [hnorm s h3.1]
      exact h3.2.2.le

end IsAnnulusStrip

end FurtherProofs.ContactClass
