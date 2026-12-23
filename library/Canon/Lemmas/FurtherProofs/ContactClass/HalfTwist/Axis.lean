/-
The arc in the chart about it is the real axis.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Chart

/-!
# The axis of the chart about an arc

An arc of a page that runs straight into the binding can be continued straight beyond the binding,
into the opposite page.  In the chart about the arc the continued arc is the real axis at the time
`0`.

## Main definitions

* `HalfTwist.longArc`: the continued arc.

## Main results

* `HalfTwist.mem_longArc_iff`: its points in the chart.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- Near `ζ = 1` the real values of the map `endMap` on its line are those of the real axis. -/
theorem eq_zero_of_endMap {t k r : ℝ} {ζ : ℂ} (hζ : 0 < (ratio ζ).re) (hk : k ≠ 0)
    (ht : t + 2 * (1 + ζ).arg = 0) (h : (k : ℂ) * ((ζ - 1) / (ζ + 1)) = r) :
    t = 0 ∧ ζ.im = 0 := by
  have hre := re_pos_of_re_ratio_pos hζ
  have hne : ζ + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  have h1 : (k : ℂ) * (ζ - 1) = r * (ζ + 1) := by
    rw [← h]
    field_simp
  have h2 := congrArg Complex.im h1
  have h3 := congrArg Complex.re h1
  simp at h2 h3
  have him : ζ.im = 0 := by
    rcases h2 with h2 | h2
    · rw [h2] at h3
      exact absurd (show r = 0 by nlinarith) (by
        rintro rfl
        exact hk h2)
    · exact h2
  refine ⟨?_, him⟩
  have harg : (1 + ζ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [him]⟩
  rw [harg] at ht
  linarith

/-- The map near `ζ = 1` on the real axis. -/
theorem endMap_ofReal (a b k : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    endMap a b k (0, (x : ℂ)) = (a, ((k * ((x - 1) / (x + 1)) : ℝ) : ℂ)) := by
  have harg : (1 + (x : ℂ)).arg = 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.arg_ofReal_of_nonneg (by linarith)
  refine Prod.ext ?_ ?_
  · simp [endMap, harg]
  · simp [endMap, harg]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- An arc with both ends on the binding, continued straight beyond its ends. -/
def longArc (T : Knot.Tube L) (f : ℝ → M) (j₁ j₀ : Fin n) (t₁ t₀ : ℝ) : Set M :=
  f '' Icc 0 1 ∪ ((fun r : ℝ => T j₁ (t₁, (r : ℂ))) '' Ioi 0 ∪
    (fun r : ℝ => T j₀ (t₀, (r : ℂ))) '' Ioi 0)

/-- **The continued arc in the chart about an arc** is the real axis at the time `0`. -/
theorem mem_longArc_iff (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} (h : IsStripSystem π T δ F) (i : κ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 4) {Φ : ℝ × ℂ → M} {j₁ j₀ : Fin n} {t₁ t₀ c₁ c₀ k₁ k₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₀ : 0 < k₀) (hinj : InjOn Φ largeBox)
    (hoff : ∀ p ∈ largeBox, p.2 ≠ 1 → p.2 ≠ -1 →
      π (Φ p) * ‖(1 + p.2) * (1 - p.2)‖ = Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1))
    (h₁ : ∀ p ∈ largeBox, η ≤ (ratio p.2).re → Φ p = T j₁ (endMap t₁ c₁ k₁ p))
    (h₀ : ∀ p ∈ largeBox, (ratio p.2).re ≤ -η → Φ p = T j₀ (endMap t₀ c₀ k₀ (p.1, -p.2)))
    (hend : ∀ u ∈ Icc (-1 : ℝ) 1, F i (1, u) = L j₁ (t₁ + c₁ * u) ∧ F i (0, u) = L j₀ (t₀ - c₀ * u))
    (hx : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo (-1 : ℝ) 1, Φ (0, (x : ℂ)) = F i (u, 0))
    (hu : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, Φ (0, (x : ℂ)) = F i (u, 0))
    {p : ℝ × ℂ} (hp : p ∈ largeBox) :
    Φ p ∈ longArc T (fun u => F i (u, 0)) j₁ j₀ t₁ t₀ ↔ p.1 = 0 ∧ p.2.im = 0 := by
  have hbox : ∀ x : ℝ, |x| < 9 / 2 → ((0, (x : ℂ)) : ℝ × ℂ) ∈ largeBox := fun x hx =>
    ⟨by norm_num, mem_ball_zero_iff.2 (by rwa [Complex.norm_real, Real.norm_eq_abs])⟩
  have hq : ∀ x : ℝ, 1 ≤ x → x < 9 / 2 → η ≤ (ratio x).re := fun x h1 h2 => by
    refine hη'.trans (quarter_le_re_ratio ?_)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonpos (by linarith), Real.norm_of_nonneg (by linarith)]
    linarith
  -- the real axis beyond the ends
  have hpos : ∀ x : ℝ, 1 ≤ x → x < 9 / 2 →
      Φ (0, (x : ℂ)) = T j₁ (t₁, ((k₁ * ((x - 1) / (x + 1)) : ℝ) : ℂ)) := fun x hx1 hx2 => by
    rw [h₁ _ (hbox x (abs_lt.2 ⟨by linarith, hx2⟩)) (hq x hx1 hx2), endMap_ofReal _ _ _ hx1]
  have hneg : ∀ x : ℝ, 1 ≤ x → x < 9 / 2 →
      Φ (0, ((-x : ℝ) : ℂ)) = T j₀ (t₀, ((k₀ * ((x - 1) / (x + 1)) : ℝ) : ℂ)) := fun x hx1 hx2 => by
    have h2 := hq x hx1 hx2
    rw [h₀ _ (hbox (-x) (by rw [abs_neg]; exact abs_lt.2 ⟨by linarith, hx2⟩)) (by
      rw [Complex.ofReal_neg, ratio_neg, Complex.neg_re]
      linarith)]
    dsimp only
    rw [Complex.ofReal_neg, neg_neg, endMap_ofReal _ _ _ hx1]
  have hone : Φ (0, ((1 : ℝ) : ℂ)) = F i (1, 0) := by
    rw [hpos 1 le_rfl (by norm_num), (hend 0 (by simp)).1, ← T.core]
    simp
  have hmone : Φ (0, ((-1 : ℝ) : ℂ)) = F i (0, 0) := by
    rw [hneg 1 le_rfl (by norm_num), (hend 0 (by simp)).2, ← T.core]
    simp
  have hreal : ∀ x : ℝ, |x| < 9 / 2 → Φ p = Φ (0, (x : ℂ)) → p.1 = 0 ∧ p.2.im = 0 :=
    fun x hx he => by
      rw [hinj hp (hbox x hx) he]
      exact ⟨rfl, Complex.ofReal_im x⟩
  have ht := abs_lt.2 hp.1
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  -- the second coordinate of the strip near the ends
  have hv : ∀ ζ : ℂ, (p.1 + 2 * (1 + ζ).arg) / 16 ∈ Icc (-1 : ℝ) 1 := fun ζ => by
    have h2 := Complex.abs_arg_le_pi (1 + ζ)
    rw [abs_le] at h2
    rw [abs_lt] at ht
    constructor <;> linarith [h2.1, h2.2, ht.1, ht.2]
  have hv' : ∀ ζ : ℂ, -((p.1 + 2 * (1 + ζ).arg) / 16) ∈ Icc (-1 : ℝ) 1 := fun ζ =>
    ⟨neg_le_neg (hv ζ).2, neg_le.1 (hv ζ).1⟩
  -- between the ends the opposite page is not met
  have hmid : ∀ j t, ∀ r : ℝ, 0 < r → Φ p = T j (t, (r : ℂ)) → p.2 ≠ 1 → p.2 ≠ -1 →
      η ≤ |(ratio p.2).re| := by
    intro j t r hr he h1 h2
    by_contra! h3
    have h4 := abs_turn_lt (h3.trans_le hη') (mem_ball_zero_iff.1 hp.2)
    have h5 := hoff p hp h1 h2
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have h6 : ‖(1 + p.2) * (1 - p.2)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (mul_ne_zero (add_one_ne_zero h2) (one_sub_ne_zero h1))
    rw [he, hπ j t _ hr', Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr', one_mul,
      show p.2 ^ 2 - 1 = -((1 + p.2) * (1 - p.2)) by ring] at h5
    nth_rewrite 2 [one_add_mul_one_sub] at h5
    have h7 : Complex.exp ((p.1 + turn p.2 : ℝ) * Complex.I) = -1 := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h8 : ((‖(1 + p.2) * (1 - p.2)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h6
      refine mul_left_cancel₀ h8 ?_
      linear_combination h5
    have h9 := congrArg Complex.arg h7
    have h10 := abs_lt.1 (lt_of_le_of_lt (abs_add_le p.1 (turn p.2))
      (show |p.1| + |turn p.2| < Real.pi by linarith))
    rw [Complex.arg_exp_mul_I, Complex.arg_neg_one,
      (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [h10.1], by linarith [h10.2]⟩] at h9
    linarith [h10.2]
  -- off the binding the two lines are not met
  have hline : ∀ j t, ∀ r : ℝ, 0 < r → Φ p = T j (t, (r : ℂ)) → p.2 ≠ 1 ∧ p.2 ≠ -1 := by
    intro j t r hr he
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    constructor <;> intro h1
    · have h2 := h₁ p hp (by rw [h1]; exact_mod_cast hq 1 le_rfl (by norm_num))
      refine hr' ((T.injective (he.symm.trans h2)).2.1.trans ?_)
      simp [h1]
    · have h2 := h₀ p hp (by
        rw [h1, ratio_neg, Complex.neg_re]
        exact neg_le_neg (by exact_mod_cast hq 1 le_rfl (by norm_num)))
      refine hr' ((T.injective (he.symm.trans h2)).2.1.trans ?_)
      simp [h1]
  have hper : ∀ j t (m : ℤ), L j (t + m * (2 * Real.pi)) = L j t := fun j t m =>
    (L.periodic j).int_mul m t
  have hI : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → ((1, u) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun h => ⟨by simp, h⟩
  have hI' : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → ((0, u) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun h => ⟨by simp, h⟩
  constructor
  · rintro (⟨u, hu', he⟩ | ⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · rcases hu'.1.eq_or_lt with rfl | h1
      · exact hreal (-1) (by norm_num) (by rw [hmone]; exact he.symm)
      · rcases hu'.2.eq_or_lt with h2 | h2
        · exact hreal 1 (by norm_num) (by rw [hone, ← h2]; exact he.symm)
        · obtain ⟨x, hx1, hx2⟩ := hx u ⟨h1, h2⟩
          exact hreal x (abs_lt.2 ⟨by linarith [hx1.1], by linarith [hx1.2]⟩) (by
            rw [hx2]
            exact he.symm)
    · obtain ⟨hn1, hn2⟩ := hline _ _ r hr he.symm
      rcases le_abs.1 (hmid _ _ r hr he.symm hn1 hn2) with h1 | h1
      · obtain ⟨-, hw, m, hm⟩ := T.injective (he.trans (h₁ p hp h1))
        have h2 : F i (1, (p.1 + 2 * (1 + p.2).arg) / 16) = F i (1, 0) := by
          rw [(hend _ (hv p.2)).1, (hend 0 (by simp)).1, mul_zero, add_zero, ← hper j₁ _ m]
          congr 1
          linarith
        have h3 := congrArg Prod.snd (h.injOn i (hI (hv p.2)) (hI (by simp)) h2)
        have h4 : p.1 + 2 * (1 + p.2).arg = 0 := by
          dsimp only at h3
          linarith
        rw [h4, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hw
        exact eq_zero_of_endMap (by linarith) hk₁.ne' h4 hw.symm
      · obtain ⟨hj, -, m, hm⟩ := T.injective (he.trans (h₀ p hp (by linarith)))
        have h2 : F i (0, -((p.1 + 2 * (1 + -p.2).arg) / 16)) = F i (1, 0) := by
          rw [(hend _ (hv' (-p.2))).2, (hend 0 (by simp)).1, mul_zero, add_zero, hj, ← hper j₀ _ m]
          congr 1
          linarith
        have h3 := congrArg Prod.fst (h.injOn i (hI' (hv' (-p.2))) (hI (by simp)) h2)
        norm_num at h3
    · obtain ⟨hn1, hn2⟩ := hline _ _ r hr he.symm
      rcases le_abs.1 (hmid _ _ r hr he.symm hn1 hn2) with h1 | h1
      · obtain ⟨hj, -, m, hm⟩ := T.injective (he.trans (h₁ p hp h1))
        have h2 : F i (1, (p.1 + 2 * (1 + p.2).arg) / 16) = F i (0, 0) := by
          rw [(hend _ (hv p.2)).1, (hend 0 (by simp)).2, mul_zero, sub_zero, hj, ← hper j₁ _ m]
          congr 1
          linarith
        have h3 := congrArg Prod.fst (h.injOn i (hI (hv p.2)) (hI' (by simp)) h2)
        norm_num at h3
      · obtain ⟨-, hw, m, hm⟩ := T.injective (he.trans (h₀ p hp (by linarith)))
        have h2 : F i (0, -((p.1 + 2 * (1 + -p.2).arg) / 16)) = F i (0, 0) := by
          rw [(hend _ (hv' (-p.2))).2, (hend 0 (by simp)).2, mul_zero, sub_zero, ← hper j₀ _ m]
          congr 1
          linarith
        have h3 := congrArg Prod.snd (h.injOn i (hI' (hv' (-p.2))) (hI' (by simp)) h2)
        have h4 : p.1 + 2 * (1 + -p.2).arg = 0 := by
          dsimp only at h3
          linarith
        rw [h4, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hw
        have h5 := eq_zero_of_endMap (ζ := -p.2) (by
          rw [ratio_neg, Complex.neg_re]
          linarith) hk₀.ne' h4 hw.symm
        exact ⟨h5.1, by simpa using h5.2⟩
  · rintro ⟨hp1, hp2⟩
    have hpx : p = (0, ((p.2.re : ℝ) : ℂ)) := Prod.ext hp1 (Complex.ext rfl (by simp [hp2]))
    have hx2 := abs_lt.1 ((Complex.abs_re_le_norm p.2).trans_lt (mem_ball_zero_iff.1 hp.2))
    rw [hpx]
    rcases lt_trichotomy p.2.re 1 with h1 | h1 | h1
    · rcases lt_trichotomy p.2.re (-1) with h2 | h2 | h2
      · have h3 := hneg (-p.2.re) (by linarith) (by linarith [hx2.1])
        rw [neg_neg] at h3
        exact Or.inr (Or.inr ⟨_, mul_pos hk₀ (div_pos (by linarith) (by linarith)), h3.symm⟩)
      · rw [h2, hmone]
        exact Or.inl ⟨0, by simp, rfl⟩
      · obtain ⟨u, hu1, hu2⟩ := hu _ ⟨h2, h1⟩
        exact Or.inl ⟨u, Ioo_subset_Icc_self hu1, hu2.symm⟩
    · rw [h1, hone]
      exact Or.inl ⟨1, by simp, rfl⟩
    · exact Or.inr (Or.inl ⟨_, mul_pos hk₁ (div_pos (by linarith) (by linarith)),
        (hpos _ h1.le hx2.2).symm⟩)

end FurtherProofs.ContactClass.HalfTwist
