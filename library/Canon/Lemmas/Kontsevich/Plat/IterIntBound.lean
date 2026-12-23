/-
Bounds for iterated integrals of words, and the effect of a perturbation of the forms.
-/
import Canon.Lemmas.Kontsevich.Invariance.IteratedIntegral

/-!
# Bounds and perturbations of iterated integrals

The iterated integral from `b` to `a` of a word of `m` letters in integrable functions `g q`
whose absolute values have integrals at most `Λ` is at most `Λ ^ m` in absolute value
(`Kontsevich.Plat.norm_iterInt_le`).  If the functions `g q` and `h q` differ by functions whose
absolute values have integrals at most `η`, the iterated integrals of a word of `m` letters
differ by at most `m η (Λ + η) ^ (m - 1)` (`Kontsevich.Plat.norm_iterInt_sub_le`): this is the
`L¹` perturbation bound for the holonomy of a connection on an interval, word by word.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

variable {Q : Type*}

/-- The iterated integrals of integrable functions are continuous in the upper limit. -/
theorem continuousOn_iterInt_uIcc {g : Q → ℝ → ℂ} {a b : ℝ}
    (hg : ∀ q, IntervalIntegrable (g q) volume b a) (w : List Q) :
    ContinuousOn (fun s => iterInt g w s b) (uIcc b a) := by
  induction w with
  | nil => exact continuousOn_const
  | cons q w ih =>
    have hint : IntervalIntegrable (fun s => g q s * iterInt g w s b) volume b a :=
      (hg q).mul_continuousOn ih
    exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc

/-- The integrand of the iterated integral of a word with a first letter is integrable. -/
theorem intervalIntegrable_iterInt_cons {g : Q → ℝ → ℂ} {a b : ℝ}
    (hg : ∀ q, IntervalIntegrable (g q) volume b a) (q : Q) (w : List Q) :
    IntervalIntegrable (fun s => g q s * iterInt g w s b) volume b a :=
  (hg q).mul_continuousOn (continuousOn_iterInt_uIcc hg w)

/-- The integrals over a part `[b, s]` of `[b, a]` of the absolute value of a function. -/
theorem integral_norm_le_of_mem_Icc {f : ℝ → ℂ} {a b s : ℝ}
    (hf : IntervalIntegrable f volume b a) (hs : s ∈ Icc b a) :
    ∫ t in b..s, ‖f t‖ ≤ ∫ t in b..a, ‖f t‖ :=
  intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hf.norm

/-- **Bound for iterated integrals.**  If the absolute values of the functions `g q` have
integrals at most `Λ` over `[b, a]`, the iterated integral of a word of `m` letters from `b`
to any point of `[b, a]` is at most `Λ ^ m` in absolute value. -/
theorem norm_iterInt_le {g : Q → ℝ → ℂ} {a b : ℝ} {Λ : ℝ}
    (hg : ∀ q, IntervalIntegrable (g q) volume b a)
    (hΛ : ∀ q, ∫ s in b..a, ‖g q s‖ ≤ Λ) (w : List Q) {s : ℝ} (hs : s ∈ Icc b a) :
    ‖iterInt g w s b‖ ≤ Λ ^ w.length := by
  have hab : b ≤ a := hs.1.trans hs.2
  induction w generalizing s with
  | nil => simp [iterInt_nil]
  | cons q w ih =>
    have hΛ0 : 0 ≤ Λ := le_trans (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)
      (hΛ q)
    have hsub : uIcc b s ⊆ uIcc b a := by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hs.2
    have hgs : IntervalIntegrable (g q) volume b s := (hg q).mono_set hsub
    rw [iterInt_cons, List.length_cons, pow_succ']
    calc ‖∫ t in b..s, g q t * iterInt g w t b‖
        ≤ ∫ t in b..s, ‖g q t‖ * Λ ^ w.length := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1
            (Filter.Eventually.of_forall fun t ht => ?_) (hgs.norm.mul_const _)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ih ⟨ht.1.le, ht.2.trans hs.2⟩) (norm_nonneg _)
      _ = (∫ t in b..s, ‖g q t‖) * Λ ^ w.length := intervalIntegral.integral_mul_const _ _
      _ ≤ Λ * Λ ^ w.length :=
          mul_le_mul_of_nonneg_right ((integral_norm_le_of_mem_Icc (hg q) hs).trans (hΛ q))
            (pow_nonneg hΛ0 _)

/-- **The `L¹` perturbation bound for iterated integrals.**  If the absolute values of the
functions `h q` have integrals at most `Λ` over `[b, a]` and those of the differences
`g q - h q` have integrals at most `η`, the iterated integrals of a word of `m` letters in the
functions `g` and in the functions `h`, from `b` to any point of `[b, a]`, differ by at most
`m η (Λ + η) ^ (m - 1)`. -/
theorem norm_iterInt_sub_le {g h : Q → ℝ → ℂ} {a b : ℝ} {Λ η : ℝ}
    (hg : ∀ q, IntervalIntegrable (g q) volume b a)
    (hh : ∀ q, IntervalIntegrable (h q) volume b a)
    (hΛ : ∀ q, ∫ s in b..a, ‖h q s‖ ≤ Λ) (hη : ∀ q, ∫ s in b..a, ‖g q s - h q s‖ ≤ η)
    (w : List Q) {s : ℝ} (hs : s ∈ Icc b a) :
    ‖iterInt g w s b - iterInt h w s b‖ ≤ w.length * η * (Λ + η) ^ (w.length - 1) := by
  have hab : b ≤ a := hs.1.trans hs.2
  induction w generalizing s with
  | nil => simp [iterInt_nil]
  | cons q w ih =>
    have hΛ0 : 0 ≤ Λ := le_trans (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)
      (hΛ q)
    have hη0 : 0 ≤ η := le_trans (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)
      (hη q)
    -- the functions `g` have integrals at most `Λ + η`
    have hgΛ : ∀ q, ∫ t in b..a, ‖g q t‖ ≤ Λ + η := fun q => by
      have h1 : ∫ t in b..a, ‖g q t‖ ≤ ∫ t in b..a, (‖h q t‖ + ‖g q t - h q t‖) :=
        intervalIntegral.integral_mono_on hab (hg q).norm ((hh q).norm.add ((hg q).sub (hh q)).norm)
          fun t _ => by
            have := norm_add_le (h q t) (g q t - h q t)
            rwa [add_sub_cancel] at this
      rw [intervalIntegral.integral_add (hh q).norm ((hg q).sub (hh q)).norm] at h1
      exact h1.trans (add_le_add (hΛ q) (hη q))
    have hsub : uIcc b s ⊆ uIcc b a := by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hs.2
    have hgs : ∀ q, IntervalIntegrable (g q) volume b s := fun q => (hg q).mono_set hsub
    have hhs : ∀ q, IntervalIntegrable (h q) volume b s := fun q => (hh q).mono_set hsub
    have hi1 : IntervalIntegrable (fun t => g q t * iterInt g w t b) volume b s :=
      (intervalIntegrable_iterInt_cons hg q w).mono_set hsub
    have hi2 : IntervalIntegrable (fun t => h q t * iterInt h w t b) volume b s :=
      (intervalIntegrable_iterInt_cons hh q w).mono_set hsub
    have hi3 : IntervalIntegrable (fun t => (g q t - h q t) * iterInt g w t b) volume b s :=
      (((hg q).sub (hh q)).mul_continuousOn (continuousOn_iterInt_uIcc hg w)).mono_set hsub
    have hi4 : IntervalIntegrable
        (fun t => h q t * (iterInt g w t b - iterInt h w t b)) volume b s :=
      ((hh q).mul_continuousOn ((continuousOn_iterInt_uIcc hg w).sub
        (continuousOn_iterInt_uIcc hh w))).mono_set hsub
    have hsplit : iterInt g (q :: w) s b - iterInt h (q :: w) s b =
        (∫ t in b..s, (g q t - h q t) * iterInt g w t b) +
          ∫ t in b..s, h q t * (iterInt g w t b - iterInt h w t b) := by
      rw [iterInt_cons, iterInt_cons, ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_add hi3 hi4]
      exact intervalIntegral.integral_congr fun t _ => by ring
    have hb1 : ‖∫ t in b..s, (g q t - h q t) * iterInt g w t b‖ ≤ η * (Λ + η) ^ w.length := by
      calc ‖∫ t in b..s, (g q t - h q t) * iterInt g w t b‖
          ≤ ∫ t in b..s, ‖g q t - h q t‖ * (Λ + η) ^ w.length := by
            refine intervalIntegral.norm_integral_le_of_norm_le hs.1
              (Filter.Eventually.of_forall fun t ht => ?_)
              (((hgs q).sub (hhs q)).norm.mul_const _)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (norm_iterInt_le hg hgΛ w ⟨ht.1.le, ht.2.trans hs.2⟩) (norm_nonneg _)
        _ = (∫ t in b..s, ‖g q t - h q t‖) * (Λ + η) ^ w.length :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ η * (Λ + η) ^ w.length :=
            mul_le_mul_of_nonneg_right
              ((integral_norm_le_of_mem_Icc ((hg q).sub (hh q)) hs).trans (hη q))
              (pow_nonneg (add_nonneg hΛ0 hη0) _)
    have hb2 : ‖∫ t in b..s, h q t * (iterInt g w t b - iterInt h w t b)‖ ≤
        Λ * (w.length * η * (Λ + η) ^ (w.length - 1)) := by
      calc ‖∫ t in b..s, h q t * (iterInt g w t b - iterInt h w t b)‖
          ≤ ∫ t in b..s, ‖h q t‖ * (w.length * η * (Λ + η) ^ (w.length - 1)) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hs.1
              (Filter.Eventually.of_forall fun t ht => ?_) ((hhs q).norm.mul_const _)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ih ⟨ht.1.le, ht.2.trans hs.2⟩) (norm_nonneg _)
        _ = (∫ t in b..s, ‖h q t‖) * (w.length * η * (Λ + η) ^ (w.length - 1)) :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ Λ * (w.length * η * (Λ + η) ^ (w.length - 1)) :=
            mul_le_mul_of_nonneg_right ((integral_norm_le_of_mem_Icc (hh q) hs).trans (hΛ q))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη0)
                (pow_nonneg (add_nonneg hΛ0 hη0) _))
    -- `Λ (Λ + η) ^ (m - 1) ≤ (Λ + η) ^ m`, also for `m = 0` since then the factor `m` vanishes
    have hb3 : Λ * (w.length * η * (Λ + η) ^ (w.length - 1)) ≤
        w.length * η * (Λ + η) ^ w.length := by
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · rw [h0]; simp
      · have e : (Λ + η) ^ w.length = (Λ + η) * (Λ + η) ^ (w.length - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [e]
        have hP : 0 ≤ (w.length : ℝ) * η * (Λ + η) ^ (w.length - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη0) (pow_nonneg (add_nonneg hΛ0 hη0) _)
        nlinarith [mul_nonneg hη0 hP]
    rw [hsplit, List.length_cons, Nat.add_sub_cancel]
    calc ‖(∫ t in b..s, (g q t - h q t) * iterInt g w t b) +
          ∫ t in b..s, h q t * (iterInt g w t b - iterInt h w t b)‖
        ≤ η * (Λ + η) ^ w.length + w.length * η * (Λ + η) ^ w.length :=
          (norm_add_le _ _).trans (add_le_add hb1 (hb2.trans hb3))
      _ = ((w.length + 1 : ℕ) : ℝ) * η * (Λ + η) ^ w.length := by push_cast; ring

end Plat

end Kontsevich

end
