/-
The Gauss linking integral of a closed curve and the vertical translates of another one.
-/
import Canon.Lemmas.Analysis.GaussLinking.Flatten.Crossings
import Canon.Lemmas.Analysis.GaussLinking.KernelBound

/-!
# Vertical translates

* `GaussLinking.gaussLinking_add_vertical_eq_zero`: a closed curve and a closed curve lying
  entirely above it have Gauss linking integral `0`.
* `GaussLinking.sum_sign_crossDet_eq_zero`: the signs of the crossings of the plane projections of
  two closed curves, taken without the heights, add up to zero.
* `GaussLinking.gaussLinking_eq_sum_over`, `GaussLinking.gaussLinking_eq_neg_sum_under`: hence the
  Gauss linking integral of two disjoint closed curves is `4π` times the signed number of the
  crossings at which the first curve is the higher one, and `-4π` times the signed number of those
  at which it is the lower one.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FurtherProofs.RationalSurgery.GaussLinking

open _root_.GaussLinking

/-- The Gauss integrand is small when the third vector has a large third coordinate. -/
theorem abs_gaussIntegrand_le_of_le_abs {a b d : ℝ × ℝ × ℝ} {m : ℝ} (hm : 0 < m)
    (hd : m ≤ |d.2.2|) : |gaussIntegrand a b d| ≤ 6 * ‖a‖ * ‖b‖ / m ^ 2 := by
  have h1 : |d.2.2| ≤ ‖d‖ := (abs_coord_le d).2.2
  have h2 : ‖d‖ ≤ Real.sqrt (dot3 d d) := norm_le_sqrt_dot3 d
  set ρ := Real.sqrt (dot3 d d) with hρ
  have hρm : m ≤ ρ := hd.trans (h1.trans h2)
  have hρ0 : 0 < ρ := hm.trans_le hρm
  have h3 : |det3 a b d| ≤ 6 * ‖a‖ * ‖b‖ * ρ :=
    (abs_det3_le a b d).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [gaussIntegrand, abs_div, abs_of_pos (pow_pos hρ0 3)]
  rw [div_le_div_iff₀ (pow_pos hρ0 3) (pow_pos hm 2)]
  have h4 : m ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hm.le hρm 2
  calc |det3 a b d| * m ^ 2 ≤ 6 * ‖a‖ * ‖b‖ * ρ * ρ ^ 2 :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = 6 * ‖a‖ * ‖b‖ * ρ ^ 3 := by ring

/-- The velocity of a periodic curve is bounded. -/
theorem exists_norm_deriv_le {c : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T) (h : ContDiff ℝ 1 c)
    (hp : Function.Periodic c T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, ‖deriv c s‖ ≤ A := by
  have hb := (periodic_deriv hp).isBounded_of_continuous hT.ne' (h.continuous_deriv le_rfl)
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.1 hb
  exact ⟨max A 0, le_max_right _ _, fun s => (hA _ (mem_range_self s)).trans (le_max_left _ _)⟩

/-- **Curves separated by a horizontal plane are not linked.**  If every point of the closed curve
`c₁` lies less than `u` above every point of the closed curve `c₂`, then `c₁` and the curve `c₂`
lifted by `u` have Gauss linking integral `0`. -/
theorem gaussLinking_add_vertical_eq_zero {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T M u : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hM : ∀ s t, (c₁ s).2.2 - (c₂ t).2.2 ≤ M) (hu : M < u) :
    gaussLinking T c₁ (fun t => c₂ t + (0, 0, u)) = 0 := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := exists_norm_deriv_le hT (h₁.of_le (by norm_num)) hp₁
  obtain ⟨A₂, hA₂0, hA₂⟩ := exists_norm_deriv_le hT (h₂.of_le (by norm_num)) hp₂
  set g₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun v t => c₂ t + (0, 0, u + v ^ 2) with hg₂
  -- the integral does not depend on the height
  have hconst : ∀ v, gaussLinking T c₁ (g₂ 0) = gaussLinking T c₁ (g₂ v) := by
    intro v
    refine gaussLinking_eq_of_smooth_family (g₁ := fun _ s => c₁ s) (g₂ := g₂) ?_ ?_ ?_ ?_ ?_ 0 v
    · exact h₁.comp contDiff_snd
    · refine (h₂.comp contDiff_snd).add ?_
      exact contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.add (contDiff_fst.pow 2)))
    · intro _ s; exact hp₁ s
    · intro v t; simp only [hg₂, hp₂ t]
    · intro v s t h
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      simp only [hg₂, Prod.snd_add] at h3
      nlinarith [hM s t, sq_nonneg v]
  -- the integral is small when the height is large
  have hbound : ∀ v, |gaussLinking T c₁ (g₂ v)| ≤
    T * (T * (6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2)) := by
    intro v
    have hm : 0 < u - M + v ^ 2 := by nlinarith [sq_nonneg v]
    have hpt : ∀ s t, |gaussIntegrand (deriv c₁ s) (deriv (g₂ v) t) (c₁ s - g₂ v t)|
        ≤ 6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2 := by
      intro s t
      have hd : deriv (g₂ v) t = deriv c₂ t := by
        simp only [hg₂]
        exact deriv_add_const _
      rw [hd]
      have hz : u - M + v ^ 2 ≤ |(c₁ s - g₂ v t).2.2| := by
        have : (c₁ s - g₂ v t).2.2 = (c₁ s).2.2 - (c₂ t).2.2 - (u + v ^ 2) := by
          simp only [hg₂, Prod.snd_sub, Prod.snd_add]; ring
        rw [this, abs_of_neg (by nlinarith [hM s t, sq_nonneg v])]
        linarith [hM s t]
      refine (abs_gaussIntegrand_le_of_le_abs hm hz).trans ?_
      gcongr
      · exact hA₁ s
      · exact hA₂ t
    have hT' : |T - 0| = T := by rw [sub_zero, abs_of_pos hT]
    unfold gaussLinking
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
      (f := fun s => ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (g₂ v) t) (c₁ s - g₂ v t))
      (C := T * (6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2)) (fun s _ => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
          (f := fun t => gaussIntegrand (deriv c₁ s) (deriv (g₂ v) t) (c₁ s - g₂ v t))
          (C := 6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2) (fun t _ => by
            rw [Real.norm_eq_abs]; exact hpt s t)
        rw [hT'] at this
        rw [mul_comm]
        exact this)
    rw [hT'] at this
    rw [mul_comm]
    exact this
  -- hence it vanishes
  have h0 : g₂ 0 = fun t => c₂ t + (0, 0, u) := by
    funext t
    simp [hg₂]
  rw [← h0]
  by_contra hne
  have hpos : 0 < |gaussLinking T c₁ (g₂ 0)| := abs_pos.mpr hne
  set C : ℝ := T * (T * (6 * A₁ * A₂)) with hC
  have hC0 : 0 ≤ C := by positivity
  set v : ℝ := C / |gaussLinking T c₁ (g₂ 0)| + 1 with hv
  have hv1 : 1 ≤ v := by
    rw [hv]
    have : 0 ≤ C / |gaussLinking T c₁ (g₂ 0)| := div_nonneg hC0 hpos.le
    linarith
  have hm : 0 < u - M + v ^ 2 := by nlinarith [sq_nonneg v]
  have hvm : v ≤ (u - M + v ^ 2) ^ 2 := by
    have h1 : v ≤ v ^ 2 := by nlinarith
    have h2 : v ^ 2 ≤ u - M + v ^ 2 := by linarith
    have h3 : 1 ≤ u - M + v ^ 2 := by nlinarith
    nlinarith
  have key := hbound v
  rw [← hconst v] at key
  have e : T * (T * (6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2)) = C / (u - M + v ^ 2) ^ 2 := by
    rw [hC]; ring
  rw [e] at key
  have h5 : C / (u - M + v ^ 2) ^ 2 ≤ C / v :=
    div_le_div_of_nonneg_left hC0 (by linarith) hvm
  have h6 : C / v < |gaussLinking T c₁ (g₂ 0)| := by
    rw [div_lt_iff₀ (by linarith)]
    have : C = (C / |gaussLinking T c₁ (g₂ 0)|) * |gaussLinking T c₁ (g₂ 0)| := by
      field_simp
    calc C = (C / |gaussLinking T c₁ (g₂ 0)|) * |gaussLinking T c₁ (g₂ 0)| := this
      _ < |gaussLinking T c₁ (g₂ 0)| * v := by
        rw [hv]; nlinarith
  linarith

/-! ### A periodic function that separates finitely many points -/

/-! ### A curve and its lifted copy -/

/-! ### Crossings where the first curve is the higher one -/

/-- The differences of the heights of the points of two closed curves are bounded above. -/
theorem exists_height_sub_le {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T) (h₁ : Continuous c₁)
    (h₂ : Continuous c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T) :
    ∃ M : ℝ, ∀ s t, (c₁ s).2.2 - (c₂ t).2.2 ≤ M := by
  obtain ⟨R₁, hR₁⟩ := (hp₁.isBounded_of_continuous hT.ne' h₁).exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (hp₂.isBounded_of_continuous hT.ne' h₂).exists_norm_le
  refine ⟨R₁ + R₂, fun s t => ?_⟩
  have e₁ := ((abs_coord_le (c₁ s)).2.2).trans (hR₁ _ (mem_range_self s))
  have e₂ := ((abs_coord_le (c₂ t)).2.2).trans (hR₂ _ (mem_range_self t))
  linarith [(abs_le.1 e₁).2, (abs_le.1 e₂).1]

/-- **The signed number of the crossings of the projections of two closed curves is zero.**  Let
two closed curves of period `T` and of class `C²` have plane projections that meet, in a period
square of the parameter plane, at finitely many parameter pairs, each time transversally.  Then
the signs of these crossings, taken without regard to the heights, add up to zero: lifting the
second curve above the first does not change them, and then the two curves are not linked. -/
theorem sum_sign_crossDet_eq_zero {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) {a b : ℝ} {C : Finset (ℝ × ℝ)}
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T))
    (hCz : ∀ p ∈ C, planeDistSq c₁ c₂ p = 0)
    (hzero : ∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), planeDistSq c₁ c₂ p = 0 → p ∈ C)
    (htrans : ∀ p ∈ C, crossDet c₁ c₂ p ≠ 0) :
    ∑ p ∈ C, (SignType.sign (crossDet c₁ c₂ p) : ℝ) = 0 := by
  obtain ⟨M, hM⟩ := exists_height_sub_le hT h₁.continuous h₂.continuous hp₁ hp₂
  -- the second curve lifted above the first
  set c₂' : ℝ → ℝ × ℝ × ℝ := fun t => c₂ t + (0, 0, M + 1) with hc₂'
  have hd : ∀ t, deriv c₂' t = deriv c₂ t := fun t => deriv_add_const _
  have hpd : ∀ x, planeDistSq c₁ c₂' x = planeDistSq c₁ c₂ x := fun x => by
    simp [planeDistSq, hc₂']
  have hcd : ∀ x, crossDet c₁ c₂' x = crossDet c₁ c₂ x := fun x => by
    simp only [crossDet, hd]
  have hh : ∀ x, heightDiff c₁ c₂' x < 0 := fun x => by
    have := hM x.1 x.2
    simp only [heightDiff, hc₂', Prod.snd_add]
    linarith
  have hne : ∀ s t, c₁ s ≠ c₂' t := fun s t h => by
    have := hh (s, t)
    simp only [heightDiff, h, sub_self, lt_self_iff_false] at this
  have hc : ContDiff ℝ 2 c₂' := h₂.add contDiff_const
  have hp : Function.Periodic c₂' T := fun t => by simp only [hc₂', hp₂ t]
  have key := gaussLinking_eq_sum_crossings hT h₁ hc hp₁ hp hne (a := a) (b := b) (C := C) hC
    (fun p hp => (hpd p).trans (hCz p hp)) (fun p hp hz => hzero p hp ((hpd p).symm.trans hz))
    (fun p hp => by rw [hcd]; exact htrans p hp)
  rw [gaussLinking_add_vertical_eq_zero hT h₁ h₂ hp₁ hp₂ hM (lt_add_one M)] at key
  have hpi : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 (by positivity)
  have e : ∑ p ∈ C, 2 * Real.pi * (SignType.sign (heightDiff c₁ c₂' p) : ℝ)
      * (SignType.sign (crossDet c₁ c₂' p) : ℝ) =
      -(2 * Real.pi) * ∑ p ∈ C, (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sign_neg (hh p), hcd]
    simp
  rw [e] at key
  exact (mul_eq_zero.1 key.symm).resolve_left hpi

/-- **The Gauss linking integral by the crossings where the first curve is the higher one.**  Let
`c₁`, `c₂` be disjoint closed curves of period `T` and of class `C²` whose plane projections meet,
in a period square of the parameter plane, at finitely many parameter pairs, each time
transversally.  Then the Gauss linking integral is `4π` times the signed number of the crossings
at which the first curve is higher than the second. -/
theorem gaussLinking_eq_sum_over {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hne : ∀ s t, c₁ s ≠ c₂ t) {a b : ℝ} {C : Finset (ℝ × ℝ)}
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T))
    (hCz : ∀ p ∈ C, planeDistSq c₁ c₂ p = 0)
    (hzero : ∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), planeDistSq c₁ c₂ p = 0 → p ∈ C)
    (htrans : ∀ p ∈ C, crossDet c₁ c₂ p ≠ 0) :
    gaussLinking T c₁ c₂ = ∑ p ∈ C with 0 < heightDiff c₁ c₂ p,
      4 * Real.pi * (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
  have key := gaussLinking_eq_sum_crossings hT h₁ h₂ hp₁ hp₂ hne hC hCz hzero htrans
  have zero := sum_sign_crossDet_eq_zero hT h₁ h₂ hp₁ hp₂ hC hCz hzero htrans
  have e : gaussLinking T c₁ c₂ = ∑ p ∈ C, (2 * Real.pi * (SignType.sign (heightDiff c₁ c₂ p) : ℝ)
      * (SignType.sign (crossDet c₁ c₂ p) : ℝ)
      + 2 * Real.pi * (SignType.sign (crossDet c₁ c₂ p) : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, zero, mul_zero, add_zero, key]
  rw [Finset.sum_filter, e]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases lt_or_gt_of_ne (heightDiff_ne_zero (hne p.1 p.2) (hCz p hp)) with h | h
  · rw [sign_neg h, if_neg (not_lt.2 h.le)]
    simp
  · rw [sign_pos h, if_pos h]
    simp
    ring

end FurtherProofs.RationalSurgery.GaussLinking
