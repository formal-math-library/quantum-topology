import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Arcs
import Canon.Published3.Braid.ClockwiseArc

/-!
# Clockwise arcs of a link

The proofs describe the clockwise arcs of a link by the signs of the slopes of the angular momentum
at the two ends, the published notion by simple zeros.  They are the same arcs, after the change of
parameter `t ↦ 2πt` between the two descriptions of a link.
-/

noncomputable section

open Real Set Filter Topology

namespace Published3.Links.ClockwiseArc

variable {m : ℕ} (L : Canon.Link) (e : Fin m ≃ Fin L.numComponents) (i : Fin m)

/-- The angular momentum of a link in its two descriptions. -/
theorem angularMomentum_ofPeriodOne (t : ℝ) :
    angularMomentum (Knot.Link.ofPeriodOne L e) i t =
      (2 * π)⁻¹ * L.turn (e i) ((2 * π)⁻¹ * t) := by
  have hd : deriv (Knot.Link.ofPeriodOne L e i) t =
      (2 * π)⁻¹ • deriv (L.curve (e i)) ((2 * π)⁻¹ * t) :=
    Knot.Link.deriv_curve_comp_const_mul (L.curve (e i)) _ t
  have hs : deriv (L.shadow (e i)) ((2 * π)⁻¹ * t) =
      (deriv (L.curve (e i)) ((2 * π)⁻¹ * t) 0, deriv (L.curve (e i)) ((2 * π)⁻¹ * t) 1) := by
    have h := ((L.smooth (e i)).differentiable (by simp) ((2 * π)⁻¹ * t)).hasDerivAt
    exact (HasDerivAt.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt _ h)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt _ h)).deriv
  unfold angularMomentum Canon.Link.turn Canon.Link.planeCross
  rw [hd, hs]
  simp only [Knot.Link.ofPeriodOne_apply, PiLp.smul_apply, smul_eq_mul, Canon.Link.shadow]
  ring

/-- A function that is negative after a zero has no positive slope there. -/
theorem slope_nonpos {f : ℝ → ℝ} {f' a b : ℝ} (hf : HasDerivAt f f' a) (hab : a < b)
    (ha : f a = 0) (h : ∀ t ∈ Ioo a b, f t < 0) : f' ≤ 0 := by
  refine le_of_tendsto (hf.tendsto_slope.mono_left (nhdsWithin_mono (s := Ioi a) a
    fun t ht => ne_of_gt ht)) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [slope_def_field, ha, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (h t ht).le (sub_pos.2 ht.1).le

/-- A function that is negative before a zero has no negative slope there. -/
theorem slope_nonneg {f : ℝ → ℝ} {f' a b : ℝ} (hf : HasDerivAt f f' b) (hab : a < b)
    (hb : f b = 0) (h : ∀ t ∈ Ioo a b, f t < 0) : 0 ≤ f' := by
  refine ge_of_tendsto (hf.tendsto_slope.mono_left (nhdsWithin_mono (s := Iio b) b
    fun t ht => ne_of_lt ht)) ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field, hb, sub_zero]
  exact div_nonneg_of_nonpos (h t ht).le (sub_neg.2 ht.2).le

/-- **Clockwise arcs of a link are the same in the two descriptions.** -/
theorem isClockwiseArc_iff (a b : ℝ) :
    Canon.Braiding.IsClockwiseArc L (e i) a b ↔
      IsClockwiseArc (Knot.Link.ofPeriodOne L e) i (2 * π * a) (2 * π * b) := by
  have hp : 0 < 2 * π := two_pi_pos
  have hi : 0 < (2 * π)⁻¹ := inv_pos.2 hp
  have hf : angularMomentum (Knot.Link.ofPeriodOne L e) i =
      fun t => (2 * π)⁻¹ * L.turn (e i) ((2 * π)⁻¹ * t) :=
    funext (angularMomentum_ofPeriodOne L e i)
  have h0 : ∀ t, angularMomentum (Knot.Link.ofPeriodOne L e) i (2 * π * t) =
      (2 * π)⁻¹ * L.turn (e i) t := fun t => by
    rw [angularMomentum_ofPeriodOne, inv_mul_cancel_left₀ hp.ne']
  have h1 : ∀ t, deriv (angularMomentum (Knot.Link.ofPeriodOne L e) i) (2 * π * t) =
      (2 * π)⁻¹ * ((2 * π)⁻¹ * deriv (L.turn (e i)) t) := fun t => by
    rw [hf, deriv_const_mul_field, deriv_comp_mul_left, inv_mul_cancel_left₀ hp.ne', smul_eq_mul]
  constructor
  · intro h
    refine ⟨mul_lt_mul_of_pos_left h.lt hp, fun t ht => ?_, ?_⟩
    · rw [angularMomentum_ofPeriodOne]
      exact mul_neg_of_pos_of_neg hi (h.neg _ ⟨(lt_inv_mul_iff₀ hp).2 ht.1,
        (inv_mul_lt_iff₀ hp).2 ht.2⟩)
    · rintro t (rfl | rfl)
      · rw [h0, h1, (L.hasDerivAt_turn _ _).deriv, h.left_eq, mul_zero]
        exact ⟨rfl, mul_ne_zero hi.ne' (mul_ne_zero hi.ne' h.left_slope.ne)⟩
      · rw [h0, h1, (L.hasDerivAt_turn _ _).deriv, h.right_eq, mul_zero]
        exact ⟨rfl, mul_ne_zero hi.ne' (mul_ne_zero hi.ne' h.right_slope.ne')⟩
  · rintro ⟨hab, hneg, hends⟩
    have hab' : a < b := lt_of_mul_lt_mul_left hab hp.le
    have hneg' : ∀ t ∈ Ioo a b, L.turn (e i) t < 0 := fun t ht => by
      have h := hneg (2 * π * t) ⟨mul_lt_mul_of_pos_left ht.1 hp, mul_lt_mul_of_pos_left ht.2 hp⟩
      rw [h0] at h
      exact neg_of_mul_neg_right h hi.le
    have key : ∀ t, 2 * π * t ∈ ({2 * π * a, 2 * π * b} : Set ℝ) → L.turn (e i) t = 0 ∧
        Canon.Link.planeCross (L.shadow (e i) t) (deriv (deriv (L.shadow (e i))) t) ≠ 0 :=
      fun t ht => by
        have h := hends _ ht
        rw [h0, h1, (L.hasDerivAt_turn _ _).deriv] at h
        exact ⟨(mul_eq_zero_iff_left hi.ne').1 h.1, fun h' => h.2 (by rw [h', mul_zero, mul_zero])⟩
    obtain ⟨ha, ha'⟩ := key a (.inl rfl)
    obtain ⟨hb, hb'⟩ := key b (.inr rfl)
    exact ⟨hab', ha, hb, hneg', (slope_nonpos (L.hasDerivAt_turn _ _) hab' ha hneg').lt_of_ne ha',
      (slope_nonneg (L.hasDerivAt_turn _ _) hab' hb hneg').lt_of_ne' hb'⟩

end Published3.Links.ClockwiseArc
