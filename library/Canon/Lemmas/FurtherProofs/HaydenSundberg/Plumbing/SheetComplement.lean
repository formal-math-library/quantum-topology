/-
The complement of the sheet of the plumbing model has cyclic fundamental groups.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.BandPotential
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Charts
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.SecondMeridian

/-!
# The complement of the sheet

Off the sheet every point that is not below one of the two bands moves freely to late times, so a
cocycle has a potential on these points.  The potential jumps by one factor across each band, and
by the same factor across both of them since the bands share a square.  So it is a potential modulo
the powers of this factor on the whole complement.

## Main result

* `exists_isPotentialMod_sheet`: the potential.
-/

open Set VanKampen

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The coordinates about a band, with the time. -/
private def timed (e : ℝ × ℝ × ℝ ≃ₜ ℂ × ℝ) : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun y := ((e (y.2.1, y.1)).1, (e (y.2.1, y.1)).2, y.2.2)
  invFun p := ((e.symm (p.1, p.2.1)).2, (e.symm (p.1, p.2.1)).1, p.2.2)
  left_inv y := by simp
  right_inv p := by simp
  continuous_toFun := by
    have h : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ => e (y.2.1, y.1) := e.continuous.comp (by fun_prop)
    fun_prop
  continuous_invFun := by
    have h : Continuous fun p : ℂ × ℝ × ℝ => e.symm (p.1, p.2.1) :=
      e.symm.continuous.comp (by fun_prop)
    fun_prop

private theorem of_norm_mem {x a r R : ℝ} (h : ‖(x, a)‖ ∈ Ioo r R) :
    |x| < R ∧ |a| < R ∧ (r < |x| ∨ r < |a|) :=
  ⟨(le_max_left _ _).trans_lt h.2, (le_max_right _ _).trans_lt h.2, lt_max_iff.1 h.1⟩

/-- The knot and the bands in the coordinates about the first band. -/
private theorem firstChart_band {x a u : ℝ} (hn : ‖(x, a)‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8))
    (hu : |u| < 1) : ((turn (3 / 2 + 3 / 2 * a) * ⟨2 * x, u⟩ : ℂ), 3 / 2 + 3 / 2 * a) ∉ knot ∧
      (((turn (3 / 2 + 3 / 2 * a) * ⟨2 * x, u⟩ : ℂ), 3 / 2 + 3 / 2 * a) ∈ firstBand ∪ secondBand ↔
        ‖(x, a)‖ = 1) := by
  obtain ⟨h1, h2, h3⟩ := of_norm_mem hn
  have hd : firstDepth (turn (3 / 2 + 3 / 2 * a) * ⟨2 * x, u⟩, 3 / 2 + 3 / 2 * a) = 0 ↔
      ‖(x, a)‖ = 1 :=
    firstDepth_eq_zero_iff (q := (u, x, a))
  obtain ⟨h, hh⟩ : ∃ h, h = 3 / 2 + 3 / 2 * a := ⟨_, rfl⟩
  rw [← hh] at hd ⊢
  have hx : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos two_pos]
  -- the second band is met at the height `0` only
  have hsec : secondDepth (turn h * ⟨2 * x, u⟩, h) = 0 → |(turn h * ⟨2 * x, u⟩ : ℂ).re| ≤ 1 →
      h = 0 ∧ |2 * x| ≤ 1 := by
    intro h4 h5
    rcases secondDepth_eq_zero h4 with h6 | h6 | h6
    · change h = 0 at h6
      rw [h6, turn_of_le (by norm_num), Circle.coe_one, one_mul] at h5
      exact ⟨h6, h5⟩
    · change h = 2 at h6
      rw [h6, turn_of_ge (by norm_num), Circle.coe_one, one_mul] at h5
      change |2 * x| ≤ 1 at h5
      have h7 : a = 1 / 3 := by linarith
      rcases h3 with h3 | h3
      · linarith
      · rw [h7, abs_of_pos (by norm_num)] at h3
        norm_num at h3
    · change |(turn h * ⟨2 * x, u⟩ : ℂ).im| = 4 at h6
      have h7 := (Complex.abs_im_le_norm (turn h * ⟨2 * x, u⟩)).trans_eq (norm_mul _ _)
      rw [Circle.norm_coe, one_mul] at h7
      have h8 := h7.trans (Complex.norm_le_abs_re_add_abs_im _)
      change _ ≤ |2 * x| + |u| at h8
      linarith
  constructor
  · rintro (h4 | h4)
    · have h5 := h4.2.1
      rw [firstCoord_turn_mul] at h5
      exact hu.ne h5
    · have h5 := (hsec h4.1 h4.2.1.le).1
      have h6 := h4.2.2 h5
      rw [h5, turn_of_le (by norm_num), Circle.coe_one, one_mul] at h6
      exact absurd hu (not_lt.2 h6)
  · refine ⟨fun h4 => h4.elim (fun h4 => hd.1 h4.1) fun h4 => ?_, fun h4 => .inl ⟨hd.2 h4, ?_⟩⟩
    · obtain ⟨h5, h6⟩ := hsec h4.1 h4.2
      have h7 : |a| = 1 := by rw [show a = -1 by linarith, abs_neg, abs_one]
      exact le_antisymm (max_le (by linarith : |x| ≤ 1) h7.le) (h7.ge.trans (le_max_right _ _))
    · rw [firstCoord_turn_mul]
      exact hu.le

/-- The knot and the bands in the coordinates about the second band. -/
private theorem secondChart_band {x a u : ℝ} (hn : ‖(x, a)‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8))
    (hu : |u| < 1) : ((⟨u, 4 * x⟩ : ℂ), 1 + a) ∉ knot ∧
      (((⟨u, 4 * x⟩ : ℂ), 1 + a) ∈ firstBand ∪ secondBand ↔ ‖(x, a)‖ = 1) := by
  obtain ⟨h1, h2, h3⟩ := of_norm_mem hn
  have hd : secondDepth (⟨u, 4 * x⟩, 1 + a) = 0 ↔ ‖(x, a)‖ = 1 :=
    secondDepth_eq_zero_iff (q := (u, x, a))
  obtain ⟨h, hh⟩ : ∃ h, h = 1 + a := ⟨_, rfl⟩
  rw [← hh] at hd ⊢
  have hx : |4 * x| = 4 * |x| := by rw [abs_mul, abs_of_pos four_pos]
  have ha := abs_lt.1 h2
  -- the first band is met at the height `0` only
  have hfirst : firstDepth (⟨u, 4 * x⟩, h) = 0 → |(firstCoord (⟨u, 4 * x⟩, h)).im| ≤ 1 →
      h = 0 ∧ |4 * x| ≤ 1 := by
    intro h4 h5
    rcases firstDepth_eq_zero h4 with h6 | h6 | h6
    · change h = 0 at h6
      rw [h6, firstCoord_of_le (by norm_num)] at h5
      exact ⟨h6, h5⟩
    · change h = 3 at h6
      linarith
    · exfalso
      by_cases h7 : h ≤ 3 / 4 ∨ 5 / 4 ≤ h
      · have h8 : firstCoord (⟨u, 4 * x⟩, h) = ⟨u, 4 * x⟩ :=
          h7.elim (fun h7 => firstCoord_of_le h7) fun h7 => firstCoord_of_ge h7
        rw [h8] at h6
        change |u| = 2 at h6
        linarith
      · push Not at h7
        have h8 : |a| < 1 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
        have h9 := (Complex.abs_im_le_norm ⟨u, 4 * x⟩).trans
          ((norm_firstCoord (⟨u, 4 * x⟩, h)).ge.trans (Complex.norm_le_abs_re_add_abs_im _))
        change |4 * x| ≤ _ at h9
        rcases h3 with h3 | h3 <;> linarith
  constructor
  · rintro (h4 | h4)
    · exact absurd hu (not_lt.2 (h4.2.2 (hfirst h4.1 h4.2.1.le).1))
    · exact hu.ne h4.2.1
  · refine ⟨fun h4 => h4.elim (fun h4 => ?_) fun h4 => hd.1 h4.1, fun h4 => .inr ⟨hd.2 h4, hu.le⟩⟩
    obtain ⟨h5, h6⟩ := hfirst h4.1 h4.2
    have h7 : |a| = 1 := by rw [show a = -1 by linarith, abs_neg, abs_one]
    exact le_antisymm (max_le (by linarith [abs_nonneg x] : |x| ≤ 1) h7.le)
      (h7.ge.trans (le_max_right _ _))

/-- The square which the two bands share, with some room above and below. -/
private def box : Set (ℂ × ℝ × ℝ) :=
  (Ioo (-1) 1 ×ℂ Ioo (-1) 1) ×ˢ Ioo (-1 / 8) (1 / 8) ×ˢ Ioo 0 1

private theorem convex_box : Convex ℝ box :=
  (((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm)).prod
      ((convex_Ioo _ _).prod (convex_Ioo _ _))

/-- The times before `1`, and the places across a band. -/
private def strip : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo 0 1

/-- Where both coordinates are near the bands there is the common square. -/
private theorem mem_box {p : ℂ × ℝ × ℝ} : p ∈ box ↔
    (‖((timed firstChart).symm p).1‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧
      ((timed firstChart).symm p).2 ∈ strip) ∧
    ‖((timed secondChart).symm p).1‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧
      ((timed secondChart).symm p).2 ∈ strip := by
  obtain ⟨z, h, t⟩ := p
  change ((z.re ∈ Ioo (-1) 1 ∧ z.im ∈ Ioo (-1) 1) ∧ h ∈ Ioo (-1 / 8) (1 / 8) ∧ t ∈ Ioo 0 1) ↔
    (‖((firstCoord (z, h)).re / 2, (h - 3 / 2) / (3 / 2))‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧
      (firstCoord (z, h)).im ∈ Ioo (-1) 1 ∧ t ∈ Ioo 0 1) ∧
        ‖(z.im / 4, h - 1)‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧ z.re ∈ Ioo (-1) 1 ∧ t ∈ Ioo 0 1
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [firstCoord_of_le (by linarith [h3.2] : (z, h).2 ≤ 3 / 4)]
    refine ⟨⟨⟨lt_max_of_lt_right (lt_abs.2 (.inr ?_)), max_lt (abs_lt.2 ⟨?_, ?_⟩)
      (abs_lt.2 ⟨?_, ?_⟩)⟩, h2, h4⟩, ⟨lt_max_of_lt_right (lt_abs.2 (.inr ?_)),
        max_lt (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩)⟩, h1, h4⟩ <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, -⟩
    obtain ⟨h6, h7, h8⟩ := of_norm_mem h1
    obtain ⟨h9, h10, h11⟩ := of_norm_mem h4
    have h12 := abs_lt.1 h10
    by_cases h13 : h ≤ 3 / 4 ∨ 5 / 4 ≤ h
    · have h14 : firstCoord (z, h) = z :=
        h13.elim (fun h => firstCoord_of_le h) fun h => firstCoord_of_ge h
      rw [h14] at h2 h8
      have h15 : h < 1 / 8 := by
        rcases h11 with h11 | h11
        · rcases lt_abs.1 h11 with h11 | h11 <;> linarith [h2.1, h2.2]
        · rcases lt_abs.1 h11 with h11 | h11
          · rcases h8 with h8 | h8
            · rcases lt_abs.1 h8 with h8 | h8 <;> linarith [h5.1, h5.2]
            · rcases lt_abs.1 h8 with h8 | h8 <;> linarith
          · linarith
      exact ⟨⟨h5, h2⟩, ⟨by linarith, h15⟩, h3⟩
    · exfalso
      push Not at h13
      have h14 := (Complex.abs_im_le_norm z).trans ((norm_firstCoord (z, h)).ge.trans
        (Complex.norm_le_abs_re_add_abs_im _))
      have h15 := abs_lt.2 h2
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h6
      rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)] at h11
      rcases h11 with h11 | h11
      · linarith
      · rcases lt_abs.1 h11 with h11 | h11 <;> linarith

/-- The points at positive times which are not below a band. -/
private def free : Set (ℂ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧ ((p.1, p.2.1) ∉ firstBand ∪ secondBand ∨ 1 < p.2.2)}

/-- The points near a band and before the time `1`, in the coordinates about the band. -/
private def near (e : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ) : Set (ℂ × ℝ × ℝ) :=
  {p | ‖(e.symm p).1‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧ (e.symm p).2 ∈ strip}

variable {H : Type*} [Group H] {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H} {φ : ℂ × ℝ × ℝ → H}

/-- The potential near one band. -/
private theorem exists_near (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet) Φ)
    (hφ : IsPotentialMod Φ ⊥ free φ) (e : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ)
    (he : ∀ y, ‖y.1‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8) → y.2 ∈ strip → (e y).2.2 = y.2.2 ∧
      ((e y).1, (e y).2.1) ∉ knot ∧
        (((e y).1, (e y).2.1) ∈ firstBand ∪ secondBand ↔ ‖y.1‖ = 1)) {a b : ℂ × ℝ × ℝ}
    (ha : ‖(e.symm a).1‖ < 1) (ha' : a ∈ near e) (hb : 1 < ‖(e.symm b).1‖) (hb' : b ∈ near e) :
    near e ⊆ {p | 0 < p.2.2} \ sheet ∧ ∃ χ, IsPotentialMod Φ ⊥ (near e) χ ∧ χ a = φ a ∧
      ∀ x ∈ free, x ∈ near e → χ x * (φ x)⁻¹ ∈ Subgroup.zpowers (χ b * (φ b)⁻¹) := by
  have hstrip : IsPathConnected strip := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPathConnected
    ⟨(0, 1 / 2), by norm_num, by norm_num⟩
  have hpos : ∀ y, ‖y.1‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8) → y.2 ∈ strip → 0 < (e y).2.2 ∧ (e y).2.2 < 1 :=
    fun y hy hB => (he y hy hB).1 ▸ hB.2
  have hO : ∀ y, ‖y.1‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8) → y.2 ∈ strip → e y ∈ {p | 0 < p.2.2} \ sheet :=
    fun y hy hB => ⟨(hpos y hy hB).1, fun h => (he y hy hB).2.1
      (mem_knot_of_mem_sheet h (hpos y hy hB).2)⟩
  obtain ⟨χ, hχ, hin, hout⟩ := hφ.exists_across_band hΦ e hstrip hO fun y hy hB h1 =>
    ⟨(hpos y hy hB).1, .inl fun h => h1 ((he y hy hB).2.2.1 h)⟩
  refine ⟨fun x hx => e.apply_symm_apply x ▸ hO _ ⟨by linarith [hx.1.1], hx.1.2⟩ hx.2,
    χ, hχ, hin a ⟨ha'.1.1, ha⟩ ha'.2, fun x hx hxe => ?_⟩
  rcases lt_trichotomy ‖(e.symm x).1‖ 1 with h | h | h
  · rw [hin x ⟨hxe.1.1, h⟩ hxe.2, mul_inv_cancel]
    exact Subgroup.one_mem _
  · have h1 : ‖(e.symm x).1‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8) := by
      rw [h]
      norm_num
    have h2 := hpos _ h1 hxe.2
    have h3 := (he _ h1 hxe.2).2.2.2 h
    rw [e.apply_symm_apply] at h2 h3
    exact (hx.2.elim (fun h4 => h4 h3) fun h4 => h4.not_gt h2.2).elim
  · rw [hout x b ⟨h, hxe.1.2⟩ hxe.2 ⟨hb, hb'.1.2⟩ hb'.2]
    exact Subgroup.mem_zpowers _

/-- **The complement of the sheet.**  A cocycle on the complement of the sheet at positive times has
a potential modulo a cyclic subgroup. -/
theorem exists_isPotentialMod_sheet (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet) Φ) :
    ∃ m φ, IsPotentialMod Φ (Subgroup.zpowers m) ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet) φ := by
  have hWO : free ⊆ {p | 0 < p.2.2} \ sheet := fun p hp => ⟨hp.1, fun h => hp.2.elim
    (fun h1 => h1 (mem_bands_of_mem_sheet h)) fun h1 => (time_le_one_of_mem_sheet h).not_gt h1⟩
  have hWo : IsOpen free := by
    have h1 : ∀ c : ℝ, IsOpen {p : ℂ × ℝ × ℝ | c < p.2.2} := fun c =>
      isOpen_lt continuous_const (by fun_prop)
    exact (h1 0).inter (((isClosed_firstBand.union isClosed_secondBand).preimage
      (f := fun p : ℂ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)).isOpen_compl.union (h1 1))
  obtain ⟨φ, hφ⟩ : ∃ φ, IsPotentialMod Φ ⊥ free φ := by
    obtain ⟨φ, hφ⟩ := hΦ.exists_isPotentialMod_convex (K := {p : ℂ × ℝ × ℝ | 1 < p.2.2})
      ((convex_Ioi (1 : ℝ)).is_linear_preimage (f := fun p : ℂ × ℝ × ℝ => p.2.2)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩) fun p hp =>
          hWO ⟨zero_lt_one.trans hp, .inr hp⟩
    refine ⟨_, hφ.push hΦ (G := fun p u => (p.1, p.2.1, p.2.2 + u)) (by fun_prop)
      (fun p hp u hu => hWO ⟨?_, hp.2.imp id fun h => ?_⟩) (fun p _ => by simp) fun p hp => ?_⟩
    · exact add_pos_of_pos_of_nonneg hp.1 hu.1
    · exact lt_add_of_lt_of_nonneg h hu.1
    · exact lt_add_of_pos_left 1 hp.1
  -- the potentials near the two bands, and two points on the two sides of both bands
  have hbox : ∀ c : ℝ, |c| < 1 / 8 → ((0 : ℂ), c, (1 / 2 : ℝ)) ∈ box := fun c hc =>
    ⟨by norm_num [Complex.mem_reProdIm], by rw [neg_div]; exact abs_lt.1 hc, by norm_num⟩
  have ha := hbox (1 / 16) (by norm_num [abs_of_pos])
  have hb := hbox (-1 / 16) (by norm_num [abs_of_neg])
  have ha' := mem_box.1 ha
  have hb' := mem_box.1 hb
  have hn₁ : ∀ c : ℝ, ‖((timed firstChart).symm (0, c, 1 / 2)).1‖ = |(c - 3 / 2) / (3 / 2)| := by
    intro c
    have h : ((timed firstChart).symm (0, c, 1 / 2)).1 = (0, (c - 3 / 2) / (3 / 2)) := by
      show ((firstCoord (0, c)).re / 2, _) = _
      simp [firstCoord]
    rw [h, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
  have hn₂ : ∀ c : ℝ, ‖((timed secondChart).symm (0, c, 1 / 2)).1‖ = |c - 1| := fun c => by
    have h : ((timed secondChart).symm (0, c, 1 / 2)).1 = (0, c - 1) := by
      show ((0 : ℂ).im / 4, c - 1) = _
      simp
    rw [h, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
  obtain ⟨hO₁, χ₁, hχ₁, ha₁, h₁⟩ := exists_near hΦ hφ (timed firstChart) (fun y hy hB => ⟨rfl,
    firstChart_band hy (abs_lt.2 hB.1)⟩) (a := (0, 1 / 16, 1 / 2)) (b := (0, -1 / 16, 1 / 2))
    (by rw [hn₁]; norm_num [abs_of_neg]) ha'.1 (by rw [hn₁]; norm_num [abs_of_neg]) hb'.1
  obtain ⟨hO₂, χ₂, hχ₂, ha₂, h₂⟩ := exists_near hΦ hφ (timed secondChart) (fun y hy hB => ⟨rfl,
    secondChart_band hy (abs_lt.2 hB.1)⟩) (a := (0, 1 / 16, 1 / 2)) (b := (0, -1 / 16, 1 / 2))
    (by rw [hn₂]; norm_num [abs_of_neg]) ha'.2 (by rw [hn₂]; norm_num [abs_of_neg]) hb'.2
  have hag : ∀ x ∈ near (timed firstChart), x ∈ near (timed secondChart) → χ₂ x = χ₁ x := by
    intro x hx₁ hx₂
    have h := (hχ₁.mono fun y hy => (mem_box.1 hy).1).mul_inv_eq
      (hχ₂.mono fun y hy => (mem_box.1 hy).2) (JoinedIn.of_segment_subset
        (convex_box.segment_subset (mem_box.2 ⟨hx₁, hx₂⟩) ha))
    rwa [ha₁, ha₂, mul_inv_cancel, mul_inv_eq_one] at h
  rw [hag _ hb'.1 hb'.2] at h₂
  set m := χ₁ (0, -1 / 16, 1 / 2) * (φ (0, -1 / 16, 1 / 2))⁻¹
  have hnear : ∀ e, IsOpen (near e) := fun e =>
    (isOpen_Ioo.preimage (f := fun p => ‖(e.symm p).1‖) (by fun_prop)).inter
      ((isOpen_Ioo.prod isOpen_Ioo).preimage (f := fun p => (e.symm p).2) (by fun_prop))
  obtain ⟨ψ, hψ, hψφ, hψχ⟩ := (hφ.mono_right bot_le : IsPotentialMod Φ (Subgroup.zpowers m) free φ)
    |>.exists_glue (hχ₁.mono_right bot_le) (hΦ.mono (union_subset hWO hO₁)) hWo (hnear _) h₁
  obtain ⟨κ, hκ, -, -⟩ := hψ.exists_glue (hχ₂.mono_right bot_le)
    (hΦ.mono (union_subset (union_subset hWO hO₁) hO₂)) (hWo.union (hnear _)) (hnear _)
    fun x hx hx₂ => hx.elim (fun hx => by rw [hψφ x hx]; exact h₂ x hx hx₂) fun hx => by
      rw [hag x hx hx₂]
      exact hψχ x hx
  refine ⟨m, κ, hκ.mono fun p hp => ?_⟩
  by_contra h
  rw [mem_union, mem_union, not_or, not_or] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 : (p.1, p.2.1) ∈ firstBand ∪ secondBand := by
    by_contra h4
    exact h1 ⟨hp.1, .inl h4⟩
  have h5 : p.2.2 < 1 := by
    refine lt_of_le_of_ne (not_lt.1 fun h5 => h1 ⟨hp.1, .inr h5⟩) fun h5 => hp.2 (.inr ⟨h4, h5⟩)
  have h6 : (p.1, p.2.1) ∉ knot := fun h6 => hp.2 (.inl ⟨h6, hp.1.le, h5.le⟩)
  have hone : ∀ e : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ, ‖(e.symm p).1‖ = 1 → (e.symm p).2 ∈ strip →
      p ∈ near e := fun e h7 h8 => ⟨by rw [h7]; norm_num, h8⟩
  have hA : firstDepth (p.1, p.2.1) = 0 → ¬ |(firstCoord (p.1, p.2.1)).im| < 1 := fun h7 h8 => by
    refine h2 (hone _ (firstDepth_eq_zero_iff (q := firstChart.symm (p.1, p.2.1)).1 ?_)
      ⟨abs_lt.1 h8, hp.1, h5⟩)
    rwa [firstChart.apply_symm_apply]
  have hB : secondDepth (p.1, p.2.1) = 0 → ¬ |p.1.re| < 1 := fun h7 h8 => by
    refine h3 (hone _ (secondDepth_eq_zero_iff (q := secondChart.symm (p.1, p.2.1)).1 ?_)
      ⟨abs_lt.1 h8, hp.1, h5⟩)
    rwa [secondChart.apply_symm_apply]
  rcases h4 with ⟨h7, h8⟩ | ⟨h7, h8⟩
  · have h9 := h8.antisymm (not_lt.1 (hA h7))
    have h10 : ¬ (p.2.1 = 0 → 1 ≤ |p.1.re|) := fun h => h6 (.inl ⟨h7, h9, h⟩)
    push Not at h10
    rw [firstCoord_of_le (by rw [h10.1]; norm_num)] at h9
    refine hB ?_ h10.2
    rw [secondDepth, h10.1, h9]
    norm_num
  · have h9 := h8.antisymm (not_lt.1 (hB h7))
    have h10 : ¬ (p.2.1 = 0 → 1 ≤ |p.1.im|) := fun h => h6 (.inr ⟨h7, h9, h⟩)
    push Not at h10
    have h11 := firstCoord_of_le (p := (p.1, p.2.1)) (by rw [h10.1]; norm_num)
    refine hA ?_ (by rw [h11]; exact h10.2)
    rw [firstDepth, h11, h10.1, h9]
    norm_num

end FurtherProofs.HaydenSundberg.Plumbing
