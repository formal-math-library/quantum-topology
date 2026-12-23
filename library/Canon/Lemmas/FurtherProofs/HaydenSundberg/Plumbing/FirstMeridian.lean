/-
The meridian of the first disc of the plumbing model.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.SecondMeridian

/-!
# The meridian of the first disc

A closed curve beside the boundary of the second rectangle can be moved in time and across this
boundary.  A little inside the rectangle and a little after the time `1` it bounds a twisted square,
after its vertical sides, which are far from the first rectangle, have made a detour in time.
Moved on it crosses the first disc once, so the meridian of the first disc is trivial for every
cocycle on the complement of the sheet and of the first disc.

## Main result

* `exists_extension_firstDisc`: the cocycle extends over the first disc.
-/

open Set Function VanKampen

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The heights of the curve beside the boundary of the second rectangle. -/
private def height (s : ℝ) (x : ℝ × ℝ) : ℝ := 1 + (1 - s) * x.2

/-- The places of this curve. -/
private def place (s : ℝ) (x : ℝ × ℝ) : ℂ := ((4 - s) * x.1 : ℝ) * Complex.I

/-- The curve beside the boundary of the second rectangle, at the time `τ`. -/
private def curve (s τ : ℝ) (x : ℝ × ℝ) : ℂ × ℝ × ℝ := (place s x, height s x, τ)

private theorem place_re (s : ℝ) (x : ℝ × ℝ) : (place s x).re = 0 := by
  simp [place]

private theorem place_im (s : ℝ) (x : ℝ × ℝ) : (place s x).im = (4 - s) * x.1 := by
  simp [place]

private theorem abs_place_im {s : ℝ} (hs : |s| ≤ 1 / 8) (x : ℝ × ℝ) :
    |(place s x).im| = (4 - s) * |x.1| := by
  rw [place_im, abs_mul, abs_of_pos (by linarith [(abs_le.1 hs).2])]

/-- The vertical sides are far from the axis; the horizontal ones lie at two heights. -/
private theorem sides {s : ℝ} (hs : |s| ≤ 1 / 8) {x : ℝ × ℝ} (hx : ‖x‖ = 1) :
    |(place s x).im| = 4 - s ∨ height s x = 2 - s ∨ height s x = s ∧ x.2 = -1 := by
  refine (sides_of_norm_eq_one hx).2.2.imp (fun h => by rw [abs_place_im hs, h, mul_one])
    fun h => ?_
  refine ((abs_eq zero_le_one).1 h).imp (fun h => ?_) fun h => ⟨?_, h⟩ <;> rw [height, h] <;> ring

private theorem curve_mem {s τ : ℝ} (hs : |s| ≤ 1 / 8) (hτ : τ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    {x : ℝ × ℝ} (hx : ‖x‖ = 1) (h1 : s = 0 → τ ≠ 1)
    (h2 : 0 ≤ s → x.2 = -1 → x.1 = 0 → τ ≠ 1 + s * (3 - s)) :
    curve s τ x ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc) := by
  obtain ⟨hx1, hx2, -⟩ := sides_of_norm_eq_one hx
  have hs' := abs_le.1 hs
  have hsides := sides hs hx
  have hre := place_re s x
  have him := abs_place_im hs x
  have hh : height s x = 1 + (1 - s) * x.2 := rfl
  have hw := place_im s x
  rw [curve]
  generalize height s x = h at *
  generalize place s x = z at *
  have hflat : h ≤ 3 / 4 ∨ 5 / 4 ≤ h → firstCoord (z, h) = z := fun h3 =>
    h3.elim (fun h3 => firstCoord_of_le h3) fun h3 => firstCoord_of_ge h3
  -- at the heights of the turn only the vertical sides
  have hturn : ¬ (h ≤ 3 / 4 ∨ 5 / 4 ≤ h) → |(firstCoord (z, h)).im| ≤ 1 →
      2 < |(firstCoord (z, h)).re| := fun h3 h4 => by
    push Not at h3
    have h5 : |z.im| = 4 - s := hsides.resolve_right fun h6 => by
      rcases h6 with h6 | ⟨h6, -⟩ <;> linarith
    have h6 := (Complex.abs_im_le_norm z).trans ((norm_firstCoord (z, h)).ge.trans
      (Complex.norm_le_abs_re_add_abs_im _))
    linarith
  have hthin : |z.im| ≤ 1 → h = 2 - s ∨ h = s ∧ x.2 = -1 := fun h3 =>
    hsides.resolve_left fun h4 => by linarith
  refine ⟨(by linarith [hτ.1] : 0 < τ), ?_⟩
  -- the first band
  have hband : firstDepth (z, h) = 0 → |(firstCoord (z, h)).im| ≤ 1 → s = 0 ∧ h = 0 := by
    intro h3 h4
    by_cases h5 : h ≤ 3 / 4 ∨ 5 / 4 ≤ h
    · rw [hflat h5] at h4
      rcases firstDepth_eq_zero h3 with h6 | h6 | h6
      · change h = 0 at h6
        rcases hthin h4 with h7 | h7
        · linarith
        · exact ⟨by linarith [h7.1], h6⟩
      · change h = 3 at h6
        rcases hthin h4 with h7 | h7
        · linarith
        · linarith [h7.1]
      · rw [hflat h5, hre, abs_zero] at h6
        norm_num at h6
    · have h6 := hturn h5 h4
      have h7 : firstDepth (z, h) ≤ 2 - |(firstCoord (z, h)).re| := min_le_right _ _
      linarith
  rintro ((⟨h3 | h3, h4, h5⟩ | ⟨h3 | h3, h4⟩) | h3)
  · have h6 := h3.2.2 (hband h3.1 h3.2.1.le).2
    change 1 ≤ |z.re| at h6
    rw [hre, abs_zero] at h6
    norm_num at h6
  · have h6 : |z.re| = 1 := h3.2.1
    rw [hre, abs_zero] at h6
    norm_num at h6
  · exact h1 (hband h3.1 h3.2).1 h4
  · have h5 : min (h * (2 - h)) (4 - |z.im|) = 0 := h3.1
    refine h1 (le_antisymm ?_ ?_) h4
    · by_contra! h8
      have h9 : s ≤ h ∧ h ≤ 2 - s := by
        have := abs_le.1 hx2
        constructor <;> nlinarith
      refine (lt_min (mul_pos (by linarith) (by linarith)) ?_).ne' h5
      rw [him]
      nlinarith [abs_nonneg x.1]
    · by_contra! h8
      obtain ⟨h6, h7⟩ := le_min_iff.1 h5.ge
      rcases hsides with h9 | h9 | ⟨h9, -⟩
      · linarith
      · rw [h9] at h6
        nlinarith
      · rw [h9] at h6
        nlinarith
  · obtain ⟨h4, h5, h6⟩ := h3
    change (firstCoord (z, h)).im = 0 at h4
    change 0 ≤ firstDepth (z, h) at h5
    change τ = 1 + firstDepth (z, h) at h6
    by_cases h7 : h ≤ 3 / 4 ∨ 5 / 4 ≤ h
    · have h8 : firstDepth (z, h) = min (h * (3 - h)) (3 / 4) := by
        rw [firstDepth, hflat h7, hre, abs_zero, sub_zero]
        exact min_eq_left ((min_le_right _ _).trans (by norm_num))
      rw [hflat h7] at h4
      rcases hthin (by rw [h4, abs_zero]; exact zero_le_one) with h9 | h9
      · rw [min_eq_right (by rw [h9]; nlinarith)] at h8
        linarith [hτ.2]
      · rw [min_eq_left (by rw [h9.1]; nlinarith)] at h8
        rw [h8, h9.1] at h6 h5
        refine h2 (by nlinarith) h9.2 ?_ h6
        exact (mul_eq_zero.1 (hw.symm.trans h4)).resolve_left (by linarith)
    · have h8 := hturn h7 (by rw [h4, abs_zero]; exact zero_le_one)
      have h9 : firstDepth (z, h) ≤ 2 - |(firstCoord (z, h)).re| := min_le_right _ _
      linarith

/-- After the time `1` there is only the first disc. -/
private theorem mem_of_lt {z : ℂ} {h t : ℝ} (ht : 1 < t)
    (h2 : (firstCoord (z, h)).im = 0 → t ≠ 1 + firstDepth (z, h)) :
    (z, h, t) ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc) := by
  refine ⟨(by linarith : 0 < t), ?_⟩
  rintro (h3 | h3)
  · linarith [(time_le_one_of_mem_sheet h3 : t ≤ 1)]
  · exact h2 h3.1 h3.2.2

private theorem le_firstDepth {x : ℝ × ℝ} (hx : |x.2| ≤ 1) {z : ℂ}
    (hz : (firstCoord (z, height (1 / 8) x)).re = 0) :
    23 / 64 ≤ firstDepth (z, height (1 / 8) x) := by
  rw [firstDepth, hz, abs_zero, height]
  have := abs_le.1 hx
  refine le_min (le_min ?_ (by norm_num)) (by norm_num)
  change 23 / 64 ≤ (1 + (1 - 1 / 8) * x.2) * (3 - (1 + (1 - 1 / 8) * x.2))
  nlinarith

variable {H : Type*} [Group H] {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H}

/-- A little after the time `1` the curve inside the rectangle bounds a twisted square. -/
private theorem isTrivialAlong_early
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc)) Φ) {τ : ℝ}
    (h1 : 1 < τ) (h2 : τ < 87 / 64) : IsTrivialAlong Φ (curve (1 / 8) τ) := by
  have h8 : |(1 / 8 : ℝ)| ≤ 1 / 8 := (abs_of_pos (by norm_num)).le
  -- the flat heights
  have hflat : ∀ x : ℝ × ℝ, ‖x‖ = 1 → height (1 / 8) x ≤ 3 / 4 ∨ 5 / 4 ≤ height (1 / 8) x →
      ∀ u : ℝ, (firstCoord (place (1 / 8) x, height (1 / 8) x)).im = 0 →
        τ + u * |x.1| ≠ 1 + firstDepth (place (1 / 8) x, height (1 / 8) x) := by
    intro x hx h3 u h4 h5
    have h6 : firstCoord (place (1 / 8) x, height (1 / 8) x) = place (1 / 8) x :=
      h3.elim (fun h3 => firstCoord_of_le h3) fun h3 => firstCoord_of_ge h3
    have h7 := le_firstDepth (sides_of_norm_eq_one hx).2.1
      (show (firstCoord (place (1 / 8) x, height (1 / 8) x)).re = 0 by rw [h6, place_re])
    rw [h6, place_im] at h4
    rw [(mul_eq_zero.1 h4).resolve_left (by norm_num), abs_zero, mul_zero, add_zero] at h5
    linarith
  -- at the heights of the turn only the vertical sides
  have hturn : ∀ x : ℝ × ℝ, ‖x‖ = 1 → ¬ (height (1 / 8) x ≤ 3 / 4 ∨ 5 / 4 ≤ height (1 / 8) x) →
      |x.1| = 1 := fun x hx h3 => (sides_of_norm_eq_one hx).2.2.resolve_right fun h4 => by
    push Not at h3
    rw [height] at h3
    rcases (abs_eq zero_le_one).1 h4 with h4 | h4 <;> rw [h4] at h3 <;> linarith
  have hdisc : IsTrivialAlong Φ fun x =>
      (turn (height (1 / 8) x) * place (1 / 8) x, height (1 / 8) x, τ + |x.1|) := by
    refine .of_disc hΦ (by unfold place height; fun_prop) fun x hx =>
      mem_of_lt (by linarith [abs_nonneg x.1]) fun h3 h4 => ?_
    have h7 := le_firstDepth (z := turn (height (1 / 8) x) * place (1 / 8) x)
      (((norm_snd_le x).trans hx)) (by rw [firstCoord_turn_mul, place_re])
    rw [firstCoord_turn_mul, place_im] at h3
    rw [(mul_eq_zero.1 h3).resolve_left (by norm_num), abs_zero, add_zero] at h4
    linarith
  have hraised : IsTrivialAlong Φ fun x => (place (1 / 8) x, height (1 / 8) x, τ + |x.1|) := by
    refine (IsTrivialAlong.of_homotopy hΦ (F := fun u x =>
      ((((1 - u : ℝ) : ℂ) + (u : ℝ) * turn (height (1 / 8) x)) * place (1 / 8) x,
        height (1 / 8) x, τ + |x.1|)) (by unfold place height; fun_prop)
      (fun u hu x hx => mem_of_lt (by linarith [abs_nonneg x.1]) fun h3 h4 => ?_)
      (hdisc.congr fun x _ => by simp)).congr fun x _ => by simp
    by_cases h5 : height (1 / 8) x ≤ 3 / 4 ∨ 5 / 4 ≤ height (1 / 8) x
    · rw [turn_eq_one h5, Circle.coe_one, mul_one, ← Complex.ofReal_add, sub_add_cancel,
        Complex.ofReal_one, one_mul] at h3 h4
      exact hflat x hx h5 1 h3 (by rwa [one_mul])
    · rw [hturn x hx h5] at h4
      have h6 : firstDepth ((((1 - u : ℝ) : ℂ) + (u : ℝ) * turn (height (1 / 8) x)) *
        place (1 / 8) x, height (1 / 8) x) ≤ 3 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
  refine (IsTrivialAlong.of_homotopy hΦ (F := fun u x =>
    (place (1 / 8) x, height (1 / 8) x, τ + u * |x.1|)) (by unfold place height; fun_prop)
    (fun u hu x hx => mem_of_lt (by nlinarith [abs_nonneg x.1, hu.1]) fun h3 h4 => ?_)
    (hraised.congr fun x _ => by simp)).congr fun x _ => by simp [curve]
  by_cases h5 : height (1 / 8) x ≤ 3 / 4 ∨ 5 / 4 ≤ height (1 / 8) x
  · exact hflat x hx h5 u h3 h4
  · have h6 := (Complex.abs_im_le_norm (place (1 / 8) x)).trans
      ((norm_firstCoord (place (1 / 8) x, height (1 / 8) x)).ge.trans
        (Complex.norm_le_abs_re_add_abs_im _))
    rw [abs_place_im h8, hturn x hx h5, h3, abs_zero] at h6
    have h7 : firstDepth (place (1 / 8) x, height (1 / 8) x) ≤
      2 - |(firstCoord (place (1 / 8) x, height (1 / 8) x)).re| := min_le_right _ _
    nlinarith [hu.1, abs_nonneg x.1]

/-- The curve moves freely along a segment of widths and times. -/
private theorem isTrivialAlong_of_segment
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc)) Φ)
    (s τ a b : ℝ) (h : ∀ u ∈ Icc (0 : ℝ) 1, |s + u * a| ≤ 1 / 8 ∧
      τ + u * b ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧ (s + u * a = 0 → τ + u * b ≠ 1) ∧
        (0 ≤ s + u * a → τ + u * b ≠ 1 + (s + u * a) * (3 - (s + u * a))))
    (h' : IsTrivialAlong Φ (curve (s + a) (τ + b))) : IsTrivialAlong Φ (curve s τ) :=
  (IsTrivialAlong.of_homotopy hΦ (F := fun u => curve (s + u * a) (τ + u * b))
    (by unfold curve place height; fun_prop) (fun u hu x hx => curve_mem (h u hu).1 (h u hu).2.1 hx
      (h u hu).2.2.1 fun h0 _ _ => (h u hu).2.2.2 h0) (h'.congr fun x _ => by simp)).congr
    fun x _ => by simp

/-- **The meridian of the first disc is trivial.** -/
private theorem isTrivialAlong_meridian
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc)) Φ) :
    IsTrivialAlong Φ
      fun x => ((⟨0, 1 / 16 * x.1⟩ : ℂ), (1 / 8 : ℝ), 87 / 64 + 1 / 16 * x.2) := by
  have h8 : |(1 / 8 : ℝ)| ≤ 1 / 8 := (abs_of_pos (by norm_num)).le
  refine (IsTrivialAlong.of_annulus hΦ (G := fun y => curve (1 / 8) (87 / 64 + y.2 / 8) y.1)
    (a := 1 / 62) (b := 1 / 2) (by unfold curve place height; fun_prop) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x s hx hs h => curve_mem h8
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hx (by norm_num) fun _ h1 h2 h3 => ?_) ?_ ?_).congr
    fun x _ => ?_
  · have h4 := h h1 (by rw [h2]; norm_num)
    rw [show s = 0 by linarith] at h4
    norm_num at h4
  · exact isTrivialAlong_early hΦ (τ := 87 / 64 + -1 / 8) (by norm_num) (by norm_num)
  · refine isTrivialAlong_of_segment hΦ (1 / 8) (87 / 64 + 1 / 8) (-1 / 4) (-31 / 64)
      (fun u hu => ?_) <| isTrivialAlong_of_segment hΦ _ _ (1 / 8) (-1 / 2) (fun u hu => ?_) <|
        isTrivialAlong_of_segment hΦ _ _ (1 / 8) (47 / 64) (fun u hu => ?_) ?_
    · obtain ⟨hu0, hu1⟩ := hu
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
        fun h => ?_⟩ <;> intro h1 <;> nlinarith
    · obtain ⟨hu0, hu1⟩ := hu
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
        fun h => ?_⟩ <;> intro h1 <;> nlinarith
    · obtain ⟨hu0, hu1⟩ := hu
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
        fun h => ?_⟩ <;> intro h1 <;> nlinarith
    · convert isTrivialAlong_early hΦ (τ := 79 / 64) (by norm_num) (by norm_num) using 2 <;>
        norm_num
  · have h1 : height (1 / 8) (1 / 62 * x.1, -1) = 1 / 8 := by norm_num [height]
    refine Prod.ext (Complex.ext (place_re _ _).symm ?_)
      (Prod.ext h1.symm (by simp only [curve]; ring))
    change _ = (place (1 / 8) (1 / 62 * x.1, -1)).im
    rw [place_im]
    ring

/-- The depth of the first rectangle in its own coordinates. -/
private def depth (v : ℝ × ℝ) : ℝ := min (min (v.2 * (3 - v.2)) (3 / 4)) (2 - |v.1|)

/-- Coordinates of the space in which the first disc is flat. -/
private def coords : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun y := (turn y.2.2 * ⟨y.2.1, y.1.re⟩, y.2.2, 1 + depth y.2 + y.1.im)
  invFun p := (⟨(firstCoord (p.1, p.2.1)).im, p.2.2 - (1 + firstDepth (p.1, p.2.1))⟩,
    (firstCoord (p.1, p.2.1)).re, p.2.1)
  left_inv y := by
    have h : firstDepth (turn y.2.2 * ⟨y.2.1, y.1.re⟩, y.2.2) = depth y.2 := firstDepth_turn_mul _ _
    simp only [firstCoord_turn_mul, h, add_sub_cancel_left]
  right_inv p := Prod.ext (turn_mul_firstCoord (p.1, p.2.1)) (Prod.ext rfl (add_sub_cancel _ _))
  continuous_toFun := by
    have h : Continuous fun y : ℂ × ℝ × ℝ => (⟨y.2.1, y.1.re⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun y : ℂ × ℝ × ℝ => (y.2.1, y.1.re)) (by fun_prop)
    unfold depth
    fun_prop
  continuous_invFun := by
    have h : Continuous fun p : ℂ × ℝ × ℝ =>
        (⟨(firstCoord (p.1, p.2.1)).im, p.2.2 - (1 + firstDepth (p.1, p.2.1))⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ℂ × ℝ × ℝ =>
        ((firstCoord (p.1, p.2.1)).im, p.2.2 - (1 + firstDepth (p.1, p.2.1)))) (by fun_prop)
    fun_prop

/-- **The first disc can be filled in.**  A cocycle on the complement of the sheet and of the first
disc extends over the first disc. -/
theorem exists_extension_firstDisc
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc)) Φ) :
    ∃ Ψ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H,
      IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet) Ψ ∧
      ∀ {a b : ℂ × ℝ × ℝ} (p : Path a b),
        (∀ t, p t ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc)) → Ψ _ _ p = Φ _ _ p := by
  have hpos : IsOpen {p : ℂ × ℝ × ℝ | 0 < p.2.2} := isOpen_lt continuous_const (by fun_prop)
  have hlate : ∀ y : ℂ × ℝ × ℝ, 0 < depth y.2 + y.1.im →
      coords y ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet := fun y hy => by
    have h1 : (coords y).2.2 = 1 + depth y.2 + y.1.im := rfl
    exact ⟨(by linarith : 0 < (coords y).2.2), fun h => by linarith [time_le_one_of_mem_sheet h]⟩
  have hin : ∀ v : ℝ × ℝ, v ∈ Ioo (-2) 2 ×ˢ Ioo 0 3 ↔ 0 < depth v := fun v => by
    rw [depth, lt_min_iff, lt_min_iff, sub_pos, abs_lt, mem_prod, mem_Ioo, mem_Ioo]
    refine ⟨fun h => ⟨⟨mul_pos h.2.1 (by linarith [h.2.2]), by norm_num⟩, h.1⟩, fun h =>
      ⟨h.2, ?_⟩⟩
    constructor
    · by_contra! h1
      nlinarith [h.1.1]
    · by_contra! h1
      nlinarith [h.1.1]
  have h23 : depth (0, 1 / 8) = 23 / 64 := by norm_num [depth]
  refine hΦ.exists_extension_of_coords coords (hpos.sdiff isClosed_sheet)
    (hpos.sdiff (isClosed_sheet.union isClosed_firstDisc)) (isOpen_Ioo.prod isOpen_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun v hv => hlate _ (by simpa using (hin v).1 hv)) (fun y => ?_) (v₀ := (0, 1 / 8))
    ((hin _).2 (by rw [h23]; norm_num)) (r := 1 / 16) (by norm_num) (fun u h1 h2 => hlate _ ?_)
    ((isTrivialAlong_meridian hΦ).congr fun x _ => ?_)
  · have h1 : firstCoord ((coords y).1, (coords y).2.1) = ⟨y.2.1, y.1.re⟩ :=
      firstCoord_turn_mul _ _
    have h2 : firstDepth ((coords y).1, (coords y).2.1) = depth y.2 := firstDepth_turn_mul _ _
    have h3 : (coords y).2.2 = 1 + depth y.2 + y.1.im := rfl
    have h4 : coords y ∈ firstDisc ↔ y.1.re = 0 ∧ 0 ≤ depth y.2 ∧ y.1.im = 0 := by
      change (firstCoord ((coords y).1, (coords y).2.1)).im = 0 ∧
        0 ≤ firstDepth ((coords y).1, (coords y).2.1) ∧
          (coords y).2.2 = 1 + firstDepth ((coords y).1, (coords y).2.1) ↔ _
      rw [h1, h2, h3, add_eq_left]
    refine ⟨fun ⟨h5, h6⟩ => ⟨⟨h5, fun h => h6 (.inl h)⟩, fun ⟨h7, h8⟩ => h6 (.inr (h4.2 ?_))⟩,
      fun ⟨⟨h5, h6⟩, h7⟩ => ⟨h5, fun h => h.elim h6 fun h8 => h7 ?_⟩⟩
    · rw [h7]
      exact ⟨rfl, ((hin _).1 h8).le, rfl⟩
    · obtain ⟨h9, h10, h11⟩ := h4.1 h8
      refine ⟨Complex.ext h9 h11, (hin _).2 (h10.lt_of_ne fun h12 => h6 (.inr ⟨.inl ⟨?_, ?_⟩, ?_⟩))⟩
      · rw [h2, h12]
      · rw [h1, h9, abs_zero]
        exact zero_le_one
      · rw [h3, ← h12, h11, add_zero, add_zero]
  · change 0 < depth (0, 1 / 8) + u.im
    linarith [(abs_le.1 h2).1]
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change turn (1 / 8) * (⟨0, 1 / 16 * x.1⟩ : ℂ) = _
      rw [turn_of_le (by norm_num), Circle.coe_one, one_mul]
    · change 1 + depth (0, 1 / 8) + 1 / 16 * x.2 = 87 / 64 + 1 / 16 * x.2
      rw [h23]
      norm_num

end FurtherProofs.HaydenSundberg.Plumbing
