/-
The meridian of the second disc of the plumbing model.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.AnnulusPatch
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Closed
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Tubes

/-!
# The meridian of the second disc

A closed curve beside the boundary of the first rectangle, a little outside or a little inside,
can be moved in time.  Late enough it can be untwisted, and then it bounds a square.  Inside the
rectangle it crosses the second disc once, so the meridian of the second disc is trivial for every
cocycle on the complement of the sheet and of the two discs.

## Main result

* `exists_extension_secondDisc`: the cocycle extends over the second disc.
-/

open Set Function VanKampen

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The heights of the curve beside the boundary of the first rectangle. -/
private def height (s : ℝ) (x : ℝ × ℝ) : ℝ := 3 / 2 + (3 / 2 - s) * x.2

/-- The places of this curve, seen from the rectangle. -/
private def place (s : ℝ) (x : ℝ × ℝ) : ℂ := ((2 - s) * x.1 : ℝ) + (1 / 2 : ℝ) * Complex.I

/-- The curve beside the boundary of the first rectangle, at the time `τ`. -/
private def curve (s τ : ℝ) (x : ℝ × ℝ) : ℂ × ℝ × ℝ :=
  (turn (height s x) * place s x, height s x, τ)

private theorem place_re (s : ℝ) (x : ℝ × ℝ) : (place s x).re = (2 - s) * x.1 := by
  simp [place]

private theorem place_im (s : ℝ) (x : ℝ × ℝ) : (place s x).im = 1 / 2 := by
  simp [place]

/-- The boundary of the square consists of vertical and horizontal sides. -/
theorem sides_of_norm_eq_one {x : ℝ × ℝ} (h : ‖x‖ = 1) :
    |x.1| ≤ 1 ∧ |x.2| ≤ 1 ∧ (|x.1| = 1 ∨ |x.2| = 1) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le,
    (max_choice |x.1| |x.2|).imp (fun h' => h'.symm.trans h) fun h' => h'.symm.trans h⟩

private theorem abs_place_re {s : ℝ} (hs : |s| ≤ 1 / 4) (x : ℝ × ℝ) :
    |(place s x).re| = (2 - s) * |x.1| := by
  rw [place_re, abs_mul, abs_of_pos (by linarith [(abs_le.1 hs).2])]

private theorem norm_place_le {s : ℝ} (hs : |s| ≤ 1 / 4) {x : ℝ × ℝ} (hx : |x.1| ≤ 1) :
    ‖place s x‖ ≤ 11 / 4 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_place_re hs, place_im, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [abs_nonneg x.1, abs_le.1 hs]

/-- The vertical sides are far from the axis; the horizontal ones lie at two heights. -/
private theorem sides {s : ℝ} (hs : |s| ≤ 1 / 4) {x : ℝ × ℝ} (hx : ‖x‖ = 1) :
    |(place s x).re| = 2 - s ∨ height s x = 3 - s ∨ height s x = s ∧ x.2 = -1 := by
  refine (sides_of_norm_eq_one hx).2.2.imp (fun h => by rw [abs_place_re hs, h, mul_one])
    fun h => ?_
  refine ((abs_eq zero_le_one).1 h).imp (fun h => ?_) fun h => ⟨?_, h⟩ <;> rw [height, h] <;> ring

/-- There is no turn away from the middle heights. -/
theorem turn_eq_one {h : ℝ} (hh : h ≤ 3 / 4 ∨ 5 / 4 ≤ h) : turn h = 1 :=
  hh.elim turn_of_le turn_of_ge

private theorem curve_mem {s τ : ℝ} (hs : |s| ≤ 1 / 4) (hτ : τ ∈ Icc (1 / 2 : ℝ) (15 / 8))
    {x : ℝ × ℝ} (hx : ‖x‖ = 1) (h1 : s = 0 → τ ≠ 1)
    (h2 : 0 ≤ s → x.2 = -1 → x.1 = 0 → τ ≠ 1 + s * (2 - s)) :
    curve s τ x ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc) := by
  obtain ⟨hx1, hx2, -⟩ := sides_of_norm_eq_one hx
  have hs' := abs_le.1 hs
  have hsides := sides hs hx
  have hre := abs_place_re hs x
  have him := place_im s x
  have hnorm : |(turn (height s x) * place s x).im| ≤ 11 / 4 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact norm_place_le hs hx1
  have hh : height s x = 3 / 2 + (3 / 2 - s) * x.2 := rfl
  have hw := place_re s x
  rw [curve]
  generalize height s x = h at *
  generalize place s x = w at *
  have hflat : h ≤ 3 / 4 ∨ 5 / 4 ≤ h → (turn h : ℂ) * w = w := fun h3 => by
    rw [turn_eq_one h3, Circle.coe_one, one_mul]
  -- near the axis only the horizontal sides
  have hthin : |w.re| ≤ 1 → h = 3 - s ∨ h = s ∧ x.2 = -1 := fun h3 =>
    hsides.resolve_left fun h4 => by linarith
  refine ⟨(by linarith [hτ.1] : 0 < τ), ?_⟩
  rintro (((⟨h3 | h3, h4, h5⟩ | ⟨h3 | h3, h4⟩) | h3) | h3)
  · have h6 := h3.2.1
    rw [firstCoord_turn_mul, him] at h6
    norm_num at h6
  · rcases secondDepth_eq_zero h3.1 with h6 | h6 | h6
    · have h7 : 1 ≤ |(turn h * w).im| := h3.2.2 h6
      change h = 0 at h6
      rw [hflat (.inl (by linarith)), him] at h7
      norm_num [abs_of_pos] at h7
    · have h7 : |(turn h * w).re| = 1 := h3.2.1
      change h = 2 at h6
      rw [hflat (.inr (by linarith))] at h7
      rcases hthin h7.le with h8 | h8
      · linarith
      · linarith [h8.1]
    · change |(turn h * w).im| = 4 at h6
      linarith
  · change τ = 1 at h4
    have h5 : min (min (h * (3 - h)) (3 / 4)) (2 - |w.re|) = 0 := by
      rw [← firstDepth_turn_mul h w]
      exact h3.1
    have h6 := le_min_iff.1 h5.ge
    have h7 := (le_min_iff.1 h6.1).1
    refine h1 (le_antisymm ?_ ?_) h4
    · by_contra! h8
      have h9 : s ≤ h ∧ h ≤ 3 - s := by
        have := abs_le.1 hx2
        constructor <;> nlinarith
      have h10 : 0 < min (min (h * (3 - h)) (3 / 4)) (2 - |w.re|) := by
        refine lt_min (lt_min (mul_pos (by linarith) (by linarith)) (by norm_num)) ?_
        rw [hre]
        nlinarith [abs_nonneg x.1]
      linarith
    · by_contra! h10
      rcases hsides with h8 | h8 | ⟨h8, -⟩
      · linarith
      · rw [h8] at h7
        nlinarith
      · rw [h8] at h7
        nlinarith
  · change τ = 1 at h4
    have h5 : |(turn h * w).re| ≤ 1 := h3.2
    rcases secondDepth_eq_zero h3.1 with h6 | h6 | h6
    · change h = 0 at h6
      rw [hflat (.inl (by linarith))] at h5
      rcases hthin h5 with h7 | h7
      · linarith
      · exact h1 (by linarith [h7.1]) h4
    · change h = 2 at h6
      rw [hflat (.inr (by linarith))] at h5
      rcases hthin h5 with h7 | h7
      · linarith
      · linarith [h7.1]
    · change |(turn h * w).im| = 4 at h6
      linarith
  · have h4 : (firstCoord (turn h * w, h)).im = 0 := h3.1
    rw [firstCoord_turn_mul, him] at h4
    norm_num at h4
  · obtain ⟨h4, h5, h6⟩ := h3
    change (turn h * w).re = 0 at h4
    change 0 ≤ min (h * (2 - h)) (4 - |(turn h * w).im|) at h5
    change τ = 1 + min (h * (2 - h)) (4 - |(turn h * w).im|) at h6
    by_cases h7 : h ≤ 3 / 4 ∨ 5 / 4 ≤ h
    · rw [hflat h7] at h4
      have h8 : x.1 = 0 := (mul_eq_zero.1 (hw.symm.trans h4)).resolve_left (by linarith)
      have h10 := (le_min_iff.1 h5).1
      rcases hthin (by rw [h4]; norm_num) with h9 | h9
      · rw [h9] at h10
        nlinarith
      · refine h2 ?_ h9.2 h8 (h6.trans ?_)
        · rw [h9.1] at h10
          nlinarith
        · rw [← h9.1, min_eq_left]
          nlinarith [sq_nonneg (h - 1)]
    · push Not at h7
      have h8 : 15 / 16 ≤ min (h * (2 - h)) (4 - |(turn h * w).im|) :=
        le_min (by nlinarith) (by linarith)
      linarith [hτ.2]

/-- At late times there is only the second disc. -/
private theorem mem_of_late {z : ℂ} {h t : ℝ} (ht : 7 / 4 < t)
    (h2 : z.re = 0 → t ≠ 1 + secondDepth (z, h)) :
    (z, h, t) ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc) := by
  refine ⟨(by linarith : 0 < t), ?_⟩
  rintro ((h3 | h3) | h3)
  · linarith [(time_le_one_of_mem_sheet h3 : t ≤ 1)]
  · have h4 : t = 1 + firstDepth (z, h) := h3.2.2
    have h5 : firstDepth (z, h) ≤ 3 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · exact h2 h3.1 h3.2.2

variable {H : Type*} [Group H] {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H}

/-- At a late time the curve can be untwisted, and then it bounds a square. -/
private theorem isTrivialAlong_late
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) Φ)
    {s : ℝ} (hs : |s| ≤ 1 / 4) : IsTrivialAlong Φ (curve s (15 / 8)) := by
  have hs' := abs_le.1 hs
  have hflat : IsTrivialAlong Φ fun x => (place s x, height s x, (15 / 8 : ℝ)) := by
    refine (IsTrivialAlong.of_disc hΦ (f := fun x => (place s x, height s x, 15 / 8 + (1 - ‖x‖)))
      (by unfold place height; fun_prop) fun x hx => mem_of_late (by linarith)
        fun h1 h3 => ?_).congr fun x hx => by rw [hx, sub_self, add_zero]
    rw [place_re] at h1
    have h4 : x.1 = 0 := (mul_eq_zero.1 h1).resolve_left (by linarith)
    have h5 : ‖x‖ = |x.2| := by
      rw [Prod.norm_def, h4, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
    have h6 : secondDepth (place s x, height s x) ≤ height s x * (2 - height s x) := min_le_left _ _
    have h7 : height s x = 3 / 2 + (3 / 2 - s) * x.2 := rfl
    rw [h5] at h3 hx
    have h8 : 7 / 8 ≤ |x.2| := by nlinarith [sq_nonneg (height s x - 1)]
    have h9 : 5 / 4 * (7 / 8) ≤ (3 / 2 - s) * |x.2| :=
      mul_le_mul (by linarith) h8 (by norm_num) (by linarith)
    rcases abs_choice x.2 with h10 | h10 <;> rw [h10] at h9 h3 hx <;> nlinarith
  refine (IsTrivialAlong.of_homotopy hΦ (F := fun u x =>
    ((((1 - u : ℝ) : ℂ) * turn (height s x) + (u : ℝ)) * place s x, height s x, (15 / 8 : ℝ)))
    (by unfold place height; fun_prop) (fun u hu x hx => mem_of_late (by norm_num)
      fun h1 h3 => ?_) (hflat.congr fun x _ => by simp)).congr fun x _ => by simp [curve]
  by_cases h4 : height s x ≤ 3 / 4 ∨ 5 / 4 ≤ height s x
  · rw [turn_eq_one h4, Circle.coe_one, mul_one, ← Complex.ofReal_add, sub_add_cancel,
      Complex.ofReal_one, one_mul] at h1 h3
    have h6 : secondDepth (place s x, height s x) ≤ height s x * (2 - height s x) := min_le_left _ _
    rcases sides hs hx with h7 | h7 | ⟨h7, -⟩
    · rw [h1, abs_zero] at h7
      linarith
    · rw [h7] at h3 h6
      nlinarith
    · rw [h7] at h3 h6
      nlinarith
  · push Not at h4
    have h5 : ‖(((1 - u : ℝ) : ℂ) * turn (height s x) + (u : ℝ)) * place s x‖ ≤ 11 / 4 := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (norm_place_le hs (sides_of_norm_eq_one hx).1)
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (sub_nonneg.2 hu.2),
        Complex.norm_of_nonneg hu.1, sub_add_cancel]
    have h6 : 15 / 16 ≤ secondDepth ((((1 - u : ℝ) : ℂ) * turn (height s x) + (u : ℝ)) *
        place s x, height s x) :=
      le_min (by nlinarith) (by linarith [(Complex.abs_im_le_norm _).trans h5])
    linarith

/-- The curve moves freely along a segment of widths and times. -/
private theorem isTrivialAlong_of_segment
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) Φ)
    (s τ a b : ℝ) (h : ∀ u ∈ Icc (0 : ℝ) 1, |s + u * a| ≤ 1 / 4 ∧
      τ + u * b ∈ Icc (1 / 2 : ℝ) (15 / 8) ∧ (s + u * a = 0 → τ + u * b ≠ 1) ∧
        (0 ≤ s + u * a → τ + u * b ≠ 1 + (s + u * a) * (2 - (s + u * a))))
    (h' : IsTrivialAlong Φ (curve (s + a) (τ + b))) : IsTrivialAlong Φ (curve s τ) :=
  (IsTrivialAlong.of_homotopy hΦ (F := fun u => curve (s + u * a) (τ + u * b))
    (by unfold curve place height; fun_prop) (fun u hu x hx => curve_mem (h u hu).1 (h u hu).2.1 hx
      (h u hu).2.2.1 fun h0 _ _ => (h u hu).2.2.2 h0) (h'.congr fun x _ => by simp)).congr
    fun x _ => by simp

/-- **The meridian of the second disc is trivial.** -/
private theorem isTrivialAlong_meridian
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) Φ) :
    IsTrivialAlong Φ
      fun x => ((⟨1 / 16 * x.1, 1 / 2⟩ : ℂ), (1 / 8 : ℝ), 79 / 64 + 1 / 16 * x.2) := by
  have h8 : |(1 / 8 : ℝ)| ≤ 1 / 4 := by rw [abs_of_pos] <;> norm_num
  refine (IsTrivialAlong.of_annulus hΦ (G := fun y => curve (1 / 8) (79 / 64 + y.2 / 8) y.1)
    (a := 1 / 30) (b := 1 / 2) (by unfold curve place height; fun_prop) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x s hx hs h => curve_mem h8
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hx (by norm_num) fun _ h1 h2 h3 => ?_) ?_ ?_).congr
    fun x _ => ?_
  · have h4 := h h1 (by rw [h2]; norm_num)
    rw [show s = 0 by linarith] at h4
    norm_num at h4
  · refine isTrivialAlong_of_segment hΦ (1 / 8) (79 / 64 + -1 / 8) (-1 / 8) (-39 / 64)
      (fun u hu => ?_) <| isTrivialAlong_of_segment hΦ _ _ (-1 / 8) (11 / 8) (fun u hu => ?_) ?_
    · obtain ⟨hu0, hu1⟩ := hu
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
        fun h => ?_⟩
      · linarith
      · intro h1
        nlinarith
    · obtain ⟨hu0, hu1⟩ := hu
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
        fun h => ?_⟩
      · linarith
      · intro h1
        nlinarith
    · convert isTrivialAlong_late hΦ (s := -1 / 8) (by norm_num [abs_of_neg]) using 2 <;> norm_num
  · refine isTrivialAlong_of_segment hΦ (1 / 8) (79 / 64 + 1 / 8) 0 (33 / 64) (fun u hu => ?_) ?_
    · obtain ⟨hu0, hu1⟩ := hu
      rw [mul_zero, add_zero]
      refine ⟨h8, ⟨by linarith, by linarith⟩, by norm_num, fun _ h => ?_⟩
      linarith
    · convert isTrivialAlong_late hΦ h8 using 2 <;> norm_num
  · have h1 : height (1 / 8) (1 / 30 * x.1, -1) = 1 / 8 := by norm_num [height]
    refine Prod.ext ?_ (Prod.ext h1.symm (by simp only [curve]; ring))
    change _ = turn (height (1 / 8) (1 / 30 * x.1, -1)) * place (1 / 8) (1 / 30 * x.1, -1)
    rw [h1, turn_of_le (by norm_num), Circle.coe_one, one_mul]
    refine Complex.ext ?_ (place_im _ _).symm
    rw [place_re]
    ring

/-- Coordinates of the space in which the second disc is flat. -/
private def coords : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun y := (⟨y.1.re, y.2.1⟩, y.2.2, 1 + secondDepth (⟨0, y.2.1⟩, y.2.2) + y.1.im)
  invFun p := (⟨p.1.re, p.2.2 - (1 + secondDepth (p.1, p.2.1))⟩, p.1.im, p.2.1)
  left_inv y := Prod.ext (Complex.ext rfl (add_sub_cancel_left _ _)) rfl
  right_inv p := Prod.ext rfl (Prod.ext rfl (add_sub_cancel _ _))
  continuous_toFun := by
    have h1 : Continuous fun y : ℂ × ℝ × ℝ => (⟨y.1.re, y.2.1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun y : ℂ × ℝ × ℝ => (y.1.re, y.2.1)) (by fun_prop)
    have h2 : Continuous fun y : ℂ × ℝ × ℝ => (⟨0, y.2.1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun y : ℂ × ℝ × ℝ => ((0 : ℝ), y.2.1)) (by fun_prop)
    fun_prop
  continuous_invFun := by
    have h : Continuous fun p : ℂ × ℝ × ℝ =>
        (⟨p.1.re, p.2.2 - (1 + secondDepth (p.1, p.2.1))⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun p : ℂ × ℝ × ℝ => (p.1.re, p.2.2 - (1 + secondDepth (p.1, p.2.1)))) (by fun_prop)
    fun_prop

/-- The inside of the second rectangle without the two points in which the discs meet. -/
private def inside : Set (ℝ × ℝ) :=
  (Ioo 0 4 ×ˢ Ioo 0 2 ∪ Ioo (-4) 4 ×ˢ Ioo 0 (1 / 2) ∪ Ioo (-4) 0 ×ˢ Ioo 0 2 ∪
    Ioo (-4) 4 ×ˢ Ioo (1 / 2) (3 / 2)) ∪ Ioo (-4) 4 ×ˢ Ioo (3 / 2) 2

private theorem isPreconnected_inside : IsPreconnected inside := by
  have h : ∀ a b c d : ℝ, IsPreconnected (Ioo a b ×ˢ Ioo c d) := fun a b c d =>
    isPreconnected_Ioo.prod isPreconnected_Ioo
  refine .union (1, 7 / 4) ?_ ?_ (.union (1, 1) ?_ ?_ (.union (-1, 1 / 4) ?_ ?_
    (.union (1, 1 / 4) ?_ ?_ (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _) <;>
  norm_num

private theorem mem_inside {v : ℝ × ℝ} :
    v ∈ inside ↔ |v.1| < 4 ∧ 0 < v.2 ∧ v.2 < 2 ∧ (v.1 = 0 → v.2 ≠ 1 / 2 ∧ v.2 ≠ 3 / 2) := by
  simp only [inside, mem_union, mem_prod, mem_Ioo, abs_lt]
  constructor
  · rintro ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, fun h => ⟨fun h' => ?_,
      fun h' => ?_⟩⟩ <;> linarith
  · rintro ⟨h1, h3, h4, h5⟩
    rcases lt_trichotomy v.1 0 with h | h | h
    · exact .inl (.inl (.inr ⟨⟨h1.1, h⟩, h3, h4⟩))
    · rcases (h5 h).1.lt_or_gt with h6 | h6
      · exact .inl (.inl (.inl (.inr ⟨h1, h3, h6⟩)))
      · exact (h5 h).2.lt_or_gt.elim (fun h7 => .inl (.inr ⟨h1, h6, h7⟩)) fun h7 =>
          .inr ⟨h1, h7, h4⟩
    · exact .inl (.inl (.inl (.inl ⟨⟨h, h1.2⟩, h3, h4⟩)))

/-- **The second disc can be filled in.**  A cocycle on the complement of the sheet and of the two
discs extends over the second disc. -/
theorem exists_extension_secondDisc
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) Φ) :
    ∃ Ψ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H,
      IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc)) Ψ ∧
      ∀ {a b : ℂ × ℝ × ℝ} (p : Path a b),
        (∀ t, p t ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) →
          Ψ _ _ p = Φ _ _ p := by
  have hpos : IsOpen {p : ℂ × ℝ × ℝ | 0 < p.2.2} := isOpen_lt continuous_const (by fun_prop)
  have hin : IsOpen inside := by
    have h : ∀ a b c d : ℝ, IsOpen (Ioo a b ×ˢ Ioo c d) := fun a b c d => isOpen_Ioo.prod isOpen_Ioo
    exact (((h _ _ _ _).union (h _ _ _ _)).union (h _ _ _ _)).union (h _ _ _ _) |>.union
      (h _ _ _ _)
  have hd : ∀ v ∈ inside, 0 < secondDepth (⟨0, v.1⟩, v.2) := fun v hv => by
    obtain ⟨h1, h2, h3, -⟩ := mem_inside.1 hv
    exact lt_min (mul_pos h2 (by linarith)) (by linarith)
  have h15 : secondDepth (⟨0, 1 / 2⟩, 1 / 8) = 15 / 64 := by
    norm_num [secondDepth, abs_of_pos]
  refine hΦ.exists_extension_of_coords coords
    (hpos.sdiff (isClosed_sheet.union isClosed_firstDisc))
    (hpos.sdiff ((isClosed_sheet.union isClosed_firstDisc).union isClosed_secondDisc)) hin
    isPreconnected_inside (fun v hv => ⟨?_, ?_⟩) (fun y => ?_) (v₀ := (1 / 2, 1 / 8))
    (mem_inside.2 (by norm_num [abs_of_pos])) (r := 1 / 16) (by norm_num) (fun u h1 h2 => ⟨?_, ?_⟩)
    ((isTrivialAlong_meridian hΦ).congr fun x _ => ?_)
  · change 0 < 1 + secondDepth (⟨0, v.1⟩, v.2) + 0
    linarith [hd v hv]
  · have h0 := hd v hv
    obtain ⟨h1, h2, h3, h4⟩ := mem_inside.1 hv
    rintro (h5 | ⟨h5, h6, h7⟩)
    · have h6 : 1 + secondDepth (⟨0, v.1⟩, v.2) + 0 ≤ 1 := time_le_one_of_mem_sheet h5
      linarith
    · change (firstCoord (⟨0, v.1⟩, v.2)).im = 0 at h5
      change 1 + secondDepth (⟨0, v.1⟩, v.2) + 0 = 1 + firstDepth (⟨0, v.1⟩, v.2) at h7
      have h8 : firstDepth (⟨0, v.1⟩, v.2) ≤ 3 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have h9 : secondDepth (⟨0, v.1⟩, v.2) = min (v.2 * (2 - v.2)) (4 - |v.1|) := rfl
      by_cases h10 : v.2 ≤ 3 / 4 ∨ 5 / 4 ≤ v.2
      · have h11 : firstCoord (⟨0, v.1⟩, v.2) = ⟨0, v.1⟩ :=
          h10.elim (fun h => firstCoord_of_le h) fun h => firstCoord_of_ge h
        have h12 : firstDepth (⟨0, v.1⟩, v.2) = min (min (v.2 * (3 - v.2)) (3 / 4)) (2 - |0|) := by
          rw [firstDepth, h11]
        rw [h11] at h5
        change v.1 = 0 at h5
        rw [min_eq_left (by rw [h5, abs_zero]; nlinarith [sq_nonneg (v.2 - 1)])] at h9
        have h13 : v.2 * (2 - v.2) = 3 / 4 := by
          rw [abs_zero, sub_zero, min_eq_left ((min_le_right _ _).trans (by norm_num))] at h12
          rcases min_choice (v.2 * (3 - v.2)) (3 / 4) with h14 | h14 <;> linarith
        have h14 : (v.2 - 1 / 2) * (v.2 - 3 / 2) = 0 := by linear_combination -h13
        exact (mul_eq_zero.1 h14).elim (fun h => (h4 h5).1 (sub_eq_zero.1 h)) fun h =>
          (h4 h5).2 (sub_eq_zero.1 h)
      · push Not at h10
        have h11 : firstDepth (⟨0, v.1⟩, v.2) ≤ 2 - |(firstCoord (⟨0, v.1⟩, v.2)).re| :=
          min_le_right _ _
        have h12 := (norm_firstCoord (⟨0, v.1⟩, v.2)).ge.trans
          (Complex.norm_le_abs_re_add_abs_im _)
        rw [h5, abs_zero, add_zero] at h12
        have h13 := (Complex.abs_im_le_norm ⟨0, v.1⟩).trans h12
        change |v.1| ≤ _ at h13
        rcases min_choice (v.2 * (2 - v.2)) (4 - |v.1|) with h14 | h14
        · nlinarith
        · linarith
  · refine ⟨fun ⟨h0, h1⟩ => ⟨⟨h0, fun h => h1 (.inl h)⟩, fun ⟨h2, h3⟩ => h1 (.inr ?_)⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, fun h => h.elim h1 fun h3 => h2 ?_⟩⟩
    · refine ⟨congrArg Complex.re h2, (hd _ h3).le, ?_⟩
      change 1 + secondDepth (⟨0, y.2.1⟩, y.2.2) + y.1.im = 1 + secondDepth (⟨0, y.2.1⟩, y.2.2)
      rw [h2, Complex.zero_im, add_zero]
    · obtain ⟨h4, h5, h6⟩ := h3
      change y.1.re = 0 at h4
      change 0 ≤ secondDepth (⟨0, y.2.1⟩, y.2.2) at h5
      change 1 + secondDepth (⟨0, y.2.1⟩, y.2.2) + y.1.im =
        1 + secondDepth (⟨0, y.2.1⟩, y.2.2) at h6
      have h7 : y.1 = 0 := Complex.ext h4 (add_eq_left.1 h6)
      have h8 : 0 < secondDepth (⟨0, y.2.1⟩, y.2.2) := h5.lt_of_ne fun h8 =>
        h1 (.inl (.inr ⟨.inr ⟨h8.symm, by
          change |y.1.re| ≤ 1
          rw [h4, abs_zero]
          exact zero_le_one⟩, h6.trans (by rw [← h8, add_zero])⟩))
      obtain ⟨h9, h10⟩ := lt_min_iff.1 h8
      change 0 < y.2.2 * (2 - y.2.2) at h9
      change 0 < 4 - |y.2.1| at h10
      have h11 : 0 < y.2.2 := by
        by_contra! h
        nlinarith
      refine ⟨h7, mem_inside.2 ⟨by linarith, h11, by linarith [pos_of_mul_pos_right h9 h11.le],
        fun h12 => ?_⟩⟩
      have h13 : ∀ c : ℝ, (c = 1 / 2 ∨ c = 3 / 2) → y.2.2 ≠ c := fun c hc h13 => by
        refine h1 (.inr ?_)
        have h14 : y = (0, 0, c) := Prod.ext h7 (Prod.ext h12 h13)
        have h15 : firstCoord (0, c) = 0 := mul_zero _
        have h16 : firstDepth (0, c) = 3 / 4 := by
          rw [firstDepth, h15]
          rcases hc with rfl | rfl <;> norm_num
        have h17 : secondDepth (0, c) = 3 / 4 := by
          rw [secondDepth]
          rcases hc with rfl | rfl <;> norm_num
        have h18 : coords y = (0, c, 1 + secondDepth (0, c) + 0) := by
          rw [h14]
          rfl
        rw [h18]
        refine ⟨by rw [h15, Complex.zero_im], by rw [h16]; norm_num, ?_⟩
        change 1 + secondDepth (0, c) + 0 = 1 + firstDepth (0, c)
        rw [h16, h17, add_zero]
      exact ⟨h13 _ (.inl rfl), h13 _ (.inr rfl)⟩
  · change 0 < 1 + secondDepth (⟨0, 1 / 2⟩, 1 / 8) + u.im
    rw [h15]
    linarith [(abs_le.1 h2).1]
  · rintro (h5 | ⟨h5, h6, h7⟩)
    · have h6 : 1 + secondDepth (⟨0, 1 / 2⟩, 1 / 8) + u.im ≤ 1 := time_le_one_of_mem_sheet h5
      rw [h15] at h6
      linarith [(abs_le.1 h2).1]
    · change (firstCoord (⟨u.re, 1 / 2⟩, 1 / 8)).im = 0 at h5
      rw [firstCoord_of_le (by norm_num)] at h5
      norm_num at h5
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change 1 + secondDepth (⟨0, 1 / 2⟩, 1 / 8) + 1 / 16 * x.2 = 79 / 64 + 1 / 16 * x.2
    rw [h15]
    norm_num

end FurtherProofs.HaydenSundberg.Plumbing
