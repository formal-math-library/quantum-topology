/-
Tubes about the two discs of the plumbing model.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Exchange
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Model

/-!
# Tubes about the two discs of the plumbing model

Each disc of the model lies in coordinates of the whole space, in which it is a square and the
sheet near it is the strip about its boundary.  Near the common point of the boundaries the two
coordinates differ by the exchange of the discs.

## Main definitions

* `firstTube`, `secondTube`: the coordinates.

## Main results

* `isDiscTube_firstTube`, `isDiscTube_secondTube`: they are tubes of compressing discs.
* `firstTube_mem_firstDisc`, `secondTube_mem_secondDisc`: these discs are the discs of the model.
* `firstTube_eq`: the coordinates are exchanged near the common point.
-/

open Set

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The first coordinate of a turned place. -/
theorem firstCoord_turn_mul (z : ℝ) (w : ℂ) : firstCoord (turn z * w, z) = w := by
  rw [firstCoord, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

/-- The place with a given first coordinate. -/
theorem turn_mul_firstCoord (p : ℂ × ℝ) : turn p.2 * firstCoord p = p.1 := by
  rw [firstCoord, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]

/-- The height in the first rectangle as a function of the second coordinate of the square. -/
private def rise (a : ℝ) : ℝ := 1 + (a + max 0 a)

private theorem rise_min (σ : ℝ) : rise (min (σ - 1) ((σ - 1) / 2)) = σ := by
  rw [rise]
  rcases le_total σ 1 with h | h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private theorem min_rise (a : ℝ) : min (rise a - 1) ((rise a - 1) / 2) = a := by
  rw [rise]
  rcases le_total a 0 with h | h
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring

@[fun_prop]
private theorem continuous_rise : Continuous rise := by
  unfold rise
  fun_prop

/-- The coordinates about the first disc. -/
def firstTube : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun p := (turn (rise p.1.2 + p.2.2) * ⟨2 * p.1.1, 4 * p.2.1⟩, rise p.1.2 + p.2.2,
    1 + firstDepth (turn (rise p.1.2 + p.2.2) * ⟨2 * p.1.1, 4 * p.2.1⟩, rise p.1.2 + p.2.2) -
      p.2.2)
  invFun q :=
    (((firstCoord (q.1, q.2.1)).re / 2,
      min (q.2.1 - (1 + firstDepth (q.1, q.2.1) - q.2.2) - 1)
        ((q.2.1 - (1 + firstDepth (q.1, q.2.1) - q.2.2) - 1) / 2)),
      (firstCoord (q.1, q.2.1)).im / 4, 1 + firstDepth (q.1, q.2.1) - q.2.2)
  left_inv p := by
    have h := min_rise p.1.2
    simp only [sub_sub_cancel, add_sub_cancel_right, h, firstCoord_turn_mul]
    ext <;> simp
  right_inv q := by
    have h := turn_mul_firstCoord (q.1, q.2.1)
    simp only [rise_min, sub_add_cancel, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)),
      mul_div_cancel₀ _ (four_ne_zero (α := ℝ)), Complex.eta, h, sub_sub_cancel]
  continuous_toFun := by
    have h : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => (⟨2 * p.1.1, 4 * p.2.1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun p : (ℝ × ℝ) × ℝ × ℝ => (2 * p.1.1, 4 * p.2.1)) (by fun_prop)
    fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates about the second disc. -/
def secondTube : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun p := (⟨2 * p.2.1, 4 * p.1.1⟩, p.1.2 + 1 + p.2.2,
    1 + secondDepth (⟨2 * p.2.1, 4 * p.1.1⟩, p.1.2 + 1 + p.2.2) + p.2.2)
  invFun q :=
    ((q.1.im / 4, q.2.1 - (q.2.2 - (1 + secondDepth (q.1, q.2.1))) - 1), q.1.re / 2,
      q.2.2 - (1 + secondDepth (q.1, q.2.1)))
  left_inv p := by
    ext <;> simp
  right_inv q := by
    simp only [mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), sub_add_cancel,
      mul_div_cancel₀ _ (four_ne_zero (α := ℝ)), Complex.eta, add_sub_cancel]
  continuous_toFun := by
    have h : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => (⟨2 * p.2.1, 4 * p.1.1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun p : (ℝ × ℝ) × ℝ × ℝ => (2 * p.2.1, 4 * p.1.1)) (by fun_prop)
    fun_prop
  continuous_invFun := by fun_prop

/-- The depth of the first rectangle at a turned place. -/
theorem firstDepth_turn_mul (z : ℝ) (w : ℂ) :
    firstDepth (turn z * w, z) = min (min (z * (3 - z)) (3 / 4)) (2 - |w.re|) := by
  rw [firstDepth, firstCoord_turn_mul]

private theorem norm_eq_one_iff {x a : ℝ} :
    ‖(x, a)‖ = 1 ↔ |x| ≤ 1 ∧ |a| ≤ 1 ∧ (|x| = 1 ∨ |a| = 1) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · intro h
    have h1 := max_le_iff.1 h.le
    exact ⟨h1.1, h1.2, (max_choice |x| |a|).imp (fun h' => h'.symm.trans h)
      fun h' => h'.symm.trans h⟩
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact le_antisymm (max_le h1 h2) (h3 ▸ le_max_left _ _)
    · exact le_antisymm (max_le h1 h2) (h3 ▸ le_max_right _ _)

/-- The first disc has a tube of size `1 / 8`. -/
theorem isDiscTube_firstTube :
    IsDiscTube sheet firstTube.toOpenPartialHomeomorph (1 / 8) where
  mem_source _ _ _ := mem_univ _
  mem_iff := by
    rintro ⟨⟨x, a⟩, u, q⟩ h1 h2
    have h3 := max_le_iff.1 h1
    have h4 := max_le_iff.1 h2
    simp only [Real.norm_eq_abs] at h3 h4
    obtain ⟨z, hz⟩ : ∃ z, z = rise a + q := ⟨_, rfl⟩
    set w : ℂ := ⟨2 * x, 4 * u⟩ with hw
    have hp : firstTube ((x, a), u, q) =
        (turn z * w, z, 1 + min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) - q) := by
      rw [hz, ← firstDepth_turn_mul _ w]
      rfl
    show firstTube ((x, a), u, q) ∈ sheet ↔ _
    rw [hp]
    have hu : |w.im| ≤ 1 / 2 := by
      show |4 * u| ≤ 1 / 2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [h4.1]
    have hx : |w.re| ≤ 9 / 4 := by
      show |2 * x| ≤ 9 / 4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [h3.1]
    have hy : |(turn z * w).im| < 3 := by
      refine (Complex.abs_im_le_norm _).trans_lt ?_
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith)
    have hq := abs_le.1 h4.2
    have hra : (a ≤ 0 → rise a = 1 + a) ∧ (0 ≤ a → rise a = 1 + 2 * a) :=
      ⟨fun h => by rw [rise, max_eq_left h, add_zero], fun h => by rw [rise, max_eq_right h]; ring⟩
    -- the heights at which the second band can be met
    have hsec : secondDepth (turn z * w, z) = 0 → z = 0 ∨ z = 2 := fun h => by
      have h5 := min_choice (z * (2 - z)) (4 - |(turn z * w).im|)
      rw [show min (z * (2 - z)) (4 - |(turn z * w).im|) = 0 from h] at h5
      rcases h5 with h5 | h5
      · exact (mul_eq_zero.1 h5.symm).imp id fun h => by linarith
      · linarith
    have htwo : z = 2 → |(turn z * w).re| ≤ 1 →
        1 + min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) - q ≤ 1 → False := by
      rintro rfl h5 h6
      rw [turn_of_ge (by norm_num), Circle.coe_one, one_mul] at h5
      have h7 : |2 * x| ≤ 1 := h5
      have h8 : (3 / 4 : ℝ) ≤ min (min (2 * (3 - 2)) (3 / 4)) (2 - |2 * x|) :=
        le_min (le_min (by norm_num) le_rfl) (by linarith)
      linarith
    have hzero : z = 0 → |w.re| ≤ 1 →
        1 + min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) - q = 1 → ‖(x, a)‖ = 1 ∧ q = 0 := by
      rintro rfl h5 h6
      have h7 : |2 * x| ≤ 1 := h5
      have h8 : min (min (0 * (3 - 0)) (3 / 4)) (2 - |2 * x|) = 0 := by
        rw [zero_mul]
        exact (min_eq_left ((min_le_left _ _).trans (by linarith))).trans
          (min_eq_left (by norm_num))
      have h9 : q = 0 := by linarith
      refine ⟨norm_eq_one_iff.2 ?_, h9⟩
      have h10 : a = -1 := by
        rcases le_total a 0 with h | h
        · linarith [hra.1 h]
        · linarith [hra.2 h]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h7
      subst h10
      refine ⟨by linarith, by norm_num, Or.inr (by norm_num)⟩
    -- the boundary of the first rectangle
    have hrim : q = 0 → (min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) = 0 ↔ ‖(x, a)‖ = 1) := by
      rintro rfl
      rw [add_zero] at hz
      rw [norm_eq_one_iff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h5 : (0 ≤ z * (3 - z) ↔ |a| ≤ 1) ∧ (z * (3 - z) = 0 ↔ |a| = 1) := by
        rw [hz, abs_le, abs_eq zero_le_one]
        rcases le_total a 0 with h | h
        · rw [hra.1 h]
          refine ⟨⟨fun h' => ⟨by nlinarith, by linarith⟩, fun h' => by nlinarith⟩,
            ⟨fun h' => Or.inr ?_, ?_⟩⟩
          · rcases mul_eq_zero.1 h' with h' | h' <;> linarith
          · rintro (rfl | rfl) <;> linarith
        · rw [hra.2 h]
          refine ⟨⟨fun h' => ⟨by linarith, by nlinarith⟩, fun h' => by nlinarith⟩,
            ⟨fun h' => Or.inl ?_, ?_⟩⟩
          · rcases mul_eq_zero.1 h' with h' | h' <;> linarith
          · rintro (rfl | rfl) <;> linarith
      rw [← h5.1, ← h5.2]
      constructor
      · intro h6
        have h7 := le_min_iff.1 h6.ge
        have h8 := le_min_iff.1 h7.1
        refine ⟨by linarith [h7.2], h8.1, ?_⟩
        rcases min_choice (min (z * (3 - z)) (3 / 4)) (2 - 2 * |x|) with h9 | h9
        · rcases min_choice (z * (3 - z)) (3 / 4) with h10 | h10
          · exact Or.inr (by linarith)
          · linarith
        · exact Or.inl (by linarith)
      · rintro ⟨h6, h7, h8⟩
        refine le_antisymm ?_ (le_min (le_min h7 (by norm_num)) (by linarith))
        rcases h8 with h8 | h8
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans ((min_le_left _ _).trans h8.le)
    constructor
    · rintro (⟨h5 | h5, h6, h7⟩ | ⟨h5 | h5, h6⟩)
      · have h8 := h5.2.1
        rw [firstCoord_turn_mul] at h8
        linarith
      · rcases hsec h5.1 with h8 | h8
        · have h9 : 1 ≤ |(turn z * w).im| := h5.2.2 h8
          rw [h8, turn_of_le (by norm_num), Circle.coe_one, one_mul] at h9
          linarith
        · exact (htwo h8 h5.2.1.le h7).elim
      · have h7 := h5.1
        rw [firstDepth_turn_mul] at h7
        change min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) = 0 at h7
        have h8 : q = 0 := by
          change 1 + min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) - q = 1 at h6
          linarith
        exact ⟨(hrim h8).1 h7, h8⟩
      · rcases hsec h5.1 with h8 | h8
        · refine hzero h8 ?_ h6
          have h9 := h5.2
          change |(turn z * w).re| ≤ 1 at h9
          rwa [h8, turn_of_le (by norm_num), Circle.coe_one, one_mul] at h9
        · exact (htwo h8 h5.2 (le_of_eq h6)).elim
    · rintro ⟨h5, h6⟩
      have h7 := (hrim h6).2 h5
      refine Or.inr ⟨Or.inl ⟨(firstDepth_turn_mul z w).trans h7, ?_⟩, ?_⟩
      · rw [firstCoord_turn_mul]
        linarith
      · show 1 + min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) - q = 1
        rw [h7]
        linarith [show q = 0 from h6]

/-- The second disc has a tube of size `1 / 8`. -/
theorem isDiscTube_secondTube :
    IsDiscTube sheet secondTube.toOpenPartialHomeomorph (1 / 8) where
  mem_source _ _ _ := mem_univ _
  mem_iff := by
    rintro ⟨⟨x, a⟩, u, q⟩ h1 h2
    have h3 := max_le_iff.1 h1
    have h4 := max_le_iff.1 h2
    simp only [Real.norm_eq_abs] at h3 h4
    have hq := abs_le.1 h4.2
    have ha := abs_le.1 h3.2
    obtain ⟨z, hz⟩ : ∃ z, z = a + 1 + q := ⟨_, rfl⟩
    set y : ℂ := ⟨2 * u, 4 * x⟩ with hy
    have hd : secondDepth (y, z) = min (z * (2 - z)) (4 - 4 * |x|) := by
      rw [secondDepth]
      show min (z * (2 - z)) (4 - |4 * x|) = _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hp : secondTube ((x, a), u, q) = (y, z, 1 + min (z * (2 - z)) (4 - 4 * |x|) + q) := by
      rw [← hd, hz]
      rfl
    show secondTube ((x, a), u, q) ∈ sheet ↔ _
    rw [hp]
    have hu : |y.re| ≤ 1 / 4 := by
      show |2 * u| ≤ 1 / 4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [h4.1]
    -- the boundary of the second rectangle
    have hrim : q = 0 → (min (z * (2 - z)) (4 - 4 * |x|) = 0 ↔ ‖(x, a)‖ = 1) := by
      rintro rfl
      have h5 : z * (2 - z) = (1 - |a|) * (1 + |a|) := by
        rw [hz]
        linear_combination sq_abs a
      have h6 := abs_nonneg a
      rw [norm_eq_one_iff, h5]
      constructor
      · intro h7
        have h8 := le_min_iff.1 h7.ge
        refine ⟨by linarith, sub_nonneg.1 (nonneg_of_mul_nonneg_left h8.1 (by linarith)), ?_⟩
        rcases min_choice ((1 - |a|) * (1 + |a|)) (4 - 4 * |x|) with h9 | h9
        · refine Or.inr ?_
          rcases mul_eq_zero.1 (h9.symm.trans h7) with h | h <;> linarith
        · exact Or.inl (by linarith)
      · rintro ⟨h7, h8, h9⟩
        refine le_antisymm ?_ (le_min (mul_nonneg (by linarith) (by linarith)) (by linarith))
        rcases h9 with h9 | h9
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by rw [h9, sub_self, zero_mul])
    -- the first band can be met at the height zero only
    have hfirst : firstDepth (y, z) = 0 → |(firstCoord (y, z)).im| ≤ 1 →
        1 + min (z * (2 - z)) (4 - 4 * |x|) + q ≤ 1 → z = 0 := by
      intro h5 h6 h7
      have h8 := le_min_iff.1 h5.ge
      have h9 : 4 * |x| ≤ 3 := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
        refine (Complex.abs_im_le_norm y).trans ?_
        rw [← norm_firstCoord (y, z)]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h8.2])
      have h10 : z * (2 - z) ≤ 1 / 8 := by
        rcases min_choice (z * (2 - z)) (4 - 4 * |x|) with h | h <;> linarith
      have h11 : firstCoord (y, z) = y := by
        by_cases h : z ≤ 3 / 4
        · exact firstCoord_of_le h
        · exact firstCoord_of_ge (p := (y, z)) (by
            change 5 / 4 ≤ z
            by_contra h'
            nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) (sub_pos.2 (not_le.1 h'))])
      rw [firstDepth, h11] at h5
      change min (min (z * (3 - z)) (3 / 4)) (2 - |y.re|) = 0 at h5
      have h12 : z * (3 - z) = 0 := by
        rcases min_choice (min (z * (3 - z)) (3 / 4)) (2 - |y.re|) with h | h
        · rcases min_choice (z * (3 - z)) (3 / 4) with h' | h' <;> linarith
        · linarith
      exact (mul_eq_zero.1 h12).resolve_right fun h => by linarith
    constructor
    · rintro (⟨h5 | h5, h6, h7⟩ | ⟨h5 | h5, h6⟩)
      · have h8 : 1 ≤ |y.re| := h5.2.2 (hfirst h5.1 h5.2.1.le h7)
        linarith
      · have h8 : |y.re| = 1 := h5.2.1
        linarith
      · have h7 := hfirst h5.1 h5.2 (le_of_eq h6)
        have h8 : |4 * x| ≤ 1 := by
          have h := h5.2
          rwa [firstCoord_of_le (p := (y, z)) (by rw [h7]; norm_num)] at h
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h8
        have h9 : min (z * (2 - z)) (4 - 4 * |x|) = 0 := by
          rw [h7, zero_mul]
          exact min_eq_left (by linarith)
        have h10 : q = 0 := by
          change 1 + min (z * (2 - z)) (4 - 4 * |x|) + q = 1 at h6
          linarith
        exact ⟨(hrim h10).1 h9, h10⟩
      · have h7 : min (z * (2 - z)) (4 - 4 * |x|) = 0 := hd.symm.trans h5.1
        have h8 : q = 0 := by
          change 1 + min (z * (2 - z)) (4 - 4 * |x|) + q = 1 at h6
          linarith
        exact ⟨(hrim h8).1 h7, h8⟩
    · rintro ⟨h5, h6⟩
      have h7 := (hrim h6).2 h5
      refine Or.inr ⟨Or.inr ⟨hd.trans h7, ?_⟩, ?_⟩
      · show |y.re| ≤ 1
        linarith
      · show 1 + min (z * (2 - z)) (4 - 4 * |x|) + q = 1
        rw [h7]
        linarith [show q = 0 from h6]

/-- The square of the first coordinates is the first disc. -/
theorem firstTube_mem_firstDisc {p : ℝ × ℝ} (h : ‖p‖ ≤ 1) : firstTube (p, 0) ∈ firstDisc := by
  obtain ⟨x, a⟩ := p
  have h1 := max_le_iff.1 h
  simp only [Real.norm_eq_abs] at h1
  have h2 := abs_le.1 h1.2
  have h3 : 0 ≤ rise a ∧ rise a ≤ 3 := by
    rw [rise]
    rcases le_total a 0 with h | h
    · rw [max_eq_left h]
      constructor <;> linarith
    · rw [max_eq_right h]
      constructor <;> linarith
  change (turn (rise a + 0) * (⟨2 * x, 4 * 0⟩ : ℂ), rise a + 0, 1 + firstDepth
    (turn (rise a + 0) * ⟨2 * x, 4 * 0⟩, rise a + 0) - 0) ∈ firstDisc
  rw [add_zero, sub_zero]
  refine ⟨?_, ?_, rfl⟩
  · rw [firstCoord_turn_mul]
    exact mul_zero _
  · change 0 ≤ firstDepth (turn (rise a) * ⟨2 * x, 4 * 0⟩, rise a)
    rw [firstDepth_turn_mul]
    change 0 ≤ min (min (rise a * (3 - rise a)) (3 / 4)) (2 - |2 * x|)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_min (le_min (mul_nonneg h3.1 (by linarith)) (by norm_num)) (by linarith)

/-- The square of the second coordinates is the second disc. -/
theorem secondTube_mem_secondDisc {p : ℝ × ℝ} (h : ‖p‖ ≤ 1) : secondTube (p, 0) ∈ secondDisc := by
  obtain ⟨x, a⟩ := p
  have h1 := max_le_iff.1 h
  simp only [Real.norm_eq_abs] at h1
  have h2 := abs_le.1 h1.2
  change ((⟨2 * 0, 4 * x⟩ : ℂ), a + 1 + 0, 1 + secondDepth (⟨2 * 0, 4 * x⟩, a + 1 + 0) + 0) ∈
    secondDisc
  rw [add_zero, add_zero]
  refine ⟨mul_zero _, ?_, rfl⟩
  change 0 ≤ min ((a + 1) * (2 - (a + 1))) (4 - |4 * x|)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact le_min (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The two coordinates near the common point of the boundaries of the discs. -/
theorem firstTube_eq {p : (ℝ × ℝ) × ℝ × ℝ} (h1 : |p.1.1| ≤ 1 / 8) (h2 : |p.1.2 + 1| ≤ 1 / 8)
    (h3 : ‖p.2‖ ≤ 1 / 8) : firstTube p = secondTube (exchangeCoord p) := by
  obtain ⟨⟨x, a⟩, u, q⟩ := p
  have h4 := max_le_iff.1 h3
  simp only [Real.norm_eq_abs] at h1 h2 h4
  have ha := abs_le.1 h2
  have hq := abs_le.1 h4.2
  have hr : rise a = 1 + a := by rw [rise, max_eq_left (by linarith), add_zero]
  obtain ⟨z, hz⟩ : ∃ z, z = 1 + a + q := ⟨_, rfl⟩
  have h5 : firstTube ((x, a), u, q) =
      (⟨2 * x, 4 * u⟩, z, 1 + min (min (z * (3 - z)) (3 / 4)) (2 - |2 * x|) - q) := by
    have h := firstDepth_turn_mul z ⟨2 * x, 4 * u⟩
    rw [turn_of_le (by linarith), Circle.coe_one, one_mul] at h
    change (turn (rise a + q) * (⟨2 * x, 4 * u⟩ : ℂ), rise a + q, 1 + firstDepth
      (turn (rise a + q) * ⟨2 * x, 4 * u⟩, rise a + q) - q) = _
    rw [hr, ← hz, turn_of_le (by linarith), Circle.coe_one, one_mul, h]
  have h6 : secondTube (exchangeCoord ((x, a), u, q)) =
      (⟨2 * x, 4 * u⟩, z, 1 + min (z * (2 - z)) (4 - |4 * u|) + (a + 1)) := by
    change ((⟨2 * x, 4 * u⟩ : ℂ), q - 1 + 1 + (a + 1), 1 + min ((q - 1 + 1 + (a + 1)) *
      (2 - (q - 1 + 1 + (a + 1)))) (4 - |4 * u|) + (a + 1)) = _
    rw [show q - 1 + 1 + (a + 1) = z by rw [hz]; ring]
  have h7 : |2 * x| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h8 : |4 * u| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [h4.1]
  have h9 : z * (3 - z) ≤ 3 / 4 := by nlinarith
  have h10 : z * (2 - z) ≤ 3 / 4 := by nlinarith
  rw [h5, h6, min_eq_left (h9 : _ ≤ (3 / 4 : ℝ)), min_eq_left (by linarith),
    min_eq_left (by linarith)]
  congr 2
  rw [hz]
  ring

end FurtherProofs.HaydenSundberg.Plumbing
