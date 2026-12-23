/-
The pair of pants in the plane: its boundary, and maps of the plane to it.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The pair of pants

Near every point the pair of pants is an open piece of a disc, with the three circles as boundary.
The part of it on one side of a vertical line moves radially to the circle round the hole there.
A strip about the imaginary axis, and the region between the outer circle and the circle of radius
`1` about a hole, are images of the plane.

## Main results

* `FurtherNotions.PantsBundle.exists_isOpenEmbedding_closedBall`: the boundary.
* `FurtherNotions.PantsBundle.exists_deformation`: the move to the circle round a hole.
* `FurtherNotions.PantsBundle.exists_strip`, `FurtherNotions.PantsBundle.exists_side`.
-/

open Set Metric Topology

noncomputable section

namespace FurtherNotions.PantsBundle

/-- Two subsets of the plane are locally homeomorphic by maps which are inverse to each other
between pieces of them. -/
theorem isOpenEmbedding_of_inverse {s t O O' : Set ℂ} (hO' : IsOpen O') {f g : ℂ → ℂ}
    (hf : ContinuousOn f O) (hg : ContinuousOn g O') (hfm : MapsTo f (s ∩ O) (t ∩ O'))
    (hgm : MapsTo g (t ∩ O') (s ∩ O)) (hgf : ∀ z ∈ s ∩ O, g (f z) = z)
    (hfg : ∀ w ∈ t ∩ O', f (g w) = w) :
    IsOpenEmbedding fun z : {z : s // (z : ℂ) ∈ O} => (⟨f z, (hfm ⟨z.1.2, z.2⟩).1⟩ : t) := by
  let h : {z : s // (z : ℂ) ∈ O} ≃ₜ {w : t // (w : ℂ) ∈ O'} :=
    { toFun := fun z => ⟨⟨f z, (hfm ⟨z.1.2, z.2⟩).1⟩, (hfm ⟨z.1.2, z.2⟩).2⟩
      invFun := fun w => ⟨⟨g w, (hgm ⟨w.1.2, w.2⟩).1⟩, (hgm ⟨w.1.2, w.2⟩).2⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (hgf _ ⟨z.1.2, z.2⟩))
      right_inv := fun w => Subtype.ext (Subtype.ext (hfg _ ⟨w.1.2, w.2⟩))
      continuous_toFun := ((hf.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun z => z.2).subtype_mk _).subtype_mk _
      continuous_invFun := ((hg.comp_continuous (continuous_subtype_val.comp
        continuous_subtype_val) fun w => w.2).subtype_mk _).subtype_mk _ }
  exact (hO'.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

/-- **The boundary of the pair of pants.**  Near each of its points the pair of pants is an open
piece of the closed unit disc, and the point is on the unit circle if it is on one of the three
circles. -/
theorem exists_isOpenEmbedding_closedBall (z : pants) :
    ∃ (U : Set pants) (hz : z ∈ U) (j : U → closedBall (0 : ℂ) 1), IsOpen U ∧ IsOpenEmbedding j ∧
      (‖(j ⟨z, hz⟩ : ℂ)‖ = 1 ↔
        ‖(z : ℂ)‖ = 3 ∨ ‖(z : ℂ) + 1‖ = 1 / 2 ∨ ‖(z : ℂ) - 1‖ = 1 / 2) := by
  obtain ⟨z, hz3, hz1, hz2⟩ := z
  by_cases h : 1 / 2 < ‖z + 1‖ ∧ 1 / 2 < ‖z - 1‖
  · let O : Set ℂ := {z | 1 / 2 < ‖z + 1‖ ∧ 1 / 2 < ‖z - 1‖}
    have hO : IsOpen O := IsOpen.and (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt continuous_const (by fun_prop))
    have hj := isOpenEmbedding_of_inverse (s := pants) (t := closedBall (0 : ℂ) 1) (O := O)
      (O' := (fun w : ℂ => 3 * w) ⁻¹' O) (hO.preimage (by fun_prop)) (f := fun z => z / 3)
      (g := fun w => 3 * w) (by fun_prop) (by fun_prop)
      (fun z hz => ⟨by
        rw [mem_closedBall_zero_iff, norm_div]
        have := hz.1.1
        norm_num
        linarith, by
        rw [mem_preimage, mul_div_cancel₀ _ (by norm_num)]
        exact hz.2⟩)
      (fun w hw => ⟨⟨by
        have := mem_closedBall_zero_iff.1 hw.1
        rw [norm_mul]
        norm_num
        linarith, hw.2.1.le, hw.2.2.le⟩, hw.2⟩)
      (fun z _ => mul_div_cancel₀ _ (by norm_num)) (fun w _ => mul_div_cancel_left₀ _ (by norm_num))
    refine ⟨{z | (z : ℂ) ∈ O}, h, _, hO.preimage continuous_subtype_val, hj, ?_⟩
    show ‖z / 3‖ = 1 ↔ ‖z‖ = 3 ∨ ‖z + 1‖ = 1 / 2 ∨ ‖z - 1‖ = 1 / 2
    rw [norm_div, or_iff_left (by rintro (h' | h') <;> linarith [h.1, h.2])]
    norm_num
    constructor <;> intro <;> linarith
  · obtain ⟨c, hc, hcz⟩ : ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ‖z - c‖ = 1 / 2 := by
      rw [not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · exact ⟨-1, Or.inr rfl, by rw [sub_neg_eq_add]; exact le_antisymm h hz1⟩
      · exact ⟨1, Or.inl rfl, le_antisymm h hz2⟩
    have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
    have hcp : ∀ w : ℂ, w ∈ pants ↔ ‖w‖ ≤ 3 ∧ 1 / 2 ≤ ‖w + c‖ ∧ 1 / 2 ≤ ‖w - c‖ := by
      intro w
      rcases hc with rfl | rfl
      · rfl
      · rw [sub_neg_eq_add, ← sub_eq_add_neg, and_comm (b := 1 / 2 ≤ ‖w + 1‖)]
        rfl
    let O : Set ℂ := {w | ‖w‖ < 3 ∧ 1 / 2 < ‖w + c‖ ∧ w ≠ c}
    have hO : IsOpen O := IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
      (IsOpen.and (isOpen_lt continuous_const (by fun_prop)) isOpen_ne)
    have hzO : z ∈ O := by
      refine ⟨?_, ?_, fun e => by rw [e, sub_self, norm_zero] at hcz; norm_num at hcz⟩
      · have := norm_add_le (z - c) c
        rw [sub_add_cancel, hcn, hcz] at this
        linarith
      · have := norm_sub_le (z + c) (z - c)
        rw [show z + c - (z - c) = 2 * c by ring, norm_mul, hcn, hcz] at this
        norm_num at this
        linarith
    let O' : Set ℂ := {w | w ≠ 0} ∩ (fun w => c + (2 * w)⁻¹) ⁻¹' O
    have hg : ContinuousOn (fun w : ℂ => c + (2 * w)⁻¹) {w | w ≠ 0} :=
      continuousOn_const.add (ContinuousOn.inv₀ (by fun_prop) fun w hw =>
        mul_ne_zero two_ne_zero hw)
    have hinv : ∀ w : ℂ, w ≠ c → c + (2 * (2 * (w - c))⁻¹)⁻¹ = w := fun w hw => by
      have := sub_ne_zero.2 hw
      field_simp
      ring
    have hj := isOpenEmbedding_of_inverse (s := pants) (t := closedBall (0 : ℂ) 1) (O := O)
      (O' := O') (hg.isOpen_inter_preimage isOpen_ne hO) (f := fun z => (2 * (z - c))⁻¹)
      (g := fun w => c + (2 * w)⁻¹)
      (ContinuousOn.inv₀ (by fun_prop) fun w hw => mul_ne_zero two_ne_zero (sub_ne_zero.2 hw.2.2))
      (hg.mono inter_subset_left)
      (fun w hw => ⟨by
        have h1 := ((hcp w).1 hw.1).2.2
        rw [mem_closedBall_zero_iff, norm_inv, norm_mul, Complex.norm_ofNat]
        exact inv_le_one_of_one_le₀ (by linarith),
        inv_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 hw.2.2.2)), by
        rw [mem_preimage, hinv _ hw.2.2.2]
        exact hw.2⟩)
      (fun w hw => ⟨(hcp _).2 ⟨hw.2.2.1.le, hw.2.2.2.1.le, by
        have h1 := mem_closedBall_zero_iff.1 hw.1
        have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw.2.1
        rw [add_sub_cancel_left, norm_inv, norm_mul, Complex.norm_ofNat, one_div]
        exact inv_anti₀ (by positivity) (by linarith)⟩, hw.2.2⟩)
      (fun w hw => hinv w hw.2.2.2)
      (fun w hw => by
        have := hw.2.1
        rw [add_sub_cancel_left]
        field_simp)
    refine ⟨{z | (z : ℂ) ∈ O}, hzO, _, hO.preimage continuous_subtype_val, hj, iff_of_true ?_ ?_⟩
    · show ‖(2 * (z - c))⁻¹‖ = 1
      rw [norm_inv, norm_mul, hcz]
      norm_num
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inr hcz)
      · rw [sub_neg_eq_add] at hcz
        exact Or.inr (Or.inl hcz)

/-- A point of the disc of radius `3` far from the two centres is in the pair of pants. -/
theorem mem_pants_of_sq {c : ℝ} (hc : c = 1 ∨ c = -1) {w : ℂ} (h : ‖w‖ ≤ 3)
    (h1 : 1 / 4 ≤ (w.re - c) ^ 2 + w.im ^ 2) (h2 : 1 / 4 ≤ (w.re + c) ^ 2 + w.im ^ 2) :
    w ∈ pants := by
  have key : ∀ b : ℝ, 1 / 4 ≤ (w.re - b) ^ 2 + w.im ^ 2 → 1 / 2 ≤ ‖w - b‖ := fun b hb => by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linarith
  rcases hc with rfl | rfl
  · exact ⟨h, by simpa using key (-1) (by simpa using h2), by simpa using key 1 h1⟩
  · exact ⟨h, by simpa using key (-1) h1, by simpa using key 1 (by linarith [h2])⟩

/-- The centres are at distance at least `1 / 2` from the points of the pair of pants. -/
theorem le_norm_sub_of_mem {c : ℝ} (hc : c = 1 ∨ c = -1) {w : ℂ} (hw : w ∈ pants) :
    1 / 2 ≤ ‖w - c‖ := by
  rcases hc with rfl | rfl
  · simpa using hw.2.2
  · simpa using hw.2.1

/-- **The move to a hole.**  The part of the pair of pants to one side of a vertical line moves,
inside the pair of pants, to the circle round the hole on that side. -/
theorem exists_deformation {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ g : C({z : pants // -(1 / 4) ≤ c * (z : ℂ).re} × unitInterval, pants),
      (∀ z, g (z, 0) = z) ∧ ∀ z, ‖(g (z, 1) : ℂ) - c‖ = 1 / 2 := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  let v : {z : pants // -(1 / 4) ≤ c * (z : ℂ).re} × unitInterval → ℂ := fun p =>
    c + ((1 - (p.2 : ℝ) + p.2 * (1 / (2 * ‖(p.1.1 : ℂ) - c‖)) : ℝ) : ℂ) * ((p.1.1 : ℂ) - c)
  have hpos : ∀ z : pants, 1 / 2 ≤ ‖(z : ℂ) - c‖ := fun z => le_norm_sub_of_mem hc z.2
  have hn : ∀ p, ‖v p - c‖ = (1 - (p.2 : ℝ)) * ‖(p.1.1 : ℂ) - c‖ + p.2 * (1 / 2) := fun p => by
    have h1 := hpos p.1.1
    have h2 : 0 ≤ 1 - (p.2 : ℝ) + p.2 * (1 / (2 * ‖(p.1.1 : ℂ) - c‖)) :=
      add_nonneg (sub_nonneg.2 p.2.2.2) (mul_nonneg p.2.2.1 (by positivity))
    simp only [v]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
    field_simp
  have hcont : Continuous v := by
    have h0 : ∀ p : {z : pants // -(1 / 4) ≤ c * (z : ℂ).re} × unitInterval,
        2 * ‖(p.1.1 : ℂ) - c‖ ≠ 0 := fun p => by
      have := hpos p.1.1
      positivity
    have h1 : Continuous fun p : {z : pants // -(1 / 4) ≤ c * (z : ℂ).re} × unitInterval =>
        1 / (2 * ‖(p.1.1 : ℂ) - c‖) := continuous_const.div (by fun_prop) h0
    fun_prop
  have hmem : ∀ p, v p ∈ pants := by
    intro p
    obtain ⟨⟨⟨z, hz⟩, hre⟩, t, ht0, ht1⟩ := p
    set k : ℝ := 1 / (2 * ‖z - c‖) with hk
    have hd : 1 / 2 ≤ ‖z - c‖ := le_norm_sub_of_mem hc hz
    have hk0 : 0 < k := by positivity
    have hk1 : k ≤ 1 := by
      rw [hk, div_le_one (by positivity)]
      linarith
    have hv : v (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩) =
        ((1 - t + t * k : ℝ) : ℂ) * z + ((t * (1 - k) * c : ℝ) : ℂ) := by
      simp only [v, ← hk]
      push_cast
      ring
    have hnv := hn (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩)
    simp only at hnv
    have hre' : c * (v (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩)).re =
        (1 - t + t * k) * (c * z.re) + t * (1 - k) := by
      rw [hv]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      linear_combination t * (1 - k) * hcc
    have hlow : -(1 / 4) ≤ c * (v (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩)).re := by
      rw [hre']
      have h1 : 0 ≤ 1 - t + t * k := by nlinarith
      have h2 : 1 - t + t * k ≤ 1 := by nlinarith
      have h3 : 0 ≤ t * (1 - k) := mul_nonneg ht0 (by linarith)
      nlinarith
    refine mem_pants_of_sq hc ?_ ?_ ?_
    · rw [hv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by nlinarith),
        norm_mul, Real.norm_of_nonneg (mul_nonneg ht0 (by linarith)),
        show ‖c‖ = 1 by rcases hc with rfl | rfl <;> simp]
      have h3 : ‖z‖ ≤ 3 := hz.1
      have h1 : 0 ≤ 1 - t + t * k := by nlinarith
      have h4 : 0 ≤ t * (1 - k) := mul_nonneg ht0 (by linarith)
      nlinarith
    · have h1 : 1 / 2 ≤ ‖v (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩) - c‖ := by
        rw [hnv]
        nlinarith
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.le_sqrt' (by norm_num)] at h1
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] at h1
      linarith
    · nlinarith [sq_nonneg (v (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩)).im,
        sq_nonneg (v (⟨⟨z, hz⟩, hre⟩, ⟨t, ht0, ht1⟩)).re]
  refine ⟨⟨fun p => ⟨v p, hmem p⟩, hcont.subtype_mk _⟩, fun z => Subtype.ext ?_, fun z => ?_⟩
  · show v (z, 0) = z
    simp [v]
  · show ‖v (z, 1) - c‖ = 1 / 2
    rw [hn]
    simp

/-- **The strip.**  The plane maps to the pair of pants, inversely to the coordinates on the strip
about the imaginary axis. -/
theorem exists_strip : ∃ f : C(ℝ × ℝ, pants), ∀ z : pants, |(z : ℂ).re| ≤ 1 / 4 →
    f ((z : ℂ).re, (z : ℂ).im) = z := by
  let w : ℝ × ℝ → ℂ := fun p => ((max (-(1 / 4)) (min (1 / 4) p.1) : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
  let k : ℝ × ℝ → ℝ := fun p => 3 / max 3 ‖w p‖
  have hw : Continuous w := by fun_prop
  have hm : ∀ p, 0 < max 3 ‖w p‖ := fun p => lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk : Continuous k := continuous_const.div (by fun_prop) fun p => (hm p).ne'
  have hk0 : ∀ p, 0 < k p := fun p => div_pos (by norm_num) (hm p)
  have hk1 : ∀ p, k p ≤ 1 := fun p => (div_le_one (hm p)).2 (le_max_left _ _)
  have hre : ∀ p, |(w p).re| ≤ 1 / 4 := fun p => by
    have : (w p).re = max (-(1 / 4)) (min (1 / 4) p.1) := by simp [w]
    rw [this, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hkre : ∀ p, |((k p : ℂ) * w p).re| ≤ 1 / 4 := fun p => by
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos (hk0 p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hk1 p)).trans (hre p)
  refine ⟨⟨fun p => ⟨(k p : ℂ) * w p, mem_pants_of_sq (c := 1) (Or.inl rfl) ?_ ?_ ?_⟩,
    (by fun_prop : Continuous fun p => (k p : ℂ) * w p).subtype_mk _⟩, fun z hz =>
      Subtype.ext ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 p).le, div_mul_eq_mul_div,
      div_le_iff₀ (hm p)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  · have h1 := abs_le.1 (hkre p)
    nlinarith [sq_nonneg ((k p : ℂ) * w p).im]
  · have h1 := abs_le.1 (hkre p)
    nlinarith [sq_nonneg ((k p : ℂ) * w p).im]
  · have h1 := abs_le.1 hz
    have h2 : w ((z : ℂ).re, (z : ℂ).im) = z := by
      simp only [w]
      rw [min_eq_right h1.2, max_eq_right h1.1, Complex.re_add_im]
    show ((k _ : ℝ) : ℂ) * w _ = z
    simp only [k]
    rw [h2, max_eq_left z.2.1, div_self (by norm_num), Complex.ofReal_one, one_mul]

/-- **The region outside the circle of radius `1` about a hole.**  The plane maps to the pair of
pants, the vertical lines `r = 0` and `r = 3` to the circle of radius `1` about the hole and to the
outer circle. -/
theorem exists_side {c : ℝ} (hc : c = 1 ∨ c = -1) : ∃ f : C(ℝ × ℝ, pants),
    (∀ t : unitInterval, (f (0, Real.pi * t - Real.pi / 2) : ℂ) =
      c * (1 - Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))) ∧
    (∀ r ∈ Icc (0 : ℝ) 3, (f (r, -(Real.pi / 2)) : ℂ) = -(c * r * Complex.I)) ∧
    (∀ r ∈ Icc (0 : ℝ) 3, (f (r, Real.pi / 2) : ℂ) = c * r * Complex.I) ∧
    ∀ x, |x| ≤ 2 * Real.pi / 3 → (f (3, x) : ℂ) = 3 * c * Complex.exp (x * Complex.I) := by
  let x : ℝ × ℝ → ℝ := fun p => max (-(2 * Real.pi / 3)) (min (2 * Real.pi / 3) p.2)
  let ρ : ℝ × ℝ → ℝ := fun p => min 3 (max p.1 (max 0 (2 * Real.cos (x p))))
  let w : ℝ × ℝ → ℂ := fun p => c * ρ p * Complex.exp (x p * Complex.I)
  have hπ := Real.pi_pos
  have hx : Continuous x := by fun_prop
  have hρ : Continuous ρ := continuous_const.min
    (continuous_fst.max (continuous_const.max (continuous_const.mul (Real.continuous_cos.comp hx))))
  have hw : Continuous w := by fun_prop
  have hxe : ∀ r y, |y| ≤ 2 * Real.pi / 3 → x (r, y) = y := fun r y hy => by
    simp only [x]
    rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p =>
    le_min (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  have hρc : ∀ p, 2 * Real.cos (x p) ≤ ρ p := fun p =>
    le_min (by linarith [Real.cos_le_one (x p)]) ((le_max_right _ _).trans (le_max_right _ _))
  have hcos : ∀ p, -(1 / 2) ≤ Real.cos (x p) := fun p => by
    have h1 : |x p| ≤ 2 * Real.pi / 3 :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    rw [← Real.cos_abs]
    refine le_trans (le_of_eq ?_)
      (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1)
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hre : ∀ p, (w p).re = c * ρ p * Real.cos (x p) := fun p => by
    simp only [w]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ∀ p, (w p).im = c * ρ p * Real.sin (x p) := fun p => by
    simp only [w]
    rw [← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hsq : ∀ (p) (b : ℝ), (w p).im ^ 2 + ((w p).re + b * c) ^ 2 =
      ρ p ^ 2 + 2 * b * ρ p * Real.cos (x p) + b ^ 2 := fun p b => by
    rw [hre, him]
    linear_combination (ρ p ^ 2 * Real.sin (x p) ^ 2 + (ρ p * Real.cos (x p) + b) ^ 2) * hcc +
      ρ p ^ 2 * Real.sin_sq_add_cos_sq (x p)
  refine ⟨⟨fun p => ⟨w p, mem_pants_of_sq hc ?_ ?_ ?_⟩, hw.subtype_mk _⟩, fun t => ?_,
    fun r hr => ?_, fun r hr => ?_, fun y hy => ?_⟩
  · simp only [w]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (hρ0 p),
      show ‖c‖ = 1 by rcases hc with rfl | rfl <;> simp, one_mul]
    exact min_le_left _ _
  · have h1 := hsq p (-1)
    nlinarith [hρ0 p, hρc p]
  · have h1 := hsq p 1
    nlinarith [hρ0 p, hcos p, sq_nonneg (ρ p - 1 / 2)]
  · have hs : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hπ.le t.2.1) (mul_le_of_le_one_right hπ.le t.2.2)
    have hy : x (0, Real.pi * t - Real.pi / 2) = Real.pi * t - Real.pi / 2 :=
      hxe 0 _ (abs_le.2 (by constructor <;> nlinarith [t.2.1, t.2.2]))
    have hr : ρ (0, Real.pi * t - Real.pi / 2) = 2 * Real.sin (Real.pi * t) := by
      simp only [ρ]
      rw [hy, Real.cos_sub_pi_div_two, max_eq_right (by positivity : 0 ≤ 2 * Real.sin _),
        max_eq_right (by positivity), min_eq_right (by linarith [Real.sin_le_one (Real.pi * t)])]
    show c * (ρ _ : ℂ) * Complex.exp (x _ * Complex.I) = _
    have e1 : Complex.exp (-(Real.pi * (t : ℝ)) * Complex.I) *
        Complex.exp (Real.pi * (t : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    have e2 : Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I) =
        Complex.exp (Real.pi * (t : ℝ) * Complex.I) *
          Complex.exp (Real.pi * (t : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    have e3 : Complex.exp (((Real.pi * t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Real.pi * (t : ℝ) * Complex.I) * -Complex.I := by
      rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [hr, hy, e3, e2]
    push_cast
    rw [Complex.sin]
    linear_combination (-(c : ℂ) * (Complex.exp (-(Real.pi * (t : ℝ)) * Complex.I) -
      Complex.exp (Real.pi * (t : ℝ) * Complex.I)) *
        Complex.exp (Real.pi * (t : ℝ) * Complex.I)) * Complex.I_sq + (c : ℂ) * e1
  · have hy : x (r, -(Real.pi / 2)) = -(Real.pi / 2) :=
      hxe r _ (abs_le.2 (by constructor <;> linarith))
    have hr' : ρ (r, -(Real.pi / 2)) = r := by
      simp only [ρ]
      rw [hy, Real.cos_neg, Real.cos_pi_div_two, mul_zero, max_self, max_eq_left hr.1,
        min_eq_right hr.2]
    show c * (ρ _ : ℂ) * Complex.exp (x _ * Complex.I) = _
    rw [hr', hy]
    push_cast
    rw [← neg_div, Complex.exp_neg_pi_div_two_mul_I]
    ring
  · have hy : x (r, Real.pi / 2) = Real.pi / 2 :=
      hxe r _ (abs_le.2 (by constructor <;> linarith))
    have hr' : ρ (r, Real.pi / 2) = r := by
      simp only [ρ]
      rw [hy, Real.cos_pi_div_two, mul_zero, max_self, max_eq_left hr.1, min_eq_right hr.2]
    show c * (ρ _ : ℂ) * Complex.exp (x _ * Complex.I) = _
    rw [hr', hy]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  · have hr' : ρ (3, y) = 3 := min_eq_left (le_max_left _ _)
    show c * (ρ _ : ℂ) * Complex.exp (x _ * Complex.I) = _
    rw [hr', hxe 3 y hy]
    push_cast
    ring

end FurtherNotions.PantsBundle
