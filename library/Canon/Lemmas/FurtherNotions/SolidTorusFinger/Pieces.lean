/-
The regions of the diagram of the solid torus with a finger.
-/
import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.Links3.Surface.DiscCut
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Diagram
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Discs

/-!
# The regions of the torus with a finger

The two coordinate circles and the graph `y = -cos x` cut the torus into four pieces: two triangles
below the horizontal circle, the lens above it and the rest, in which the basepoint lies.

## Main definitions

* `BorderedFloer.FingerTorus.piece`: the pieces in the plane.

## Main results

* `BorderedFloer.FingerTorus.connectedComponentIn_eq`: their images are the regions.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open scoped Real

namespace BorderedFloer.FingerTorus

/-- The pieces in the plane: `none` for the one at the basepoint, then the two triangles and the
lens. -/
def piece : Option (Fin 3) → Set ℂ
  | none => between 0 (2 * π) (fun x => max 0 (-Real.cos x)) fun x => 2 * π - max 0 (Real.cos x)
  | some 0 => between 0 (π / 2) (fun x => -Real.cos x) 0
  | some 1 => between (3 * π / 2) (2 * π) (fun x => -Real.cos x) 0
  | some 2 => between (π / 2) (3 * π / 2) 0 fun x => -Real.cos x

/-- A strip of the plane that covers the torus but for the curves. -/
def window : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 2 * π ∧ -max 0 (Real.cos z.re) < z.im ∧
    z.im < 2 * π - max 0 (Real.cos z.re)}

/-- The arcs and the circle. -/
theorem mem_curves (q : AngleTorus) : (q ∈ fingerTorus.alphaSet ↔ q.1 = 1 ∨ q.2 = 1) ∧
    (q ∈ fingerTorus.betaSet ↔ q.2 = Circle.exp (-(q.1 : ℂ).re)) := by
  constructor
  · constructor
    · rintro ((h | h) | h)
      · exact Or.inl (congrArg Prod.fst h)
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim0
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        fin_cases i
        · exact Or.inr ((Set.ext_iff.1 (range_horizontal 1) _).1 hi)
        · exact Or.inl ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
    · rintro (h | h)
      · exact Or.inr (mem_iUnion.2 ⟨1, (Set.ext_iff.1 (range_vertical 1) _).2 h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨0, (Set.ext_iff.1 (range_horizontal 1) _).2 h⟩)
  · exact ⟨fun h => (Set.ext_iff.1 range_finger q).1 (mem_iUnion.1 h).choose_spec,
      fun h => mem_iUnion.2 ⟨0, (Set.ext_iff.1 range_finger q).2 h⟩⟩

/-- In the strip the curves are the axis and the graph. -/
theorem mem_curves_of_window {z : ℂ} (hz : z ∈ window) :
    (proj z ∈ fingerTorus.alphaSet ↔ z.im = 0) ∧
      (proj z ∈ fingerTorus.betaSet ↔ z.im = -Real.cos z.re) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hπ := Real.pi_gt_three
  have hc := abs_le.1 (Real.abs_cos_le_one z.re)
  have hm : max 0 (Real.cos z.re) ≤ 1 := max_le zero_le_one hc.2
  have hm0 := le_max_left 0 (Real.cos z.re)
  have hm1 := le_max_right 0 (Real.cos z.re)
  rw [(mem_curves _).1, (mem_curves _).2]
  refine ⟨⟨?_, fun h => Or.inr ?_⟩, fun h => eq_of_exp_eq (h.trans ?_) (abs_lt.2 ⟨?_, ?_⟩),
    fun h => ?_⟩
  · rintro (h | h)
    · obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h : Circle.exp z.re = 1)
      have h5 : (0 : ℝ) < m := by nlinarith
      have h6 : (m : ℝ) < 1 := by nlinarith
      have : 0 < m := by exact_mod_cast h5
      have : m < 1 := by exact_mod_cast h6
      omega
    · exact eq_of_exp_eq ((h : Circle.exp z.im = 1).trans Circle.exp_zero.symm)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
  · show Circle.exp z.im = 1
    rw [h, Circle.exp_zero]
  · show Circle.exp (-((Circle.exp z.re : Circle) : ℂ).re) = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · linarith
  · linarith
  · show Circle.exp z.im = Circle.exp (-((Circle.exp z.re : Circle) : ℂ).re)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h]

/-- The strip is embedded in the torus. -/
theorem injOn_window : InjOn proj window := by
  rintro z ⟨h1, h2, h3, h4⟩ w ⟨k1, k2, k3, k4⟩ h
  have e := eq_of_exp_eq (congrArg Prod.fst h : Circle.exp z.re = Circle.exp w.re)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [e] at h3 h4
  exact Complex.ext e (eq_of_exp_eq (congrArg Prod.snd h : Circle.exp z.im = Circle.exp w.im)
    (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- The pieces are in the strip, off the axis and the graph. -/
theorem piece_subset {o : Option (Fin 3)} {z : ℂ} (hz : z ∈ piece o) :
    z ∈ window ∧ z.im ≠ 0 ∧ z.im ≠ -Real.cos z.re := by
  have hπ := Real.pi_gt_three
  have hc := abs_le.1 (Real.abs_cos_le_one z.re)
  have hm : max 0 (Real.cos z.re) ≤ 1 := max_le zero_le_one hc.2
  have hm0 := le_max_left 0 (Real.cos z.re)
  have hm1 := le_max_right 0 (Real.cos z.re)
  match o, hz with
  | none, ⟨h1, h2, h3, h4⟩ =>
    have h5 := (le_max_left 0 (-Real.cos z.re)).trans_lt h3
    have h6 := (le_max_right 0 (-Real.cos z.re)).trans_lt h3
    exact ⟨⟨h1, h2, by linarith, h4⟩, h5.ne', h6.ne'⟩
  | some 0, ⟨h1, h2, h3, h4⟩ =>
    have h4' : z.im < 0 := h4
    exact ⟨⟨h1, by linarith, by linarith, by linarith⟩, h4'.ne, h3.ne'⟩
  | some 1, ⟨h1, h2, h3, h4⟩ =>
    have h4' : z.im < 0 := h4
    exact ⟨⟨by linarith, h2, by linarith, by linarith⟩, h4'.ne, h3.ne'⟩
  | some 2, ⟨h1, h2, h3, h4⟩ =>
    have h3' : 0 < z.im := h3
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, h3'.ne', h4.ne⟩

/-- The side of the axis and that of the graph name the piece. -/
theorem mem_piece_of_lt {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 2 * π) :
    (-Real.cos z.re < z.im → z.im < 0 → z.re < π → z ∈ piece (some 0)) ∧
      (-Real.cos z.re < z.im → z.im < 0 → π ≤ z.re → z ∈ piece (some 1)) ∧
      (0 < z.im → z.im < -Real.cos z.re → z ∈ piece (some 2)) ∧
      (0 < z.im → -Real.cos z.re < z.im → z.im < 2 * π - max 0 (Real.cos z.re) →
        z ∈ piece none) := by
  have hπ := Real.pi_pos
  refine ⟨fun h2 h3 h4 => ⟨h0, not_le.1 fun h5 => ?_, h2, h3⟩,
    fun h2 h3 h4 => ⟨not_le.1 fun h5 => ?_, h1, h2, h3⟩,
    fun h2 h3 => ⟨not_le.1 fun h5 => ?_, not_le.1 fun h5 => ?_, h2, h3⟩,
    fun h2 h3 h4 => ⟨h0, h1, max_lt h2 h3, h4⟩⟩
  · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h5 (by linarith)]
  · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : π / 2 ≤ z.re) (by linarith)]
  · linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, h5⟩]
  · have := Real.cos_nonneg_of_mem_Icc (x := 2 * π - z.re) ⟨by linarith, by linarith⟩
    rw [Real.cos_two_pi_sub] at this
    linarith

/-- In the strip, off the axis and the graph, every point is in a piece. -/
theorem exists_mem_piece {z : ℂ} (hz : z ∈ window) (h0 : z.im ≠ 0) (hc : z.im ≠ -Real.cos z.re) :
    ∃ o, z ∈ piece o := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨k0, k1, k2, k3⟩ := mem_piece_of_lt h1 h2
  rcases lt_or_gt_of_ne h0 with h | h
  · have h5 : -Real.cos z.re < z.im := by
      rcases max_choice 0 (Real.cos z.re) with e | e <;> rw [e] at h3 <;> linarith
    exact (lt_or_ge z.re π).elim (fun h6 => ⟨_, k0 h5 h h6⟩) fun h6 => ⟨_, k1 h5 h h6⟩
  · exact (lt_or_gt_of_ne hc).elim (fun h6 => ⟨_, k2 h h6⟩) fun h6 => ⟨_, k3 h h6 h4⟩

/-- The pieces are disjoint. -/
theorem piece_unique {o o' : Option (Fin 3)} {z : ℂ} (h : z ∈ piece o) (h' : z ∈ piece o') :
    o = o' := by
  have hπ := Real.pi_pos
  have key : ∀ {z : ℂ}, z ∈ piece none → 0 < z.im ∧ -Real.cos z.re < z.im := fun h =>
    ⟨(le_max_left _ _).trans_lt h.2.2.1, (le_max_right _ _).trans_lt h.2.2.1⟩
  match o, o', h, h' with
  | none, none, _, _ | some 0, some 0, _, _ | some 1, some 1, _, _ | some 2, some 2, _, _ => rfl
  | none, some 0, h, h' | some 0, none, h', h | none, some 1, h, h' | some 1, none, h', h =>
    exact absurd (key h).1 (not_lt_of_gt h'.2.2.2)
  | none, some 2, h, h' | some 2, none, h', h => exact absurd (key h).2 (not_lt_of_gt h'.2.2.2)
  | some 0, some 1, h, h' | some 1, some 0, h', h => linarith [h.2.1, h'.1]
  | some 0, some 2, h, h' | some 2, some 0, h', h => linarith [h.2.1, h'.1]
  | some 1, some 2, h, h' | some 2, some 1, h', h => linarith [h'.2.1, h.1]

/-- Every point of the circle has an angle in a given interval. -/
theorem exists_angle (a : ℝ) (u : Circle) : ∃ x ∈ Ico a (a + 2 * π), Circle.exp x = u := by
  refine ⟨toIcoMod Real.two_pi_pos a (u : ℂ).arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]

/-- The pieces cover the torus but for the curves. -/
theorem compl_curves : (fingerTorus.alphaSet ∪ fingerTorus.betaSet)ᶜ = ⋃ o, proj '' piece o := by
  refine Set.ext fun (q : AngleTorus) => ⟨fun h => mem_iUnion.2 ?_, fun h => ?_⟩
  · obtain ⟨hA, hB⟩ := not_or.1 h
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ := exists_angle 0 q.1
    obtain ⟨y, ⟨h3, h4⟩, hy⟩ := exists_angle (-max 0 (Real.cos x)) q.2
    obtain rfl : proj ⟨x, y⟩ = q := Prod.ext hx hy
    have h1' : x ≠ 0 := fun h => hA ((mem_curves _).1.2 (Or.inl (by
      show Circle.exp x = 1
      rw [h, Circle.exp_zero])))
    have h3' : -max 0 (Real.cos x) ≠ y := fun h => by
      rcases max_choice 0 (Real.cos x) with e | e
      · refine hA ((mem_curves _).1.2 (Or.inr ?_))
        show Circle.exp y = 1
        rw [← h, e, neg_zero, Circle.exp_zero]
      · refine hB ((mem_curves _).2.2 ?_)
        show Circle.exp y = Circle.exp (-((Circle.exp x : Circle) : ℂ).re)
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← h, e]
    have hw : (⟨x, y⟩ : ℂ) ∈ window :=
      ⟨h1.lt_of_ne' h1', by simpa using h2, h3.lt_of_ne h3', by
        show y < _
        linarith⟩
    obtain ⟨o, ho⟩ := exists_mem_piece hw (fun h => hA ((mem_curves_of_window hw).1.2 h))
      fun h => hB ((mem_curves_of_window hw).2.2 h)
    exact ⟨o, _, ho, rfl⟩
  · obtain ⟨o, z, hz, rfl⟩ := mem_iUnion.1 h
    obtain ⟨hw, h0, hc⟩ := piece_subset hz
    exact not_or.2 ⟨fun h => h0 ((mem_curves_of_window hw).1.1 h),
      fun h => hc ((mem_curves_of_window hw).2.1 h)⟩

/-- The pieces are open and connected. -/
theorem piece_spec (o : Option (Fin 3)) : IsOpen (piece o) ∧ IsPreconnected (piece o) := by
  have hπ := Real.pi_gt_three
  have hc := Real.continuous_cos
  match o with
  | none =>
    have h1 : Continuous fun x => max 0 (-Real.cos x) := by fun_prop
    have h2 : Continuous fun x => 2 * π - max 0 (Real.cos x) := by fun_prop
    refine ⟨isOpen_between h1 h2, isPreconnected_between h1 h2 fun x _ => ?_⟩
    have := Real.abs_cos_le_one x
    have := max_le zero_le_one ((neg_le_abs (Real.cos x)).trans this)
    have := max_le zero_le_one ((le_abs_self (Real.cos x)).trans ‹|Real.cos x| ≤ 1›)
    linarith
  | some 0 =>
    exact ⟨isOpen_between hc.neg continuous_const, isPreconnected_between hc.neg continuous_const
      fun x hx => neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩)⟩
  | some 1 =>
    refine ⟨isOpen_between hc.neg continuous_const, isPreconnected_between hc.neg continuous_const
      fun x hx => neg_neg_of_pos ?_⟩
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | some 2 =>
    exact ⟨isOpen_between continuous_const hc.neg, isPreconnected_between continuous_const hc.neg
      fun x hx => neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2]))⟩

/-- The images of the pieces are disjoint. -/
theorem eq_of_mem_image {o o' : Option (Fin 3)} {q : AngleTorus} (h : q ∈ proj '' piece o)
    (h' : q ∈ proj '' piece o') : o = o' := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, e⟩ := h'
  rw [injOn_window (piece_subset hw).1 (piece_subset hz).1 e] at hw
  exact piece_unique hz hw

/-- **The regions** are the images of the pieces. -/
theorem connectedComponentIn_eq {o : Option (Fin 3)} {q : AngleTorus} (h : q ∈ proj '' piece o) :
    connectedComponentIn (fingerTorus.alphaSet ∪ fingerTorus.betaSet)ᶜ q = proj '' piece o :=
  Published3.connectedComponentIn_eq_of_partition (V := fun o => proj '' piece o)
    (fun o => isOpenMap_proj _ (piece_spec o).1)
    (fun o => (piece_spec o).2.image _ continuous_proj.continuousOn)
    (fun _ _ hne => disjoint_left.2 fun _ h h' => hne (eq_of_mem_image h h')) compl_curves h

end BorderedFloer.FingerTorus
