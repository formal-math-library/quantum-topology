/-
Switching the crossing of the curve winding twice under and over a line.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.DoubleLineSwitch
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.SweepWord

/-!
# The switch of the curve winding twice with a line between its strands

Switching the crossing of the two strands with the line between them leaves the first axis above
the line above the first axis.

## Main results

* `Homfly.TorusLoop.element_triple_sub_middle`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set TorusAlgebra
open scoped Manifold ContDiff

/-- The angles of the line between the two parallel copies of the first axis. -/
def splitY : Fin (1 + 1 + 1) → ℝ → ℝ :=
  Fin.append (Fin.append (fun j θ => lineY 1 0 j θ + 1 / 2) fun j θ => lineY 1 (-1) j θ + 0)
    fun j θ => lineY 1 0 j θ + -(1 / 2)

/-- The heights of the line between the two parallel copies of the first axis. -/
def splitH : Fin (1 + 1 + 1) → ℝ → ℝ :=
  Fin.append (Fin.append (fun _ _ => (1 : ℝ)) fun _ _ => (0 : ℝ)) fun _ _ => (-1 : ℝ)

/-- The angles and heights by slots. -/
theorem splitY_eq (θ : ℝ) :
    splitY 0 θ = 1 / 2 ∧ splitY 1 θ = -θ ∧ splitY 2 θ = -(1 / 2) ∧
      splitH 0 θ = 1 ∧ splitH 1 θ = 0 ∧ splitH 2 θ = -1 := by
  rw [show (0 : Fin (1 + 1 + 1)) = Fin.castAdd 1 (Fin.castAdd 1 0) from rfl,
    show (1 : Fin (1 + 1 + 1)) = Fin.castAdd 1 (Fin.natAdd 1 0) from rfl,
    show (2 : Fin (1 + 1 + 1)) = Fin.natAdd (1 + 1) 0 from rfl]
  simp only [splitY, splitH, Fin.append_left, Fin.append_right]
  simp [lineY]

variable {R : Type*} [CommRing R] {a z δ : R}

/-- Away from the crossing with the line the two positions of the crossing of the strands differ
only there. -/
theorem tripleH_pair_same {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi)) {k l : Fin (1 + 2)} (hne : k ≠ l)
    (he : Circle.exp (tripleY k θ) = Circle.exp (tripleY l θ))
    (hx : ¬(θ = Real.pi ∧ ((k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1))))
    (hlt : tripleH 0 (-2) k θ < tripleH 0 (-2) l θ) :
    tripleH 0 (-4) k θ < tripleH 0 (-4) l θ := by
  have hπ := Real.pi_gt_three
  obtain ⟨a0, a1, a2⟩ := tripleY_eq θ
  obtain ⟨b0, b1, b2⟩ := tripleH_eq 0 (-2) θ
  obtain ⟨c0, c1, c2⟩ := tripleH_eq 0 (-4) θ
  have key : Circle.exp (-θ) = Circle.exp (doubleY 0 θ) ∨
      Circle.exp (-θ) = Circle.exp (-doubleY 0 θ) →
      (0 < Real.sin ((θ - -2) / 2) ∧ 0 < Real.sin ((θ - -4) / 2)) ∨
        (Real.sin ((θ - -2) / 2) < 0 ∧ Real.sin ((θ - -4) / 2) < 0) := by
    intro hm
    rcases lt_or_ge θ (Real.pi + 1) with h | h
    · have hlt' : |θ| < 3 * Real.pi / 2 := by rw [abs_lt]; constructor <;> linarith [hθ.1]
      have : θ = -(1 / 2) ∨ θ = 1 / 2 := hm.imp (meet_line hlt').1 (meet_line hlt').2
      rcases this with f | f
      · linarith [hθ.1]
      · exact Or.inl ⟨sin_half_pos (by linarith) (by linarith),
          sin_half_pos (by linarith) (by linarith)⟩
    · have hlt' : |θ - 2 * Real.pi| < 3 * Real.pi / 2 := by
        rw [abs_lt]; constructor <;> linarith [hθ.2]
      have hd : doubleY 0 θ = -doubleY 0 (θ - 2 * Real.pi) := by
        have e := doubleY_add_two_pi 0 (θ - 2 * Real.pi)
        rw [sub_add_cancel, Equiv.swap_apply_left, doubleY_one] at e
        exact e
      have he' : ∀ x, Circle.exp (-θ) = Circle.exp x →
          Circle.exp (-(θ - 2 * Real.pi)) = Circle.exp x := fun x hx => by
        rw [neg_sub, sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul, hx]
      have : θ - 2 * Real.pi = -(1 / 2) := by
        rcases hm with f | f
        · have := (meet_line hlt').2 (by rw [he' _ f, hd])
          linarith [hθ.2]
        · exact (meet_line hlt').1 (by rw [he' _ f, hd, neg_neg])
      refine Or.inr ⟨?_, ?_⟩
      · rw [show (θ - -2) / 2 = (θ - 2 * Real.pi - -2) / 2 + Real.pi by ring, Real.sin_add_pi,
          neg_lt_zero]
        exact sin_half_pos (by linarith) (by linarith)
      · rw [show (θ - -4) / 2 = (θ - 2 * Real.pi - -4) / 2 + Real.pi by ring, Real.sin_add_pi,
          neg_lt_zero]
        exact sin_half_pos (by linarith) (by linarith)
  have hpair : Circle.exp (doubleY 0 θ) = Circle.exp (doubleY 1 θ) → θ = Real.pi :=
    eq_pi_of_doubleY hθ
  rw [doubleY_one] at hpair
  rcases three_cases k with rfl | rfl | rfl <;> rcases three_cases l with rfl | rfl | rfl <;>
    simp only [a0, a1, a2] at he <;> simp only [b0, b1, b2] at hlt <;> simp only [c0, c1, c2]
  · exact absurd rfl hne
  · rcases key (Or.inl he) with f | f <;> linarith [f.1, f.2]
  · rcases key (Or.inr he) with f | f <;> linarith [f.1, f.2]
  · rcases key (Or.inl he.symm) with f | f <;> linarith [f.1, f.2]
  · exact absurd rfl hne
  · exact absurd ⟨hpair he, Or.inl ⟨rfl, rfl⟩⟩ hx
  · rcases key (Or.inr he.symm) with f | f <;> linarith [f.1, f.2]
  · exact absurd ⟨hpair he.symm, Or.inr ⟨rfl, rfl⟩⟩ hx
  · exact absurd rfl hne

/-- **The switch of the crossing of the two strands with the line between them.** -/
theorem element_triple_sub_middle :
    element a z δ (isLoop_triple_pos (c := 0) (Or.inl rfl)) -
        element a z δ (isLoop_triple_neg (c := 0) (Or.inl rfl)) =
      z • (element a z δ (isLoop_line 1 0 0) * element a z δ (isLoop_line 1 (-1) 0) *
        element a z δ (isLoop_line 1 0 0) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  obtain ⟨hc2, hc4⟩ := cos_neg_one_pos
  have hat : ∀ τ : ℝ, Real.sin ((Real.pi - τ) / 2) = Real.cos (τ / 2) := fun τ => by
    rw [show (Real.pi - τ) / 2 = Real.pi / 2 - τ / 2 by ring, Real.sin_pi_div_two_sub]
  have hd0 : doubleY 0 Real.pi = 0 := by
    rw [(doubleY_zero (θ := Real.pi)).2.2.2 (by simp)]; simp
  obtain ⟨y₀, h₀, H₀, e, hlift, hleft, hright, hwin⟩ :=
    exists_switch (a' := a) (z := z) (δ := δ) (isLoop_triple_pos (c := 0) (Or.inl rfl))
      tripleY_add_two_pi (a := 1) (b := 2) (by decide) (θ₀ := Real.pi) (p := -(1 / 6))
      (q := 1 / 6) (w := 1 / 4) (by norm_num) (by norm_num)
      (fun θ hθ => by
        rw [(tripleY_eq θ).2.1, (tripleY_eq _).2.1]
        exact (doubleY_cross (hθ.trans (by norm_num))).1)
      (fun θ hθ => by
        rw [(tripleY_eq θ).2.2, (tripleY_eq _).2.1, ← doubleY_one]
        exact (doubleY_cross (hθ.trans (by norm_num))).2)
      (by rw [(tripleH_eq _ _ _).2.1, (tripleH_eq _ _ _).2.2, hat]; linarith)
      (fun k ha hb he => by
        obtain rfl : k = 0 := by
          rcases three_cases k with h | h | h
          exacts [h, absurd h ha, absurd h hb]
        rw [(tripleY_eq _).1, (tripleY_eq _).2.1, hd0] at he
        have := eq_of_exp_eq he (by rw [abs_lt]; constructor <;> linarith)
        linarith)
      (isLoop_triple_neg (c := 0) (Or.inl rfl))
      (by rw [(tripleH_eq _ _ _).2.1, (tripleH_eq _ _ _).2.2, hat]; linarith)
      (fun θ hθ k l hne he hx hlt => tripleH_pair_same
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hne he hx hlt)
  rw [e]
  congr 1
  have hid : ∀ k, (triplePerm * Equiv.swap (1 : Fin (1 + 2)) 2) k = k := fun k => by
    rw [triplePerm_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  set π₃ := stackPerm (stackPerm (linePerm 1 0) (linePerm 1 (-1))) (linePerm 1 0)
  have hid₃ : ∀ k, π₃ k = k := by decide
  set f : Fin (1 + 1 + 1) ≃ Fin (1 + 2) := Equiv.swap 0 1
  have hf : f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 2 := by decide
  obtain ⟨hf0, hf1, hf2⟩ := hf
  have H₁ : IsLoop π₃ (fun k θ => y₀ (f k) θ) (fun k θ => h₀ (f k) θ) :=
    { contDiff_y := fun k => H₀.contDiff_y _
      contDiff_h := fun k => H₀.contDiff_h _
      inj := fun θ i j he hz => f.injective (H₀.inj θ _ _ he hz)
      shift_y := fun k θ => by rw [H₀.shift_y, hid, hid₃]
      shift_h := fun k θ => by rw [H₀.shift_h, hid, hid₃] }
  have Hc : IsLoop π₃ splitY splitH :=
    isLoop_append (isLoop_append (isLoop_line_add 1 0 1 (1 / 2)) (isLoop_line_add 1 (-1) 0 0)
      fun _ _ _ _ => one_ne_zero) (isLoop_line_add 1 0 (-1) (-(1 / 2))) fun θ i j _ => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; norm_num
        | right i => rw [Fin.append_right]; norm_num
  have hmul : element a z δ (isLoop_line 1 0 0) * element a z δ (isLoop_line 1 (-1) 0) *
      element a z δ (isLoop_line 1 0 0) = (element a z δ Hc :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) := by
    have h12 := element_mul (a := a) (z := z) (δ := δ) (isLoop_line_add 1 0 1 (1 / 2))
      (isLoop_line_add 1 (-1) 0 0) fun _ _ _ => zero_lt_one
    have h123 := element_mul (a := a) (z := z) (δ := δ)
      (isLoop_append (isLoop_line_add 1 0 1 (1 / 2)) (isLoop_line_add 1 (-1) 0 0)
        fun _ _ _ _ => one_ne_zero) (isLoop_line_add 1 0 (-1) (-(1 / 2)))
      (fun θ i j => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; norm_num
        | right i => rw [Fin.append_right]; norm_num)
    rw [← h12] at h123
    simp only [element_line_add] at h123
    exact h123
  rw [hmul]
  refine element_congr ?_
  rw [← loopClass_relabel H₀ f H₁ (fun _ _ => rfl) fun _ _ => rfl]
  refine loopClass_eq_of_homotopic (Homotopic.of_pattern_Ico H₁ 0 Hc.contDiff_y Hc.contDiff_h
    (fun k θ => ?_) Hc.shift_h fun θ hθ p q hpq => ?_) _ _
  · rw [hlift, hid, hid₃]
    obtain ⟨s0, s1, s2, -⟩ := splitY_eq θ
    obtain ⟨t0, t1, t2, -⟩ := splitY_eq (θ + 2 * Real.pi)
    have hsw : Equiv.swap (1 : Fin (1 + 2)) 2 (f 0) ≠ 0 ∧ Equiv.swap (1 : Fin (1 + 2)) 2 (f 1) = 0 ∧
        Equiv.swap (1 : Fin (1 + 2)) 2 (f 2) ≠ 0 := by decide
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    rcases hk with rfl | rfl | rfl
    · rw [s0, t0, if_neg hsw.1]; push_cast; ring
    · rw [s1, t1, if_pos hsw.2.1]; push_cast; ring
    · rw [s2, t2, if_neg hsw.2.2]; push_cast; ring
  rw [zero_add] at hθ
  obtain ⟨s0, s1, s2, r0, r1, r2⟩ := splitY_eq θ
  obtain ⟨a0, a1, a2⟩ := tripleY_eq θ
  obtain ⟨b0, b1, b2⟩ := tripleH_eq 0 (-2) θ
  have hb := abs_le.1 (doubleY_zero (θ := θ)).2.1
  -- the line keeps its angle and height
  have hX : y₀ 0 θ = -θ ∧ h₀ 0 θ = 0 := by
    have hsw : Equiv.swap (1 : Fin (1 + 2)) 2 0 = 0 := by decide
    rcases le_or_gt θ (Real.pi - 1 / 4) with h | h
    · obtain ⟨p, q⟩ := hleft 0 θ (by linarith [hθ.1]) h
      exact ⟨p.trans a0, q.trans b0⟩
    rcases lt_or_ge θ (Real.pi + 1 / 4) with h' | h'
    · obtain ⟨f1, -⟩ := hwin θ (by rw [abs_lt]; constructor <;> linarith)
        ⟨by linarith, by linarith⟩
      obtain ⟨p, q⟩ := f1 0 (by decide) (by decide)
      exact ⟨p.trans a0, q.trans b0⟩
    · obtain ⟨p, q⟩ := hright 0 θ h' (by linarith [hθ.2])
      rw [hsw] at p q
      exact ⟨p.trans a0, q.trans b0⟩
  -- the two corners: their angles and, at the crossings with the line, their heights
  obtain ⟨hab, hA, hB, hAhi, hBlo, hAbd, hBbd⟩ :
      y₀ 1 θ - y₀ 2 θ ∈ Ioo 0 (2 * Real.pi) ∧
      (2 * Real.pi - 1 ≤ θ → y₀ 1 θ = 1 / 2 ∧ 0 < h₀ 1 θ) ∧
      (θ ≤ 1 → y₀ 2 θ = -(1 / 2) ∧ h₀ 2 θ < 0) ∧
      (θ < 2 * Real.pi - 1 → -θ - y₀ 1 θ ∈ Ioo (-(2 * Real.pi)) 0) ∧
      (1 < θ → -θ - y₀ 2 θ ∈ Ioo (-(2 * Real.pi)) 0) ∧
      |y₀ 1 θ| ≤ 1 / 2 ∧ |y₀ 2 θ| ≤ 1 / 2 := by
    rcases le_or_gt θ (Real.pi - 1 / 4) with h | h
    · obtain ⟨p1, q1⟩ := hleft 1 θ (by linarith [hθ.1]) h
      obtain ⟨p2, q2⟩ := hleft 2 θ (by linarith [hθ.1]) h
      rw [p1, p2, q2, a1, a2, b2]
      have hd := (doubleY_zero (θ := θ)).1 ⟨by linarith [hθ.1], by linarith⟩
      refine ⟨⟨by linarith, by linarith⟩, fun h' => absurd h' (by linarith),
        fun h' => ?_, fun _ => ⟨by linarith, by linarith [hθ.1]⟩,
        fun h' => ⟨by linarith, by linarith⟩, (doubleY_zero (θ := θ)).2.1,
        by rw [abs_neg]; exact (doubleY_zero (θ := θ)).2.1⟩
      have := (doubleY_zero (θ := θ)).2.2.1 (abs_le.2 ⟨by linarith [hθ.1], h'⟩)
      exact ⟨by rw [this], neg_lt_zero.2 (sin_half_pos (by linarith [hθ.1]) (by linarith))⟩
    rcases lt_or_ge θ (Real.pi + 1 / 4) with h' | h'
    · obtain ⟨-, f2, f3, f4, -⟩ := hwin θ (by rw [abs_lt]; constructor <;> linarith)
        ⟨by linarith, by linarith⟩
      rw [(tripleY_eq _).2.1, hd0, sub_zero] at f3 f4
      norm_num at f3 f4
      have := abs_le.1 f3
      have := abs_le.1 f4
      exact ⟨⟨by linarith, by linarith⟩, fun h => absurd h (by linarith),
        fun h => absurd h (by linarith), fun _ => ⟨by linarith, by linarith⟩,
        fun _ => ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨p1, q1⟩ := hright 1 θ h' (by linarith [hθ.2])
      obtain ⟨p2, q2⟩ := hright 2 θ h' (by linarith [hθ.2])
      rw [Equiv.swap_apply_left] at p1 q1
      rw [Equiv.swap_apply_right] at p2 q2
      rw [p1, p2, q1, a2, a1, b2]
      have hd : doubleY 0 θ < 0 := by
        rw [doubleY_eq hθ]
        linarith [(doubleFun_bounds θ).2.2 (show Real.pi < θ by linarith)]
      refine ⟨⟨by linarith, by linarith⟩, fun hhi => ?_, fun h => absurd h (by linarith),
        fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith [hθ.2], by linarith [hθ.2]⟩,
        by rw [abs_neg]; exact (doubleY_zero (θ := θ)).2.1, (doubleY_zero (θ := θ)).2.1⟩
      rw [doubleY_eq hθ, (doubleFun_eq θ).2.1 (by linarith)]
      refine ⟨by norm_num, ?_⟩
      rw [show (θ - -2) / 2 = (θ - 2 * Real.pi - -2) / 2 + Real.pi by ring, Real.sin_add_pi,
        neg_neg]
      exact sin_half_pos (by linarith) (by linarith [hθ.2])
  refine pattern_of_lt (u := fun k => y₀ (f k) θ) (g := fun k => h₀ (f k) θ)
    (u' := fun k => splitY k θ) (g' := fun k => splitH k θ) (fun i j hij => ?_) hpq
  obtain ⟨A1, A2⟩ := abs_le.1 hAbd
  obtain ⟨B1, B2⟩ := abs_le.1 hBbd
  rcases three_pairs i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [hf0, hf1, hf2, s0, s1, s2, r0, r1, r2]
  · rw [hX.1, hX.2]
    rcases lt_or_ge θ (2 * Real.pi - 1) with h | h
    · right
      have := (sameGap_of_neg (hAhi h) (x' := -θ - 1 / 2) ⟨by linarith, by linarith [hθ.1]⟩).neg
      rwa [neg_sub, neg_sub] at this
    · obtain ⟨e1, e2⟩ := hA h
      rw [e1]
      by_cases he : Circle.exp (1 / 2 - -θ) = 1
      · left; nlinarith
      · exact Or.inr (sameGap_self he)
  · exact Or.inr (sameGap_of_mem hab ⟨by linarith, by linarith⟩)
  · rw [hX.1, hX.2]
    rcases le_or_gt θ 1 with h | h
    · obtain ⟨e1, e2⟩ := hB h
      rw [e1]
      by_cases he : Circle.exp (-θ - -(1 / 2)) = 1
      · left; nlinarith
      · exact Or.inr (sameGap_self he)
    · exact Or.inr (sameGap_of_neg (hBlo h) ⟨by linarith [hθ.2], by linarith⟩)

end Homfly.TorusLoop
