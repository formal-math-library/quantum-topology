/-
Switching the crossings of a line with the curve winding twice.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.DoubleLine

/-!
# The switches at the crossings of a line with the curve winding twice

With `τ = -4` the first of the two strands is the higher one at both crossings with the line and
the lower one at their own crossing; with `τ = -2` it is the higher one at all three.  Switching
one crossing with the line leaves the line of slope `(3, -1)`.

## Main results

* `Homfly.TorusLoop.element_triple_sub_first`, `Homfly.TorusLoop.element_triple_sub_second`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set TorusAlgebra
open scoped Manifold ContDiff

/-- The two signs of the cosine. -/
theorem cos_neg_one_pos : 0 < Real.cos (-2 / 2) ∧ Real.cos (-4 / 2) < 0 := by
  constructor
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  · rw [show (-4 : ℝ) / 2 = -2 by norm_num, Real.cos_neg]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])

/-- The first height is positive over the turn after `τ`. -/
theorem sin_half_pos {τ θ : ℝ} (h₁ : τ < θ) (h₂ : θ < τ + 2 * Real.pi) :
    0 < Real.sin ((θ - τ) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The line at the height `c` and the strands with `τ = -4`. -/
theorem isLoop_triple_neg {c : ℝ} (hc : c = 0 ∨ 1 < |c|) :
    IsLoop triplePerm tripleY (tripleH c (-4)) := by
  have hπ := Real.pi_gt_three
  refine isLoop_triple cos_neg_one_pos.2.ne (fun e => ?_) (fun e => ?_) <;>
    rcases hc with rfl | hc
  · exact (sin_half_pos (τ := -4) (θ := -(1 / 2)) (by norm_num) (by linarith)).ne e
  · rw [e] at hc; linarith [Real.abs_sin_le_one ((-(1 / 2) - -4) / 2)]
  · exact (sin_half_pos (τ := -4) (θ := 1 / 2) (by norm_num) (by linarith)).ne (by linarith)
  · rw [e, abs_neg] at hc; linarith [Real.abs_sin_le_one ((1 / 2 - -4) / 2)]

/-- The line at the height `c` and the strands with `τ = -2`. -/
theorem isLoop_triple_pos {c : ℝ} (hc : c = 0 ∨ 1 < |c|) :
    IsLoop triplePerm tripleY (tripleH c (-2)) := by
  have hπ := Real.pi_gt_three
  refine isLoop_triple cos_neg_one_pos.1.ne' (fun e => ?_) (fun e => ?_) <;>
    rcases hc with rfl | hc
  · exact (sin_half_pos (τ := -2) (θ := -(1 / 2)) (by norm_num) (by linarith)).ne e
  · rw [e] at hc; linarith [Real.abs_sin_le_one ((-(1 / 2) - -2) / 2)]
  · exact (sin_half_pos (τ := -2) (θ := 1 / 2) (by norm_num) (by linarith)).ne (by linarith)
  · rw [e, abs_neg] at hc; linarith [Real.abs_sin_le_one ((1 / 2 - -2) / 2)]

/-- The straight strands near `-1/2` and `1/2`. -/
theorem tripleY_window {θ : ℝ} (hθ : |θ| ≤ 1) :
    tripleY 0 θ = -θ ∧ tripleY 1 θ = 1 / 2 ∧ tripleY 2 θ = -(1 / 2) := by
  obtain ⟨a0, a1, a2⟩ := tripleY_eq θ
  have h := (doubleY_zero (θ := θ)).2.2.1 hθ
  exact ⟨a0, a1.trans h, a2.trans (by rw [h])⟩

/-- The three slots. -/
theorem three_cases (k : Fin (1 + 2)) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

/-- The three increasing pairs of slots. -/
theorem three_pairs : ∀ i j : Fin 3, i < j →
    i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by decide

/-- Changing only the height of the line keeps the order of two strands at a meeting point, unless
it is one of the two crossings with the line. -/
theorem tripleH_same {c c' τ θ : ℝ} (hθ : |θ| < 3 * Real.pi / 2) {k l : Fin (1 + 2)} (hne : k ≠ l)
    (he : Circle.exp (tripleY k θ) = Circle.exp (tripleY l θ))
    (h₁ : θ = -(1 / 2) → (k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0) →
      (c < Real.sin ((θ - τ) / 2) ↔ c' < Real.sin ((θ - τ) / 2)) ∧
        (Real.sin ((θ - τ) / 2) < c ↔ Real.sin ((θ - τ) / 2) < c'))
    (h₂ : θ = 1 / 2 → (k = 0 ∧ l = 2 ∨ k = 2 ∧ l = 0) →
      (c < -Real.sin ((θ - τ) / 2) ↔ c' < -Real.sin ((θ - τ) / 2)) ∧
        (-Real.sin ((θ - τ) / 2) < c ↔ -Real.sin ((θ - τ) / 2) < c'))
    (hlt : tripleH c τ k θ < tripleH c τ l θ) : tripleH c' τ k θ < tripleH c' τ l θ := by
  obtain ⟨a0, a1, a2⟩ := tripleY_eq θ
  obtain ⟨b0, b1, b2⟩ := tripleH_eq c τ θ
  obtain ⟨c0, c1, c2⟩ := tripleH_eq c' τ θ
  have hm := meet_line hθ
  have hk := And.intro (three_cases k) (three_cases l)
  rcases hk with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
  · exact absurd rfl hne
  · rw [b0, b1] at hlt; rw [c0, c1]
    rw [a0, a1] at he
    exact (h₁ (hm.1 he) (Or.inl ⟨rfl, rfl⟩)).1.1 hlt
  · rw [b0, b2] at hlt; rw [c0, c2]
    rw [a0, a2] at he
    exact (h₂ (hm.2 he) (Or.inl ⟨rfl, rfl⟩)).1.1 hlt
  · rw [b0, b1] at hlt; rw [c0, c1]
    rw [a0, a1] at he
    exact (h₁ (hm.1 he.symm) (Or.inr ⟨rfl, rfl⟩)).2.1 hlt
  · exact absurd rfl hne
  · rw [c1, c2]; rw [b1, b2] at hlt; exact hlt
  · rw [b0, b2] at hlt; rw [c0, c2]
    rw [a0, a2] at he
    exact (h₂ (hm.2 he.symm) (Or.inr ⟨rfl, rfl⟩)).2.1 hlt
  · rw [c1, c2]; rw [b1, b2] at hlt; exact hlt
  · exact absurd rfl hne

/-- The monodromies and windings of the smoothings at the crossings with the line. -/
theorem triple_swap : ∀ j : Fin 3,
    ((triplePerm * Equiv.swap (0 : Fin (1 + 2)) 1 : Equiv.Perm (Fin (1 + 2))) (finRotate 3 j) =
        finRotate 3 (linePerm 3 (-1) j) ∧
      ((if Equiv.swap (0 : Fin (1 + 2)) 1 (finRotate 3 j) = 0 then -1 else 0 : ℤ) =
        if j = 0 then -1 else 0)) ∧
    ((triplePerm * Equiv.swap (0 : Fin (1 + 2)) 2 : Equiv.Perm (Fin (1 + 2))) (Equiv.swap 0 2 j) =
        Equiv.swap 0 2 (linePerm 3 (-1) j) ∧
      ((if Equiv.swap (0 : Fin (1 + 2)) 2 (Equiv.swap 0 2 j) = 0 then -1 else 0 : ℤ) =
        if j = 0 then -1 else 0)) := by
  rw [triplePerm_eq]
  decide

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **The switch at the angle `-1/2`**, with the strands of `τ = -4`. -/
theorem element_triple_sub_first :
    element a z δ (isLoop_triple_neg (c := 2) (Or.inr (by norm_num))) -
        element a z δ (isLoop_triple_neg (c := 0) (Or.inl rfl)) =
      z • element a z δ (isLoop_line 3 (-1) 0) := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hs : ∀ x, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  obtain ⟨y₀, h₀, H₀, e, hlift, hleft, hright, hwin⟩ :=
    exists_switch (a' := a) (z := z) (δ := δ) (isLoop_triple_neg (c := 2) (Or.inr (by norm_num)))
      tripleY_add_two_pi (a := 0) (b := 1) (by decide) (θ₀ := -(1 / 2)) (p := -1) (q := 0)
      (w := 1 / 8) (by norm_num) (by norm_num)
      (fun θ _ => by rw [(tripleY_eq θ).1, (tripleY_eq _).1]; ring)
      (fun θ hθ => by
        have := abs_le.1 hθ
        rw [(tripleY_window (θ := θ) (abs_le.2 ⟨by linarith, by linarith⟩)).2.1, (tripleY_eq _).1]
        ring)
      (by
        rw [(tripleH_eq _ _ _).1, (tripleH_eq _ _ _).2.1]
        linarith [Real.sin_le_one ((-(1 / 2) - -4) / 2)])
      (fun k ha hb he => by
        obtain rfl : k = 2 := ((three_cases k).resolve_left ha).resolve_left hb
        rw [(tripleY_window (by norm_num)).2.2, (tripleY_eq _).1, neg_neg] at he
        have := eq_of_exp_eq he (by rw [abs_lt]; constructor <;> linarith)
        norm_num at this)
      (isLoop_triple_neg (c := 0) (Or.inl rfl))
      (by
        rw [(tripleH_eq _ _ _).1, (tripleH_eq _ _ _).2.1]
        exact sin_half_pos (by norm_num) (by linarith))
      (fun θ hθ k l hne he hx hlt => tripleH_same
        (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hne he
        (fun h hkl => absurd ⟨h, hkl⟩ hx)
        (fun h _ => by
          have hp := sin_half_pos (τ := -4) (θ := θ) (by linarith) (by linarith)
          have h1 := Real.sin_le_one ((θ - -4) / 2)
          exact ⟨iff_of_false (by linarith) (by linarith),
            iff_of_true (by linarith) (by linarith)⟩) hlt)
  rw [e]
  congr 1
  have he := fun j => (triple_swap j).1
  refine element_eq_line_three H₀ (finRotate 3) (fun j => (he j).1)
    (fun j θ => by rw [hlift, (he j).1, (he j).2]) (-Real.pi) fun θ hθ i j hij => ?_
  obtain ⟨a0, a1, a2⟩ := tripleY_eq θ
  obtain ⟨b0, b1, b2⟩ := tripleH_eq 2 (-4) θ
  have hb := abs_le.1 (doubleY_zero (θ := θ)).2.1
  have hθπ : θ < Real.pi := by linarith [hθ.2]
  have hd0 : 0 ≤ doubleY 0 θ := by
    rcases doubleY_pos (θ := θ) ⟨hθ.1, hθπ⟩ with f | f
    exacts [f.2.ge, f.le]
  have hhalf := (doubleY_zero (θ := θ)).2.2.1
  have hsin : θ < 2 → 0 < Real.sin ((θ - -4) / 2) := fun h =>
    sin_half_pos (by linarith [hθ.1]) (by linarith)
  have hsw : ∀ k : Fin (1 + 2), k = 2 → Equiv.swap (0 : Fin (1 + 2)) 1 k = k := by decide
  have hij' := three_pairs i j hij
  rw [show (finRotate 3 : Fin 3 → Fin 3) = fun x => x + 1 from funext fun x => finRotate_apply x]
  rcases le_or_gt θ (-(1 / 2) - 1 / 8) with h1 | h1
  · obtain ⟨p0, q0⟩ := hleft 0 θ (by linarith [hθ.1]) h1
    obtain ⟨p1, q1⟩ := hleft 1 θ (by linarith [hθ.1]) h1
    obtain ⟨p2, q2⟩ := hleft 2 θ (by linarith [hθ.1]) h1
    have hs' := hsin (by linarith)
    have hX : doubleY 0 θ < -θ := by
      rcases le_or_gt θ (-1) with h | h
      · linarith
      · rw [hhalf (abs_le.2 ⟨h.le, by linarith⟩)]; linarith
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      show h₀ 1 θ ≠ h₀ 2 θ
      rw [q1, q2, b1, b2]; linarith
    · left
      show y₀ 0 θ - y₀ 1 θ ∈ _
      rw [p0, p1, a0, a1]; constructor <;> linarith [hθ.1]
    · left
      show y₀ 0 θ - y₀ 2 θ ∈ _
      rw [p0, p2, a0, a2]; constructor <;> linarith [hθ.1]
  rcases lt_or_ge θ (-(1 / 2) + 1 / 8) with h2 | h2
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hwin θ (by rw [abs_lt]; constructor <;> linarith)
      ⟨by linarith, by linarith⟩
    obtain ⟨p2, q2⟩ := f1 2 (by decide) (by decide)
    rw [(tripleY_eq _).1] at f3 f4
    norm_num at f3 f4
    have := abs_le.1 f3
    have := abs_le.1 f4
    have hs' := hsin (by linarith)
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      show h₀ 1 θ ≠ h₀ 2 θ
      have hS := (f5 (Ioi 0) (convex_Ioi 0) fun x hx => by
        have := abs_le.1 hx
        rw [(tripleH_eq _ _ _).1, (tripleH_eq _ _ _).2.1]
        exact ⟨show (0 : ℝ) < 2 by norm_num, sin_half_pos (by linarith) (by linarith)⟩).2
      rw [q2, b2]
      have : (0 : ℝ) < h₀ 1 θ := hS
      linarith
    · left
      show y₀ 0 θ - y₀ 1 θ ∈ _
      constructor <;> linarith
    · left
      show y₀ 0 θ - y₀ 2 θ ∈ _
      rw [p2, a2, hhalf (abs_le.2 ⟨by linarith, by linarith⟩)]
      constructor <;> linarith
  · obtain ⟨p0, q0⟩ := hright 0 θ h2 (by linarith)
    obtain ⟨p1, q1⟩ := hright 1 θ h2 (by linarith)
    obtain ⟨p2, q2⟩ := hright 2 θ h2 (by linarith)
    rw [Equiv.swap_apply_left] at p0 q0
    rw [Equiv.swap_apply_right] at p1 q1
    rw [hsw 2 rfl] at p2 q2
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      show h₀ 1 θ ≠ h₀ 2 θ
      rw [q1, q2, b0, b2]
      linarith [(abs_le.1 (hs ((θ - -4) / 2))).1]
    · left
      show y₀ 0 θ - y₀ 1 θ ∈ _
      rw [p0, p1, a1, a0]
      have hX : 0 < doubleY 0 θ + θ := by
        rcases le_or_gt θ 0 with h | h
        · rw [hhalf (abs_le.2 ⟨by linarith, by linarith⟩)]; linarith
        · linarith
      constructor <;> linarith
    · left
      show y₀ 0 θ - y₀ 2 θ ∈ _
      rw [p0, p2, a1, a2]
      have hX : 0 < doubleY 0 θ :=
        (doubleY_zero (θ := θ)).1 ⟨by linarith, hθπ⟩
      constructor <;> linarith

/-- **The switch at the angle `1/2`**, with the strands of `τ = -2`. -/
theorem element_triple_sub_second :
    element a z δ (isLoop_triple_pos (c := 0) (Or.inl rfl)) -
        element a z δ (isLoop_triple_pos (c := -2) (Or.inr (by norm_num))) =
      z • element a z δ (isLoop_line 3 (-1) 0) := by
  have hπ := Real.pi_gt_three
  obtain ⟨y₀, h₀, H₀, e, hlift, hleft, hright, hwin⟩ :=
    exists_switch (a' := a) (z := z) (δ := δ) (isLoop_triple_pos (c := 0) (Or.inl rfl))
      tripleY_add_two_pi (a := 0) (b := 2) (by decide) (θ₀ := 1 / 2) (p := -1) (q := 0)
      (w := 1 / 8) (by norm_num) (by norm_num)
      (fun θ _ => by rw [(tripleY_eq θ).1, (tripleY_eq _).1]; ring)
      (fun θ hθ => by
        have := abs_le.1 hθ
        rw [(tripleY_window (θ := θ) (abs_le.2 ⟨by linarith, by linarith⟩)).2.2, (tripleY_eq _).1]
        ring)
      (by
        rw [(tripleH_eq _ _ _).1, (tripleH_eq _ _ _).2.2]
        linarith [sin_half_pos (τ := -2) (θ := 1 / 2) (by norm_num) (by linarith)])
      (fun k ha hb he => by
        obtain rfl : k = 1 := ((three_cases k).resolve_left ha).resolve_right hb
        rw [(tripleY_window (by norm_num)).2.1, (tripleY_eq _).1] at he
        have := eq_of_exp_eq he (by rw [abs_lt]; constructor <;> linarith)
        norm_num at this)
      (isLoop_triple_pos (c := -2) (Or.inr (by norm_num)))
      (by
        rw [(tripleH_eq _ _ _).1, (tripleH_eq _ _ _).2.2]
        linarith [Real.sin_le_one ((1 / 2 - -2) / 2)])
      (fun θ hθ k l hne he hx hlt => tripleH_same
        (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hne he
        (fun h _ => by
          have hp := sin_half_pos (τ := -2) (θ := θ) (by linarith) (by linarith)
          exact ⟨iff_of_true hp (by linarith), iff_of_false (by linarith) (by linarith)⟩)
        (fun h hkl => absurd ⟨h, hkl⟩ hx) hlt)
  rw [e]
  congr 1
  have he := fun j => (triple_swap j).2
  refine element_eq_line_three H₀ (Equiv.swap 0 2) (fun j => (he j).1)
    (fun j θ => by rw [hlift, (he j).1, (he j).2]) (-Real.pi) fun θ hθ i j hij => ?_
  obtain ⟨a0, a1, a2⟩ := tripleY_eq θ
  obtain ⟨b0, b1, b2⟩ := tripleH_eq 0 (-2) θ
  have hb := abs_le.1 (doubleY_zero (θ := θ)).2.1
  have hθπ : θ < Real.pi := by linarith [hθ.2]
  have hhalf := (doubleY_zero (θ := θ)).2.2.1
  have hd := doubleY_pos (θ := θ) ⟨hθ.1, hθπ⟩
  have hd0 : 0 ≤ doubleY 0 θ := by rcases hd with f | f; exacts [f.2.ge, f.le]
  have hsin : -2 < θ → 0 < Real.sin ((θ - -2) / 2) := fun h =>
    sin_half_pos h (by linarith)
  have hsw : ∀ k : Fin (1 + 2), k = 1 → Equiv.swap (0 : Fin (1 + 2)) 2 k = k := by decide
  have hij' := three_pairs i j hij
  rcases le_or_gt θ (1 / 2 - 1 / 8) with h1 | h1
  · obtain ⟨p0, q0⟩ := hleft 0 θ (by linarith [hθ.1]) h1
    obtain ⟨p1, q1⟩ := hleft 1 θ (by linarith [hθ.1]) h1
    obtain ⟨p2, q2⟩ := hleft 2 θ (by linarith [hθ.1]) h1
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hd with ⟨f, -⟩ | f
      · right
        show h₀ 2 θ ≠ h₀ 1 θ
        rw [q1, q2, b1, b2]
        have hne := sin_half_pi_sub (τ := -2) cos_neg_one_pos.1.ne' (-1)
        intro hc
        refine hne ?_
        rw [show Real.pi + ((-1 : ℤ) : ℝ) * (2 * Real.pi) = θ by rw [f]; push_cast; ring]
        linarith
      · left
        show y₀ 1 θ - y₀ 2 θ ∈ _
        rw [p1, p2, a1, a2]; constructor <;> linarith
    · left
      show y₀ 0 θ - y₀ 2 θ ∈ _
      rw [p0, p2, a0, a2]
      rcases le_or_gt θ (-1) with h | h
      · constructor <;> linarith [hθ.1]
      · rw [hhalf (abs_le.2 ⟨h.le, by linarith⟩)]
        constructor <;> linarith
    · rcases le_or_gt θ (-1) with h | h
      · left
        show y₀ 0 θ - y₀ 1 θ ∈ _
        rw [p0, p1, a0, a1]; constructor <;> linarith [hθ.1]
      · right
        show h₀ 1 θ ≠ h₀ 0 θ
        rw [q0, q1, b0, b1]
        exact (hsin (by linarith)).ne'
  rcases lt_or_ge θ (1 / 2 + 1 / 8) with h2 | h2
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hwin θ (by rw [abs_lt]; constructor <;> linarith)
      ⟨by linarith, by linarith⟩
    obtain ⟨p1, q1⟩ := f1 1 (by decide) (by decide)
    rw [(tripleY_eq _).1] at f3 f4
    norm_num at f3 f4
    have := abs_le.1 f3
    have := abs_le.1 f4
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      show y₀ 1 θ - y₀ 2 θ ∈ _
      rw [p1, a1, hhalf (abs_le.2 ⟨by linarith, by linarith⟩)]
      constructor <;> linarith
    · left
      show y₀ 0 θ - y₀ 2 θ ∈ _
      constructor <;> linarith
    · right
      show h₀ 1 θ ≠ h₀ 0 θ
      have hs' := hsin (by linarith)
      have hS := (f5 (Iio (Real.sin ((θ - -2) / 2))) (convex_Iio _) fun x hx => by
        have := abs_le.1 hx
        rw [(tripleH_eq _ _ _).1, (tripleH_eq _ _ _).2.2]
        refine ⟨hs', show -Real.sin ((x - -2) / 2) < Real.sin ((θ - -2) / 2) from ?_⟩
        linarith [sin_half_pos (τ := -2) (θ := x) (by linarith) (by linarith)]).1
      rw [q1, b1]
      exact (show h₀ 0 θ < Real.sin ((θ - -2) / 2) from hS).ne'
  · obtain ⟨p0, q0⟩ := hright 0 θ h2 (by linarith)
    obtain ⟨p1, q1⟩ := hright 1 θ h2 (by linarith)
    obtain ⟨p2, q2⟩ := hright 2 θ h2 (by linarith)
    rw [Equiv.swap_apply_left] at p0 q0
    rw [Equiv.swap_apply_right] at p2 q2
    rw [hsw 1 rfl] at p1 q1
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      show y₀ 1 θ - y₀ 2 θ ∈ _
      rw [p1, p2, a1, a0]; constructor <;> linarith
    · left
      show y₀ 0 θ - y₀ 2 θ ∈ _
      rw [p0, p2, a2, a0]; constructor <;> linarith
    · right
      show h₀ 1 θ ≠ h₀ 0 θ
      rw [q0, q1, b1, b2]
      linarith [hsin (by linarith)]

end Homfly.TorusLoop
