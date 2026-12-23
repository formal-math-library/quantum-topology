/-
The hexagon of the associator and the half turn of configuration space integrals.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Cable
import Canon.Lemmas.Jacobi.Strands.Collision.Pentagon

/-!
# The hexagon

Three lines stand in the plane of the feet.  Two polygons lead from the position `1 (2 0)` on the
axis to the position `(0 1) 2`, the line `0` passing the others on one side.  Both have one
holonomy, as each of their edges spans a triangle without coincidences with the position where the
line `0` is opposite the pair `1, 2`.  As the pairs close in, their parts give the associator and
the half turn, cabled.

## Main results

* `Jacobi.Strands.hexagon_associatorSeries`
-/

open Set Filter Function Real Braid
open scoped Topology

noncomputable section

namespace Jacobi.Strands

/-- The half turn as two segments that end at rest with the second line on the right. -/
theorem halfTurn_two_eq_segments :
    halfTurn 2 ((0 : Fin 1), true) =
      segment ![0, ![-1, 0]] ![0, ![0, -1]] * segment ![0, ![0, -1]] ![0, ![1, 0]] := by
  rw [halfTurn, ← segment_rotate π (lineFeet 2), ← segment_rotate π (turnFeet 2 ((0 : Fin 1), true))]
  congr 1
  · refine (segment_congr_move one_pos 0 ![2⁻¹, -2⁻¹] ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [lineFeet, turnFeet, planeMap]
  · refine (segment_congr_move one_pos ![2⁻¹, -2⁻¹] ![1, 0] ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [lineFeet, turnFeet, planeMap, BraidGroup.adjSwap]

/-- Three lines are distinct on a triangle if for every pair one direction separates them at its
three corners. -/
theorem injective_triangle_three {P Q R : Feet 3} (w₁ w₂ w₃ : Fin 2 → ℝ)
    (h : ∀ X ∈ [P, Q, R], 0 < w₁ 0 * (X 1 0 - X 0 0) + w₁ 1 * (X 1 1 - X 0 1) ∧
      0 < w₂ 0 * (X 2 0 - X 0 0) + w₂ 1 * (X 2 1 - X 0 1) ∧
      0 < w₃ 0 * (X 2 0 - X 1 0) + w₃ 1 * (X 2 1 - X 1 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Injective (P + a • (Q - P) + b • (R - P)) := by
  obtain ⟨hP1, hP2, hP3⟩ := h P (by simp)
  obtain ⟨hQ1, hQ2, hQ3⟩ := h Q (by simp)
  obtain ⟨hR1, hR2, hR3⟩ := h R (by simp)
  set Y := P + a • (Q - P) + b • (R - P) with hY
  have hcomb : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 0 < (1 - a - b) * x + a * y + b * z := by
    intro x y z hx hy hz
    rcases hab.lt_or_eq with h | h
    · have := mul_pos (show 0 < 1 - a - b by linarith) hx
      nlinarith [mul_nonneg ha hy.le, mul_nonneg hb hz.le]
    · rw [show 1 - a - b = 0 by linarith, zero_mul, zero_add]
      rcases ha.lt_or_eq with h' | h'
      · nlinarith [mul_pos h' hy, mul_nonneg hb hz.le]
      · nlinarith [mul_pos (show 0 < b by linarith) hz]
  have key : ∀ (w : Fin 2 → ℝ) (i j : Fin 3),
      w 0 * (Y j 0 - Y i 0) + w 1 * (Y j 1 - Y i 1) =
        (1 - a - b) * (w 0 * (P j 0 - P i 0) + w 1 * (P j 1 - P i 1)) +
          a * (w 0 * (Q j 0 - Q i 0) + w 1 * (Q j 1 - Q i 1)) +
          b * (w 0 * (R j 0 - R i 0) + w 1 * (R j 1 - R i 1)) := fun w i j => by
    simp only [hY, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have e1 := hcomb _ _ _ hP1 hQ1 hR1
  have e2 := hcomb _ _ _ hP2 hQ2 hR2
  have e3 := hcomb _ _ _ hP3 hQ3 hR3
  rw [← key] at e1 e2 e3
  intro i j hij
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at h0 h1; simp [h0, h1] at e1 e2 e3)

/-- The two parameters of the middle line tend to the ends. -/
theorem termTendsto_hexagon_associator :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, (1 - e / 2) / (1 + e / 2), 1])
        (axisFeet ![0, e / (1 + e / 2), 1])) (𝓝[>] 0) associatorSeries := by
  refine termTendsto_associatorSeries ?_ ?_ ?_
  · have h : ContinuousAt (fun e : ℝ => (1 - e / 2) / (1 + e / 2)) 0 := by fun_prop (disch := simp)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · have h : ContinuousAt (fun e : ℝ => e / (1 + e / 2)) 0 := by fun_prop (disch := simp)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_small] with e ⟨he, he'⟩
    gcongr
    linarith

/-- The first associator. -/
theorem termTendsto_hexagon_first :
    TermTendsto (fun e : ℝ => segment ![![e / 2, 0], ![-1, 0], ![-(e / 2), 0]]
        ![![1, 0], ![-(e / 2), 0], ![e / 2, 0]]) (𝓝[>] 0)
      (cable ![some 2, some 0, some 1] associatorSeries) := by
  refine (termTendsto_hexagon_associator.cable ![some 2, some 0, some 1]).congr' ?_
  filter_upwards [eventually_small] with e ⟨he, he'⟩
  rw [show (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) =
    fun x => some ((![2, 0, 1] : Fin 3 → Fin 3) x) from funext fun x => by fin_cases x <;> rfl,
    cable_segment]
  refine (segment_congr_move (r := 1 + e / 2) (by linarith) ![-(1 + e / 2)⁻¹, 0]
    ![-(e / 2) / (1 + e / 2), 0] ?_ ?_).symm <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> field_simp <;> ring

/-- The last associator of the side with the doubled half turn. -/
theorem termTendsto_hexagon_last :
    TermTendsto (fun e : ℝ => segment ![![-1, 0], ![-(e / 2), 0], ![e / 2, 0]]
        ![![-(e / 2), 0], ![e / 2, 0], ![1, 0]]) (𝓝[>] 0) associatorSeries := by
  refine termTendsto_hexagon_associator.congr' ?_
  filter_upwards [eventually_small] with e ⟨he, he'⟩
  refine (segment_congr_move (r := 1 + e / 2) (by linarith) ![-(1 + e / 2)⁻¹, 0]
    ![-(e / 2) / (1 + e / 2), 0] ?_ ?_).symm <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> field_simp <;> ring

/-- The middle associator of the side with two half turns. -/
theorem termTendsto_hexagon_middle :
    TermTendsto (fun e : ℝ => segment ![![-(e / 2), 0], ![-1, 0], ![e / 2, 0]]
        ![![e / 2, 0], ![-(e / 2), 0], ![1, 0]]) (𝓝[>] 0)
      (cable ![some 1, some 0, some 2] associatorSeries) := by
  refine (termTendsto_hexagon_associator.cable ![some 1, some 0, some 2]).congr' ?_
  filter_upwards [eventually_small] with e ⟨he, he'⟩
  rw [show (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) =
    fun x => some ((![1, 0, 2] : Fin 3 → Fin 3) x) from funext fun x => by fin_cases x <;> rfl,
    cable_segment]
  refine (segment_congr_move (r := 1 + e / 2) (by linarith) ![-(1 + e / 2)⁻¹, 0]
    ![-(e / 2) / (1 + e / 2), 0] ?_ ?_).symm <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> field_simp <;> ring

/-- The doubled half turn. -/
theorem termTendsto_hexagon_double :
    TermTendsto (fun e : ℝ =>
        segment ![![1, 0], ![-(e / 2), 0], ![e / 2, 0]] ![![0, 1], ![-(e / 2), 0], ![e / 2, 0]] *
          segment ![![0, 1], ![-(e / 2), 0], ![e / 2, 0]]
            ![![-1, 0], ![-(e / 2), 0], ![e / 2, 0]]) (𝓝[>] 0)
      (cable ![some 0, some 1, some 1] (halfTurn 2 ((0 : Fin 1), true))) := by
  rw [show (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) =
    fun x => some ((![0, 1, 1] : Fin 3 → Fin 2) x) from funext fun x => by fin_cases x <;> rfl,
    halfTurn_two_eq_segments, map_mul, segment, segment, cable_holonomy, cable_holonomy]
  refine TermTendsto.mul ?_ ?_
  · have h := termTendsto_tight ((![0, ![-1, 0]] : Feet 2) ∘ (![0, 1, 1] : Fin 3 → Fin 2))
      (axisFeet ![0, -(1 / 2), 1 / 2])
      (((![0, ![0, -1]] : Feet 2) - ![0, ![-1, 0]]) ∘ (![0, 1, 1] : Fin 3 → Fin 2))
      (A := fun _ => 0) (B := fun _ => 1) zero_lt_one ?_ tendsto_const_nhds tendsto_const_nhds
      (Or.inl ?_) (Or.inl ?_)
    · refine h.congr' ?_
      filter_upwards [eventually_small] with e ⟨he, he'⟩
      rw [← segment_part _ _ zero_lt_one]
      refine (segment_congr_move one_pos ![1, 0] ![0, 1] ?_ ?_).symm <;>
        intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> ring
    all_goals
      first | intro c hc i k hik | intro i k hik
      have h0 := congrFun hik 0
      have h1 := congrFun hik 1
      fin_cases i <;> fin_cases k <;> simp at h0 h1 ⊢ <;> linarith
  · have h := termTendsto_tight ((![0, ![0, -1]] : Feet 2) ∘ (![0, 1, 1] : Fin 3 → Fin 2))
      (axisFeet ![0, -(1 / 2), 1 / 2])
      (((![0, ![1, 0]] : Feet 2) - ![0, ![0, -1]]) ∘ (![0, 1, 1] : Fin 3 → Fin 2))
      (A := fun _ => 0) (B := fun _ => 1) zero_lt_one ?_ tendsto_const_nhds tendsto_const_nhds
      (Or.inl ?_) (Or.inl ?_)
    · refine h.congr' ?_
      filter_upwards [eventually_small] with e ⟨he, he'⟩
      rw [← segment_part _ _ zero_lt_one]
      refine (segment_congr_move one_pos ![0, 1] ![-1, 0] ?_ ?_).symm <;>
        intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> ring
    all_goals
      first | intro c hc i k hik | intro i k hik
      have h0 := congrFun hik 0
      have h1 := congrFun hik 1
      fin_cases i <;> fin_cases k <;> simp at h0 h1 ⊢ <;> linarith

/-- The half turn of the lines `0` and `2`. -/
theorem termTendsto_hexagon_outer :
    TermTendsto (fun e : ℝ =>
        segment ![![e / 2, 0], ![-1, 0], ![-(e / 2), 0]] ![![0, e / 2], ![-1, 0], ![0, -(e / 2)]] *
          segment ![![0, e / 2], ![-1, 0], ![0, -(e / 2)]]
            ![![-(e / 2), 0], ![-1, 0], ![e / 2, 0]]) (𝓝[>] 0)
      (cable ![some 0, none, some 1] (halfTurn 2 ((0 : Fin 1), true))) := by
  rw [halfTurn_two_eq_segments, map_mul]
  refine TermTendsto.mul ?_ ?_
  · have h := termTendsto_far (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
      ![0, ![-1, 0]] ((![0, ![0, -1]] : Feet 2) - ![0, ![-1, 0]])
      ![0, ![-(1 / 2), 0], ![-1, 0]] ![0, ![1 / 2, -(1 / 2)], ![1, -1]] ![0, ![-1, 0], 0]
      ?_ ?_ ?_ ?_ (A := fun _ => 0) (B := fun _ => 1) (a := 0) (b := 1) tendsto_const_nhds
      tendsto_const_nhds
    · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [eventually_small] with e ⟨he, he'⟩
      simp only [Function.comp_apply]
      rw [← segment_part _ _ zero_lt_one]
      refine (segment_congr_move (r := e) he ![1 / 2, 0] ![0, 1 / 2] ?_ ?_).symm <;>
        intro i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> rfl
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp
    · intro x hx
      fin_cases x <;> simp at hx <;> rfl
    · intro x y hx hq
      have := congrFun hq 0
      fin_cases x <;> fin_cases y <;> simp at hx this ⊢
  · have h := termTendsto_far (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
      ![0, ![0, -1]] ((![0, ![1, 0]] : Feet 2) - ![0, ![0, -1]])
      ![0, ![0, -(1 / 2)], ![0, -1]] ![0, ![1 / 2, 1 / 2], ![1, 1]] ![0, ![-1, 0], 0]
      ?_ ?_ ?_ ?_ (A := fun _ => 0) (B := fun _ => 1) (a := 0) (b := 1) tendsto_const_nhds
      tendsto_const_nhds
    · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [eventually_small] with e ⟨he, he'⟩
      simp only [Function.comp_apply]
      rw [← segment_part _ _ zero_lt_one]
      refine (segment_congr_move (r := e) he ![0, 1 / 2] ![-(1 / 2), 0] ?_ ?_).symm <;>
        intro i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> rfl
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp
    · intro x hx
      fin_cases x <;> simp at hx <;> rfl
    · intro x y hx hq
      have := congrFun hq 0
      fin_cases x <;> fin_cases y <;> simp at hx this ⊢

/-- The half turn of the lines `0` and `1`. -/
theorem termTendsto_hexagon_inner :
    TermTendsto (fun e : ℝ =>
        segment ![![e / 2, 0], ![-(e / 2), 0], ![1, 0]] ![![0, e / 2], ![0, -(e / 2)], ![1, 0]] *
          segment ![![0, e / 2], ![0, -(e / 2)], ![1, 0]]
            ![![-(e / 2), 0], ![e / 2, 0], ![1, 0]]) (𝓝[>] 0)
      (cable ![some 0, some 1, none] (halfTurn 2 ((0 : Fin 1), true))) := by
  rw [halfTurn_two_eq_segments, map_mul]
  refine TermTendsto.mul ?_ ?_
  · have h := termTendsto_far (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
      ![0, ![-1, 0]] ((![0, ![0, -1]] : Feet 2) - ![0, ![-1, 0]])
      ![0, ![-1, 0], ![-(1 / 2), 0]] ![0, ![1, -1], ![1 / 2, -(1 / 2)]] ![0, 0, ![1, 0]]
      ?_ ?_ ?_ ?_ (A := fun _ => 0) (B := fun _ => 1) (a := 0) (b := 1) tendsto_const_nhds
      tendsto_const_nhds
    · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [eventually_small] with e ⟨he, he'⟩
      simp only [Function.comp_apply]
      rw [← segment_part _ _ zero_lt_one]
      refine (segment_congr_move (r := e) he ![1 / 2, 0] ![0, 1 / 2] ?_ ?_).symm <;>
        intro i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> rfl
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp
    · intro x hx
      fin_cases x <;> simp at hx <;> rfl
    · intro x y hx hq
      have := congrFun hq 0
      fin_cases x <;> fin_cases y <;> simp at hx this ⊢
  · have h := termTendsto_far (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
      ![0, ![0, -1]] ((![0, ![1, 0]] : Feet 2) - ![0, ![0, -1]])
      ![0, ![0, -1], ![0, -(1 / 2)]] ![0, ![1, 1], ![1 / 2, 1 / 2]] ![0, 0, ![1, 0]]
      ?_ ?_ ?_ ?_ (A := fun _ => 0) (B := fun _ => 1) (a := 0) (b := 1) tendsto_const_nhds
      tendsto_const_nhds
    · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [eventually_small] with e ⟨he, he'⟩
      simp only [Function.comp_apply]
      rw [← segment_part _ _ zero_lt_one]
      refine (segment_congr_move (r := e) he ![0, 1 / 2] ![-(1 / 2), 0] ?_ ?_).symm <;>
        intro i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> rfl
    · intro x i hx
      fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp
    · intro x hx
      fin_cases x <;> simp at hx <;> rfl
    · intro x y hx hq
      have := congrFun hq 0
      fin_cases x <;> fin_cases y <;> simp at hx this ⊢

/-- **The hexagon** of the associator series. -/
theorem hexagon_associatorSeries :
    cable ![some 2, some 0, some 1] associatorSeries *
          cable ![some 0, some 1, some 1] (halfTurn 2 ((0 : Fin 1), true)) * associatorSeries =
      cable ![some 0, none, some 1] (halfTurn 2 ((0 : Fin 1), true)) *
          cable ![some 1, some 0, some 2] associatorSeries *
        cable ![some 0, some 1, none] (halfTurn 2 ((0 : Fin 1), true)) := by
  refine ((termTendsto_hexagon_first.mul termTendsto_hexagon_double).mul
    termTendsto_hexagon_last).congr' ?_ |>.unique ((termTendsto_hexagon_outer.mul
      termTendsto_hexagon_middle).mul termTendsto_hexagon_inner)
  filter_upwards [eventually_small] with e ⟨he, he'⟩
  set S : Feet 3 := ![![e / 2, 0], ![-1, 0], ![-(e / 2), 0]] with hS
  set B : Feet 3 := ![![1, 0], ![-(e / 2), 0], ![e / 2, 0]] with hB
  set M : Feet 3 := ![![0, 1], ![-(e / 2), 0], ![e / 2, 0]] with hM
  set C : Feet 3 := ![![-1, 0], ![-(e / 2), 0], ![e / 2, 0]] with hC
  set E : Feet 3 := ![![-(e / 2), 0], ![e / 2, 0], ![1, 0]] with hE
  set S' : Feet 3 := ![![0, e / 2], ![-1, 0], ![0, -(e / 2)]] with hS'
  set T : Feet 3 := ![![-(e / 2), 0], ![-1, 0], ![e / 2, 0]] with hT'
  set U : Feet 3 := ![![e / 2, 0], ![-(e / 2), 0], ![1, 0]] with hU
  set U' : Feet 3 := ![![0, e / 2], ![0, -(e / 2)], ![1, 0]] with hU'
  have via : ∀ (P Q : Feet 3) (w₁ w₂ : Fin 2 → ℝ),
      (∀ X ∈ [P, M, Q], 0 < w₁ 0 * (X 1 0 - X 0 0) + w₁ 1 * (X 1 1 - X 0 1) ∧
        0 < w₂ 0 * (X 2 0 - X 0 0) + w₂ 1 * (X 2 1 - X 0 1) ∧
        0 < (![1, 0] : Fin 2 → ℝ) 0 * (X 2 0 - X 1 0) +
          (![1, 0] : Fin 2 → ℝ) 1 * (X 2 1 - X 1 1)) →
      segment P Q = segment P M * segment M Q := fun P Q w₁ w₂ h =>
    (segment_mul_segment_of_triangle fun a b ha hb hab => injective_triangle_three w₁ w₂ _ h ha hb hab).symm
  have eSB := via S B ![-1, -1] ![-1, -1]
    (by simp [hS, hB, hM]; and_intros <;> linarith)
  have eCE := via C E ![1, -1] ![1, -1]
    (by simp [hC, hE, hM]; and_intros <;> linarith)
  have eSS := via S S' ![-1, -1] ![-1, -1]
    (by simp [hS, hS', hM]; and_intros <;> linarith)
  have eST := via S' T ![-1, -1] ![1, -1]
    (by simp [hS', hT', hM]; and_intros <;> linarith)
  have eTU := via T U ![-1, -1] ![1, -1]
    (by simp [hT', hU, hM]; and_intros <;> linarith)
  have eUU := via U U' ![-1, -1] ![1, -1]
    (by simp [hU, hU', hM]; and_intros <;> linarith)
  have eUE := via U' E ![1, -1] ![1, -1]
    (by simp [hU', hE, hM]; and_intros <;> linarith)
  have cancel : ∀ X Y Z : Feet 3,
      segment X M * segment M Y * (segment Y M * segment M Z) = segment X M * segment M Z :=
    fun X Y Z => by
      rw [mul_assoc, ← mul_assoc (segment M Y), segment_mul_symm, one_mul]
  calc segment S B * (segment B M * segment M C) * segment C E
      = segment S M * segment M B * (segment B M * segment M C) *
          (segment C M * segment M E) := by rw [eSB, eCE]
    _ = segment S M * segment M E := by rw [cancel, cancel]
    _ = segment S S' * segment S' T * segment T U * (segment U U' * segment U' E) := by
      rw [eSS, eST, cancel, eTU, cancel, eUU, eUE, cancel, cancel]

end Jacobi.Strands

end
