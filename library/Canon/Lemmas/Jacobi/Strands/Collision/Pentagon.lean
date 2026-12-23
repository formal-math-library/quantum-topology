/-
The pentagon of the associator of configuration space integrals.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Corners
import Canon.Lemmas.Jacobi.Strands.Sweep.Triangle

/-!
# The pentagon

Four lines stand on the first axis, the outer ones at `0` and `1`.  Near five corners of the
triangle of the inner two lie six feet.  Both polygons between them have one holonomy, and as they
close in on the corners each segment gives the associator cabled or one.

## Main results

* `Jacobi.Strands.pentagon_associatorSeries`
-/

open Set Filter Function
open scoped Topology

noncomputable section

namespace Jacobi.Strands

/-- The square of a small positive number is small and positive. -/
theorem tendsto_sq_nhdsGT_zero : Tendsto (fun e : ℝ => e ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (continuous_pow 2) 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun e he => pow_pos (mem_Ioi.1 he) 2⟩

/-- Small positive numbers. -/
theorem eventually_small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1 / 4 :=
  eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))

/-- The root of a small number over the number is large. -/
theorem tendsto_sqrt_div_self : Tendsto (fun c : ℝ => Real.sqrt c / c) (𝓝[>] 0) atTop := by
  simp only [Real.sqrt_div_self, ← Real.sqrt_inv]
  exact Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero

/-- The root of a small number is small. -/
theorem tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds

/-- The first cluster of three lines. -/
theorem termTendsto_pentagon_lower :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, 1 - e, 1 - e ^ 2, 1])
        (axisFeet ![0, 1 - e, 1 - e + e ^ 2, 1])) (𝓝[>] 0)
      (cable ![none, some 0, some 1, some 2] associatorSeries) := by
  have h := termTendsto_far (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))
    (axisFeet ![0, 1, 1]) (axisFeet ![0, 0, 1] - axisFeet ![0, 1, 1])
    (axisFeet ![1, 0, 1, 1]) (axisFeet ![0, 0, -1, 0]) (axisFeet ![-1, 0, 0, 0])
    ?_ ?_ ?_ ?_ (A := fun L => L⁻¹) (B := fun L => 1 - L⁻¹) (a := 0) (b := 1)
    tendsto_inv_atTop_zero (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1)
  · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_small] with e ⟨he, he'⟩
    simp only [Function.comp_apply, inv_inv]
    rw [← segment_part _ _ (by linarith : e < 1 - e)]
    refine (segment_congr_move (r := e) he ![e⁻¹ - 1, 0] ![e⁻¹ - 1, 0] ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet, he.ne'] <;> field_simp <;> ring
  · intro x i hx
    fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp [axisFeet]
  · intro x i hx
    fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp [axisFeet]
  · intro x hx
    fin_cases x <;> simp at hx <;> funext j <;> fin_cases j <;> simp [axisFeet]
  · intro x y hx hq
    have := congrFun hq 0
    fin_cases x <;> fin_cases y <;> simp [axisFeet] at hx this ⊢

/-- The last cluster of three lines. -/
theorem termTendsto_pentagon_upper :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, e - e ^ 2, e, 1])
        (axisFeet ![0, e ^ 2, e, 1])) (𝓝[>] 0)
      (cable ![some 0, some 1, some 2, none] associatorSeries) := by
  have h := termTendsto_far (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3))
    (axisFeet ![0, 1, 1]) (axisFeet ![0, 0, 1] - axisFeet ![0, 1, 1])
    (axisFeet ![0, 1, 1, 0]) (axisFeet ![0, -1, 0, 0]) (axisFeet ![0, 0, 0, 1])
    ?_ ?_ ?_ ?_ (A := fun L => L⁻¹) (B := fun L => 1 - L⁻¹) (a := 0) (b := 1)
    tendsto_inv_atTop_zero (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1)
  · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_small] with e ⟨he, he'⟩
    simp only [Function.comp_apply, inv_inv]
    rw [← segment_part _ _ (by linarith : e < 1 - e)]
    refine (segment_congr_move (r := e) he 0 0 ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> (simp [axisFeet]; try (field_simp; try ring))
  · intro x i hx
    fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp [axisFeet]
  · intro x i hx
    fin_cases x <;> simp at hx <;> subst hx <;> funext j <;> fin_cases j <;> simp [axisFeet]
  · intro x hx
    fin_cases x <;> simp at hx <;> funext j <;> fin_cases j <;> simp [axisFeet]
  · intro x y hx hq
    have := congrFun hq 0
    fin_cases x <;> fin_cases y <;> simp [axisFeet] at hx this ⊢

/-- The middle pair moves as one line. -/
theorem termTendsto_pentagon_middle :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, 1 - e, 1 - e + e ^ 2, 1])
        (axisFeet ![0, e - e ^ 2, e, 1])) (𝓝[>] 0)
      (cable ![some 0, some 1, some 1, some 2] associatorSeries) := by
  have e0 : (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) =
      fun x => some ((![0, 1, 1, 2] : Fin 4 → Fin 3) x) := funext fun x => by fin_cases x <;> rfl
  rw [e0, associatorSeries, segment, cable_holonomy]
  have h := termTendsto_tight (axisFeet ![0, 1, 1] ∘ (![0, 1, 1, 2] : Fin 4 → Fin 3))
    (axisFeet ![0, 0, 1, 0])
    ((axisFeet ![0, 0, 1] - axisFeet ![0, 1, 1]) ∘ (![0, 1, 1, 2] : Fin 4 → Fin 3))
    (A := Real.sqrt) (B := fun c => 1 - Real.sqrt c + c) zero_lt_one ?_ tendsto_sqrt_nhdsGT_zero
    ?_ (Or.inr ?_) (Or.inr ?_)
  · refine (h.comp tendsto_sq_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_small] with e ⟨he, he'⟩
    simp only [Function.comp_apply, Real.sqrt_sq he.le]
    rw [← segment_part _ _ (by nlinarith : e < 1 - e + e ^ 2)]
    refine (segment_congr_move one_pos 0 0 ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> ring
  · intro c hc i k hik
    have := congrFun hik 0
    fin_cases i <;> fin_cases k <;> simp [axisFeet] at this ⊢ <;> linarith [hc.1, hc.2]
  · simpa using (tendsto_sqrt_nhdsGT_zero.const_sub 1).add
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  · simpa using tendsto_sqrt_div_self
  · refine (tendsto_atTop_add_const_right _ (-1) tendsto_sqrt_div_self).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    field_simp
    ring

/-- The last pair stands as one line. -/
theorem termTendsto_pentagon_right :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, 1 - e, 1 - e ^ 2, 1])
        (axisFeet ![0, e - e ^ 2, 1 - e ^ 2, 1])) (𝓝[>] 0)
      (cable ![some 0, some 1, some 2, some 2] associatorSeries) := by
  have e0 : (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) =
      fun x => some ((![0, 1, 2, 2] : Fin 4 → Fin 3) x) := funext fun x => by fin_cases x <;> rfl
  rw [e0, associatorSeries, segment, cable_holonomy]
  have h := termTendsto_tight (axisFeet ![0, 1, 1] ∘ (![0, 1, 2, 2] : Fin 4 → Fin 3))
    (axisFeet ![0, 0, -1, 0])
    ((axisFeet ![0, 0, 1] - axisFeet ![0, 1, 1]) ∘ (![0, 1, 2, 2] : Fin 4 → Fin 3))
    (A := Real.sqrt) (B := fun c => 1 - Real.sqrt c + c) zero_lt_one ?_ tendsto_sqrt_nhdsGT_zero
    ?_ (Or.inr ?_) (Or.inr ?_)
  · refine (h.comp tendsto_sq_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_small] with e ⟨he, he'⟩
    simp only [Function.comp_apply, Real.sqrt_sq he.le]
    rw [← segment_part _ _ (by nlinarith : e < 1 - e + e ^ 2)]
    refine (segment_congr_move one_pos 0 0 ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> ring
  · intro c hc i k hik
    have := congrFun hik 0
    fin_cases i <;> fin_cases k <;> simp [axisFeet] at this ⊢ <;> linarith [hc.1, hc.2]
  · simpa using (tendsto_sqrt_nhdsGT_zero.const_sub 1).add
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  · simpa using tendsto_sqrt_div_self
  · refine (tendsto_atTop_add_const_right _ (-1) tendsto_sqrt_div_self).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    field_simp
    ring

/-- The first pair stands as one line. -/
theorem termTendsto_pentagon_left :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, e ^ 2, 1 - e + e ^ 2, 1])
        (axisFeet ![0, e ^ 2, e, 1])) (𝓝[>] 0)
      (cable ![some 0, some 0, some 1, some 2] associatorSeries) := by
  have e0 : (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) =
      fun x => some ((![0, 0, 1, 2] : Fin 4 → Fin 3) x) := funext fun x => by fin_cases x <;> rfl
  rw [e0, associatorSeries, segment, cable_holonomy]
  have h := termTendsto_tight (axisFeet ![0, 1, 1] ∘ (![0, 0, 1, 2] : Fin 4 → Fin 3))
    (axisFeet ![0, 1, 0, 0])
    ((axisFeet ![0, 0, 1] - axisFeet ![0, 1, 1]) ∘ (![0, 0, 1, 2] : Fin 4 → Fin 3))
    (A := fun c => Real.sqrt c - c) (B := fun c => 1 - Real.sqrt c) zero_lt_one ?_ ?_ ?_
    (Or.inr ?_) (Or.inr ?_)
  · refine (h.comp tendsto_sq_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_small] with e ⟨he, he'⟩
    simp only [Function.comp_apply, Real.sqrt_sq he.le]
    rw [← segment_part _ _ (by nlinarith : e - e ^ 2 < 1 - e)]
    refine (segment_congr_move one_pos 0 0 ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> (simp [axisFeet]; try ring)
  · intro c hc i k hik
    have := congrFun hik 0
    fin_cases i <;> fin_cases k <;> simp [axisFeet] at this ⊢ <;> linarith [hc.1, hc.2]
  · simpa using tendsto_sqrt_nhdsGT_zero.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  · simpa using tendsto_sqrt_nhdsGT_zero.const_sub 1
  · refine (tendsto_atTop_add_const_right _ (-1) tendsto_sqrt_div_self).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    field_simp
    ring
  · simpa using tendsto_sqrt_div_self

/-- Two pairs far apart, each moving radially. -/
theorem termTendsto_pentagon_between :
    TermTendsto (fun e : ℝ => segment (axisFeet ![0, e - e ^ 2, 1 - e ^ 2, 1])
        (axisFeet ![0, e ^ 2, 1 - e + e ^ 2, 1])) (𝓝[>] 0) 1 := by
  have h := termTendsto_one_of_far (axisFeet ![0, 1, 0, 0]) (axisFeet ![0, -1, -1, 0])
    (axisFeet ![0, 0, 1, 1]) (A := fun L => L⁻¹) (B := fun L => 1 - L⁻¹) (a := 0) (b := 1)
    tendsto_inv_atTop_zero (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1) ?_
  · refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_small] with e ⟨he, he'⟩
    simp only [Function.comp_apply, inv_inv]
    rw [← segment_part _ _ (by linarith : e < 1 - e)]
    refine (segment_congr_move (r := e) he 0 0 ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> simp [axisFeet] <;> field_simp <;> ring
  · intro P hP c
    have key : ∀ k k', axisFeet (![0, 0, 1, 1] : Fin 4 → ℝ) (P.col k) 0 =
        axisFeet (![0, 0, 1, 1] : Fin 4 → ℝ) (P.col k') 0 := fun k k' => congrFun (hP k k') 0
    by_cases h0 : P.col 0 = 0 ∨ P.col 0 = 1
    · refine pieceDensity_eq_zero_of_radial (q := axisFeet ![0, 1, 0, 0]) (μ := -1) (c₀ := 0)
        (c := 0) P (fun l j => ?_) fun l j => ?_ <;>
      · have := key 0 l
        rcases h0 with h0 | h0 <;> rw [h0] at this <;>
          generalize P.col l = x at this ⊢ <;>
          fin_cases x <;> fin_cases j <;> simp [axisFeet] at this ⊢
    · push Not at h0
      refine pieceDensity_eq_zero_of_radial (q := axisFeet ![0, 0, -1, 0]) (μ := 1) (c₀ := -1)
        (c := ![c, 0]) P (fun l j => ?_) fun l j => ?_ <;>
      · have := key 0 l
        generalize P.col l = x at this ⊢
        generalize P.col 0 = z at this h0
        fin_cases x <;> fin_cases z <;> fin_cases j <;> simp [axisFeet] at this h0 ⊢

/-- **The pentagon** of the associator series. -/
theorem pentagon_associatorSeries :
    cable ![none, some 0, some 1, some 2] associatorSeries *
          cable ![some 0, some 1, some 1, some 2] associatorSeries *
          cable ![some 0, some 1, some 2, none] associatorSeries =
      cable ![some 0, some 1, some 2, some 2] associatorSeries *
        cable ![some 0, some 0, some 1, some 2] associatorSeries := by
  have hR := (termTendsto_pentagon_right.mul termTendsto_pentagon_between).mul
    termTendsto_pentagon_left
  rw [mul_one] at hR
  refine ((termTendsto_pentagon_lower.mul termTendsto_pentagon_middle).mul
    termTendsto_pentagon_upper).congr' ?_ |>.unique hR
  filter_upwards [eventually_small] with e ⟨he, he'⟩
  have tri : ∀ {x y z : Fin 4 → ℝ}, StrictMono x → StrictMono y → StrictMono z →
      segment (axisFeet x) (axisFeet y) * segment (axisFeet y) (axisFeet z) =
        segment (axisFeet x) (axisFeet z) := fun hx hy hz =>
    segment_mul_segment_of_triangle fun a b ha hb hab => injective_axisFeet_triangle hx hy hz ha hb hab
  have mono : ∀ x y : ℝ, 0 < x → x < y → y < 1 → StrictMono (![0, x, y, 1] : Fin 4 → ℝ) :=
    fun x y h1 h2 h3 => Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [*]
  have ha : StrictMono (![0, e ^ 2, e, 1] : Fin 4 → ℝ) :=
    mono _ _ (by positivity) (by nlinarith) (by linarith)
  have hb : StrictMono (![0, e - e ^ 2, e, 1] : Fin 4 → ℝ) :=
    mono _ _ (by nlinarith) (by nlinarith) (by linarith)
  have hc : StrictMono (![0, 1 - e, 1 - e + e ^ 2, 1] : Fin 4 → ℝ) :=
    mono _ _ (by linarith) (by nlinarith) (by nlinarith)
  have hd : StrictMono (![0, 1 - e, 1 - e ^ 2, 1] : Fin 4 → ℝ) :=
    mono _ _ (by linarith) (by nlinarith) (by nlinarith)
  have h1 : StrictMono (![0, e ^ 2, 1 - e + e ^ 2, 1] : Fin 4 → ℝ) :=
    mono _ _ (by positivity) (by nlinarith) (by nlinarith)
  have h2 : StrictMono (![0, e - e ^ 2, 1 - e ^ 2, 1] : Fin 4 → ℝ) :=
    mono _ _ (by nlinarith) (by nlinarith) (by nlinarith)
  rw [tri hd hc hb, tri hd hb ha, tri hd h2 h1, tri hd h1 ha]

end Jacobi.Strands

end
