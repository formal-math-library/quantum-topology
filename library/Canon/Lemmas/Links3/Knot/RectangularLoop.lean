/-
A closed curve in space above and below a closed chain of vertical and horizontal arcs.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# A curve along vertical and horizontal arcs

Given the lines of the vertical and of the horizontal arcs of a closed chain in the plane, a closed
curve in `ℝ³` runs through the arcs with constant speed, above the plane along the vertical arcs and
below it along the horizontal ones.  The vertical arcs can be bent to the side.
-/

namespace Published3

open Set

variable {n : ℕ}

/-- The point at the time `f` between `0` and `1` on the arc number `m` of the closed chain of arcs
on the lines `s k` and `t k`, in the order of the curve: the vertical arcs have even numbers and run
above the plane, the horizontal ones have odd numbers and run below it.  The vertical arcs are bent
to the side by a multiple of `b`. -/
noncomputable def arcPoint (b : ℝ) (s t : ZMod n → ℝ) (m : ℤ) (f : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if m % 2 = 0 then
    !₂[s (m / 2 : ℤ) + b * (f * (1 - f)), (1 - f) * t ((m / 2 : ℤ) - 1) + f * t (m / 2 : ℤ),
      f * (1 - f)]
  else
    !₂[(1 - f) * s (m / 2 : ℤ) + f * s ((m / 2 : ℤ) + 1), t (m / 2 : ℤ), -(f * (1 - f))]

/-- The curve that runs through the arcs one after the other, `e` of them in a unit of time. -/
noncomputable def rectangularLoop (e b : ℝ) (s t : ZMod n → ℝ) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  arcPoint b s t ⌊u * e⌋ (Int.fract (u * e))

variable {e b : ℝ} {s t : ZMod n → ℝ}

theorem arcPoint_two_mul (k : ℤ) (f : ℝ) : arcPoint b s t (2 * k) f =
    !₂[s k + b * (f * (1 - f)), (1 - f) * t (k - 1) + f * t k, f * (1 - f)] := by
  rw [arcPoint, if_pos (by omega), show 2 * k / 2 = k by omega]

theorem arcPoint_two_mul_add_one (k : ℤ) (f : ℝ) : arcPoint b s t (2 * k + 1) f =
    !₂[(1 - f) * s k + f * s (k + 1), t k, -(f * (1 - f))] := by
  rw [arcPoint, if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

theorem arcPoint_one (m : ℤ) : arcPoint b s t m 1 = arcPoint b s t (m + 1) 0 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [arcPoint_two_mul, arcPoint_two_mul_add_one]
    simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, arcPoint_two_mul, arcPoint_two_mul_add_one]
    simp

theorem arcPoint_add_two_mul (m : ℤ) (f : ℝ) :
    arcPoint b s t (m + 2 * n) f = arcPoint b s t m f := by
  rw [arcPoint, arcPoint, show (m + 2 * n) % 2 = m % 2 by omega,
    show (m + 2 * n) / 2 = m / 2 + n by omega]
  simp

theorem continuous_arcPoint (m : ℤ) : Continuous (arcPoint b s t m) := by
  unfold arcPoint
  split_ifs
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

theorem rectangularLoop_eq {m : ℤ} {u : ℝ} (h : u * e ∈ Icc (m : ℝ) (m + 1)) :
    rectangularLoop e b s t u = arcPoint b s t m (u * e - m) := by
  rcases h.2.lt_or_eq with h2 | h2
  · have hf : ⌊u * e⌋ = m := Int.floor_eq_iff.2 ⟨h.1, h2⟩
    rw [rectangularLoop, Int.fract, hf]
  · have hf : ⌊u * e⌋ = m + 1 := by rw [h2]; exact_mod_cast Int.floor_intCast (m + 1)
    rw [rectangularLoop, Int.fract, hf, h2, add_sub_cancel_left, arcPoint_one]
    push_cast
    rw [sub_self]

theorem continuous_rectangularLoop : Continuous (rectangularLoop e b s t) := by
  have hc : Continuous fun u : ℝ => u * e := by fun_prop
  have hl : LocallyFinite fun m : ℤ => Icc (m : ℝ) (m + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))
  refine (hl.preimage_continuous hc).continuous ?_ (fun m => isClosed_Icc.preimage hc) fun m => ?_
  · refine eq_univ_of_forall fun u => mem_iUnion.2 ⟨⌊u * e⌋, ?_⟩
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · refine ContinuousOn.congr (f := fun u => arcPoint b s t m (u * e - m)) ?_
      fun u hu => rectangularLoop_eq hu
    exact ((continuous_arcPoint m).comp (hc.sub continuous_const)).continuousOn

theorem periodic_rectangularLoop {p : ℝ} (hp : p * e = 2 * n) :
    Function.Periodic (rectangularLoop e b s t) p := fun u => by
  have h : (u + p) * e = u * e + (2 * n : ℤ) := by
    push_cast
    rw [add_mul, hp]
  rw [rectangularLoop, h, Int.floor_add_intCast, Int.fract_add_intCast, arcPoint_add_two_mul]
  rfl

theorem mul_mem_Icc (he : 0 < e) {m : ℤ} {u : ℝ}
    (h : u ∈ Icc ((m : ℝ) / e) (((m + 1 : ℤ) : ℝ) / e)) : u * e ∈ Icc (m : ℝ) (m + 1) := by
  rw [mem_Icc, div_le_iff₀ he, le_div_iff₀ he] at h
  push_cast at h
  exact h

theorem rectangularLoop_vertical (he : 0 < e) {k : ℤ} {u : ℝ}
    (h : u ∈ Icc (((2 * k : ℤ) : ℝ) / e) (((2 * k + 1 : ℤ) : ℝ) / e)) :
    rectangularLoop e b s t u = !₂[s k + b * ((u * e - (2 * k : ℤ)) * (1 - (u * e - (2 * k : ℤ)))),
      (1 - (u * e - (2 * k : ℤ))) * t (k - 1) + (u * e - (2 * k : ℤ)) * t k,
      (u * e - (2 * k : ℤ)) * (1 - (u * e - (2 * k : ℤ)))] := by
  rw [rectangularLoop_eq (mul_mem_Icc he h), arcPoint_two_mul]

theorem rectangularLoop_horizontal (he : 0 < e) {k : ℤ} {u : ℝ}
    (h : u ∈ Icc (((2 * k + 1 : ℤ) : ℝ) / e) (((2 * k + 2 : ℤ) : ℝ) / e)) :
    rectangularLoop e b s t u =
      !₂[(1 - (u * e - (2 * k + 1 : ℤ))) * s k + (u * e - (2 * k + 1 : ℤ)) * s (k + 1), t k,
        -((u * e - (2 * k + 1 : ℤ)) * (1 - (u * e - (2 * k + 1 : ℤ))))] := by
  rw [rectangularLoop_eq (mul_mem_Icc he (by rwa [show 2 * k + 1 + 1 = 2 * k + 2 by ring])),
    arcPoint_two_mul_add_one]

theorem strictMonoOn_or_strictAntiOn_arc {x y z : ℝ} (he : 0 < e) (hxy : x ≠ y) {h : ℝ → ℝ}
    {S : Set ℝ} (hh : ∀ u ∈ S, h u = (1 - (u * e - z)) * x + (u * e - z) * y) :
    StrictMonoOn h S ∨ StrictAntiOn h S := by
  rcases hxy.lt_or_gt with hxy | hxy
  · left
    intro u hu v hv huv
    rw [hh u hu, hh v hv]
    nlinarith [mul_pos (sub_pos.2 (mul_lt_mul_of_pos_right huv he)) (sub_pos.2 hxy)]
  · right
    intro u hu v hv huv
    rw [hh u hu, hh v hv]
    nlinarith [mul_pos (sub_pos.2 (mul_lt_mul_of_pos_right huv he)) (sub_pos.2 hxy)]

/-- Along the vertical arcs the second coordinate of the curve is strictly monotone. -/
theorem rectangularLoop_vertical_monotone (he : 0 < e) {k : ℤ} (hk : t (k - 1) ≠ t k) :
    StrictMonoOn (fun u => rectangularLoop e b s t u 1)
        (Icc (((2 * k : ℤ) : ℝ) / e) (((2 * k + 1 : ℤ) : ℝ) / e)) ∨
      StrictAntiOn (fun u => rectangularLoop e b s t u 1)
        (Icc (((2 * k : ℤ) : ℝ) / e) (((2 * k + 1 : ℤ) : ℝ) / e)) :=
  strictMonoOn_or_strictAntiOn_arc he hk (z := (2 * k : ℤ)) fun u hu => by
    rw [rectangularLoop_vertical he hu]
    simp

/-- Along the horizontal arcs the first coordinate of the curve is strictly monotone. -/
theorem rectangularLoop_horizontal_monotone (he : 0 < e) {k : ℤ} (hk : s k ≠ s (k + 1)) :
    StrictMonoOn (fun u => rectangularLoop e b s t u 0)
        (Icc (((2 * k + 1 : ℤ) : ℝ) / e) (((2 * k + 2 : ℤ) : ℝ) / e)) ∨
      StrictAntiOn (fun u => rectangularLoop e b s t u 0)
        (Icc (((2 * k + 1 : ℤ) : ℝ) / e) (((2 * k + 2 : ℤ) : ℝ) / e)) :=
  strictMonoOn_or_strictAntiOn_arc he hk (z := (2 * k + 1 : ℤ)) fun u hu => by
    rw [rectangularLoop_horizontal he hu]
    simp

/-- Where a vertical arc meets a horizontal arc that is not next to it, the curve is higher on the
vertical one. -/
theorem rectangularLoop_over (he : 0 < e) (ht : Function.Injective t) {j k : ℤ}
    (h1 : (j : ZMod n) ≠ k) (h2 : (j : ZMod n) ≠ k + 1) {u v : ℝ}
    (hu : u ∈ Icc (((2 * j : ℤ) : ℝ) / e) (((2 * j + 1 : ℤ) : ℝ) / e))
    (hv : v ∈ Icc (((2 * k + 1 : ℤ) : ℝ) / e) (((2 * k + 2 : ℤ) : ℝ) / e))
    (h : rectangularLoop e b s t u 1 = rectangularLoop e b s t v 1) :
    rectangularLoop e b s t v 2 < rectangularLoop e b s t u 2 := by
  have hf : u * e - (2 * j : ℤ) ∈ Icc (0 : ℝ) 1 := by
    have := mul_mem_Icc he hu
    exact ⟨sub_nonneg.2 this.1, by linarith [this.2]⟩
  have hg : v * e - (2 * k + 1 : ℤ) ∈ Icc (0 : ℝ) 1 := by
    have := mul_mem_Icc he (m := 2 * k + 1) (by rwa [show 2 * k + 1 + 1 = 2 * k + 2 by ring])
    exact ⟨sub_nonneg.2 this.1, by linarith [this.2]⟩
  rw [rectangularLoop_vertical he hu, rectangularLoop_horizontal he hv] at h ⊢
  generalize u * e - (2 * j : ℤ) = f at *
  generalize v * e - (2 * k + 1 : ℤ) = g at *
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h ⊢
  have hf0 : f ≠ 0 := by
    rintro rfl
    refine h2 (eq_add_of_sub_eq (ht ?_))
    simpa using h
  have hf1 : f ≠ 1 := by
    rintro rfl
    refine h1 (ht ?_)
    simpa using h
  have h5 : 0 < f * (1 - f) :=
    mul_pos (lt_of_le_of_ne hf.1 hf0.symm) (sub_pos.2 (lt_of_le_of_ne hf.2 hf1))
  have h6 : 0 ≤ g * (1 - g) := mul_nonneg hg.1 (sub_nonneg.2 hg.2)
  linarith

end Published3
