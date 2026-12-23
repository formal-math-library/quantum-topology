/-
The graphs along which the links of a cube lie in the surface of their changes.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The graphs of a cube

Each of `N` disjoint balls in a manifold `Y` shows the pictures `m`, …, `1`, `0` one after the
other.  In the surface of all changes, which lies in `ℝ × Y`, the ball `i` changes from the picture
`j + 1` to the picture `j` at the time `eventTime i j`.  The link with the pictures `v` lies in this
surface along the graph of a function, which is constant off thin shells round the balls.  If one
link comes after another then so does its graph.

Each ball has twice as much time between two changes as the ball before it.  Off the balls a link
lies before all changes which its pictures have not seen, apart from the last change in each ball.
It lies after the changes in a ball which its picture there has seen, if it has none of the pictures
`3`, …, `m` in the later balls and only the pictures `0` and `1` in the earlier ones.

## Main definitions

* `FurtherProofs.SingularCube.eventTime i j`: the beginning of a change.
* `FurtherProofs.SingularCube.outerLevel v`: the value of the function off the balls.
* `FurtherProofs.SingularCube.innerLevel v i`: its value in the ball `i`.

## Main result

* `FurtherProofs.SingularCube.exists_graphs`
-/

open Finset Set Filter
open scoped ContDiff Interval Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {N m : ℕ} {v w : Fin N → Fin (m + 1)} {i : Fin N} {j : Fin m}

/-- The time from one change in the ball `i` to the next. -/
def period (m : ℕ) (i : Fin N) : ℝ := (2 * m * N + 10 * N + 20) * 2 ^ (i : ℕ)

/-- The beginning of the change in the ball `i` from the picture `j + 1` to the picture `j`. -/
def eventTime (i : Fin N) (j : Fin m) : ℝ :=
  (3 - (j : ℕ)) * period m i - (3 * m * N + 20 * N + 30) + 10 * (i : ℕ) - 1 / 2

/-- The first time off the balls, in suitable units, at which the pictures `v` do not show a change
that has happened.  The last changes in the balls do not count. -/
private def firstStep (v : Fin N → Fin (m + 1)) : ℤ :=
  (insert (2 ^ (N + 2))
    ((univ.filter fun x : Fin N × Fin m => 1 ≤ (x.2 : ℕ) ∧ (x.2 : ℕ) < v x.1).image
      fun x => (3 - (x.2 : ℤ)) * 2 ^ (x.1 : ℕ))).min' (insert_nonempty _ _)

/-- The value off the balls of the function whose graph shows the pictures `v`. -/
def outerLevel (v : Fin N → Fin (m + 1)) : ℝ :=
  (2 * m * N + 10 * N + 20) * firstStep v - (3 * m * N + 20 * N + 40) - 2 * ∑ k, (v k : ℝ)

/-- The value in the ball `i` of the function whose graph shows the pictures `v`. -/
def innerLevel (v : Fin N → Fin (m + 1)) (i : Fin N) : ℝ :=
  (7 / 2 - (v i : ℕ)) * period m i - (3 * m * N + 20 * N + 30) + 10 * (i : ℕ) +
    (m * N - 2 * ∑ k, (v k : ℝ))

theorem le_period (m : ℕ) (i : Fin N) : 2 * m * N + 10 * N + 20 ≤ period m i :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)

theorem twenty_le_period (m : ℕ) (i : Fin N) : 20 ≤ period m i :=
  le_trans (le_add_of_nonneg_left (by positivity)) (le_period m i)

private theorem sum_add_one_le (h : w < v) : ∑ k, (w k : ℝ) + 1 ≤ ∑ k, (v k : ℝ) := by
  obtain ⟨h, k, hk⟩ := Pi.lt_def.1 h
  have h1 : ∑ k, (w k : ℕ) < ∑ k, (v k : ℕ) :=
    sum_lt_sum (fun k _ => Fin.le_def.1 (h k)) ⟨k, Finset.mem_univ k, Fin.lt_def.1 hk⟩
  exact_mod_cast h1

theorem outerLevel_add_two_le (h : w < v) : outerLevel v + 2 ≤ outerLevel w := by
  have h1 : firstStep v ≤ firstStep w := min'_subset _ (insert_subset_insert _ (image_subset_image
    fun x hx => by
      have h1 := Fin.le_def.1 (h.le x.1)
      simp only [mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega))
  have h2 : (firstStep v : ℝ) ≤ firstStep w := by exact_mod_cast h1
  have h3 := sum_add_one_le h
  have h4 : (0 : ℝ) ≤ 2 * m * N + 10 * N + 20 := by positivity
  unfold outerLevel
  nlinarith

theorem innerLevel_add_two_le (h : w < v) (i : Fin N) : innerLevel v i + 2 ≤ innerLevel w i := by
  have h1 := sum_add_one_le h
  have h2 : (w i : ℝ) ≤ (v i : ℕ) := by exact_mod_cast h.le i
  unfold innerLevel
  nlinarith [twenty_le_period m i]

private theorem sum_mem_Icc (v : Fin N → Fin (m + 1)) : ∑ k, (v k : ℝ) ∈ Icc 0 (m * N : ℝ) := by
  refine ⟨sum_nonneg fun k _ => Nat.cast_nonneg _, ?_⟩
  have h := sum_le_card_nsmul univ (fun k => (v k : ℝ)) m fun k _ => by
    exact_mod_cast Nat.le_of_lt_succ (v k).2
  rwa [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h

/-- In a ball a link lies after the changes which its picture has seen. -/
theorem eventTime_add_ten_le (h : v i ≤ j.castSucc) : eventTime i j + 10 ≤ innerLevel v i := by
  have h1 := sum_mem_Icc v
  have h2 : (v i : ℝ) ≤ (j : ℕ) := by exact_mod_cast Fin.le_def.1 h
  unfold eventTime innerLevel
  nlinarith [le_period m i, twenty_le_period m i, h1.1, h1.2]

/-- In a ball a link lies before the changes which its picture has not seen. -/
theorem innerLevel_add_nine_le (h : j.succ ≤ v i) : innerLevel v i + 9 ≤ eventTime i j := by
  have h1 := sum_mem_Icc v
  have h2 : ((j : ℕ) : ℝ) + 1 ≤ (v i : ℕ) := by exact_mod_cast Fin.le_def.1 h
  unfold eventTime innerLevel
  nlinarith [le_period m i, twenty_le_period m i, h1.1, h1.2]

private theorem eventTime_eq (i : Fin N) (j : Fin m) : eventTime i j =
    (2 * m * N + 10 * N + 20) * ((3 - (j : ℤ)) * 2 ^ (i : ℕ) : ℤ) - (3 * m * N + 20 * N + 30) +
      10 * (i : ℕ) - 1 / 2 := by
  rw [eventTime, period]
  push_cast
  ring

/-- **Off the balls a link lies before the changes which it has not seen**, apart from the last
change in each ball. -/
theorem outerLevel_add_nine_le (h0 : 1 ≤ (j : ℕ)) (hj : j.succ ≤ v i) :
    outerLevel v + 9 ≤ eventTime i j := by
  have h1 : firstStep v ≤ (3 - (j : ℤ)) * 2 ^ (i : ℕ) := min'_le _ _ (mem_insert_of_mem
    (mem_image.2 ⟨(i, j), mem_filter.2 ⟨Finset.mem_univ _, h0, Fin.le_def.1 hj⟩, rfl⟩))
  have h2 : (firstStep v : ℝ) ≤ ((3 - (j : ℤ)) * 2 ^ (i : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 := (sum_mem_Icc v).1
  have h4 : (0 : ℝ) ≤ 2 * m * N + 10 * N + 20 := by positivity
  have h5 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [eventTime_eq, outerLevel]
  nlinarith

private theorem eventTime_add_ten_le_outerLevel (h : (3 - (j : ℤ)) * 2 ^ (i : ℕ) < firstStep v) :
    eventTime i j + 10 ≤ outerLevel v := by
  have h1 : (((3 - (j : ℤ)) * 2 ^ (i : ℕ) : ℤ) : ℝ) + 1 ≤ firstStep v := by
    exact_mod_cast Int.add_one_le_iff.2 h
  have h2 := (sum_mem_Icc v).2
  have h3 : (0 : ℝ) ≤ 2 * m * N + 10 * N + 20 := by positivity
  have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  rw [eventTime_eq, outerLevel]
  nlinarith

/-- Off the balls a link does not lie near the beginning of a change. -/
theorem outerLevel_add_nine_le_or (v : Fin N → Fin (m + 1)) (i : Fin N) (j : Fin m) :
    outerLevel v + 9 ≤ eventTime i j ∨ eventTime i j + 10 ≤ outerLevel v := by
  rcases lt_or_ge ((3 - (j : ℤ)) * 2 ^ (i : ℕ)) (firstStep v) with h | h
  · exact .inr (eventTime_add_ten_le_outerLevel h)
  · have h2 : (firstStep v : ℝ) ≤ ((3 - (j : ℤ)) * 2 ^ (i : ℕ) : ℤ) := by exact_mod_cast h
    have h3 := (sum_mem_Icc v).1
    have h4 : (0 : ℝ) ≤ 2 * m * N + 10 * N + 20 := by positivity
    have h5 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    refine .inl ?_
    rw [eventTime_eq, outerLevel]
    nlinarith

/-- **Off the balls a link lies after the changes of a ball which its picture has seen**, if the
earlier balls show the pictures `0` and `1` and the later ones none before `2`. -/
theorem eventTime_add_le (h : ∀ k < i, (v k : ℕ) ≤ 1) (h' : ∀ k, i < k → (v k : ℕ) ≤ 2)
    (hj : v i ≤ j.castSucc) : eventTime i j + 10 ≤ outerLevel v := by
  have h0 {k : ℕ} (hk : (i : ℕ) + 2 ≤ k) : (3 - (j : ℤ)) * 2 ^ (i : ℕ) < 2 ^ k := by
    have h1 : (2 : ℤ) ^ ((i : ℕ) + 2) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
    have h2 : (0 : ℤ) < 2 ^ (i : ℕ) := by positivity
    rw [pow_add] at h1
    nlinarith
  refine eventTime_add_ten_le_outerLevel ((lt_min'_iff _ _).2 fun z hz => ?_)
  simp only [Finset.mem_insert, Finset.mem_image, mem_filter, Finset.mem_univ, true_and,
    Prod.exists] at hz
  obtain rfl | ⟨k, l, ⟨hl, hlk⟩, rfl⟩ := hz
  · exact h0 (by omega)
  · rcases lt_trichotomy k i with hk | rfl | hk
    · have := h k hk
      omega
    · have h1 : (l : ℤ) < j := by exact_mod_cast hlk.trans_le (Fin.le_def.1 hj)
      have h2 : (0 : ℤ) < 2 ^ (k : ℕ) := by positivity
      nlinarith
    · have h1 : (l : ℕ) = 1 := by have := h' k hk; omega
      have h2 := h0 (k := (k : ℕ) + 1) (by have := Fin.lt_def.1 hk; omega)
      rw [h1]
      rw [pow_succ] at h2
      push_cast
      linarith

/-- **Different changes begin at different times.** -/
theorem ten_le_abs_eventTime_sub {i' : Fin N} {j' : Fin m} (h : (i, j) ≠ (i', j')) :
    10 ≤ |eventTime i j - eventTime i' j'| := by
  let c : ℝ := 2 * m * N + 10 * N + 20
  let d : ℤ := (3 - (j : ℕ)) * 2 ^ (i : ℕ) - (3 - (j' : ℕ)) * 2 ^ (i' : ℕ)
  let e : ℤ := (i : ℕ) - (i' : ℕ)
  have h1 : eventTime i j - eventTime i' j' = c * d + 10 * e := by
    simp only [eventTime, period, c, d, e]
    push_cast
    ring
  have hc : 10 * (N : ℝ) + 20 ≤ c := by
    have h2 : (0 : ℝ) ≤ m * N := by positivity
    linarith
  have he : (e : ℝ) ≤ N ∧ -(N : ℝ) ≤ e := by
    have h2 : e ≤ N ∧ -(N : ℤ) ≤ e := by omega
    exact_mod_cast h2
  rw [h1]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hd : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hd
    exact le_abs.2 (.inr (by nlinarith))
  · have h2 : e ≠ 0 := fun h2 => by
      obtain rfl : i = i' := Fin.ext (by omega)
      have h3 := mul_right_cancel₀ (by positivity) (sub_eq_zero.1 hd)
      exact h (congrArg _ (Fin.ext (by omega)))
    have h3 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    rw [hd, Int.cast_zero, mul_zero, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith
  · have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact le_abs.2 (.inl (by nlinarith))

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {C U : Fin N → Set Y}

/-- **The graphs of a cube.** They move only in the shells between the sets `C i` and the open sets
`U i`, where their steps are given by the functions `f i`. -/
theorem exists_graphs {f : Fin N → C^∞⟮I, Y; 𝓘(ℝ), ℝ⟯}
    (hf : ∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) (hf0 : ∀ i, ∀ᶠ y in 𝓝ˢ (U i)ᶜ, f i y = 0)
    (hf1 : ∀ i, ∀ᶠ y in 𝓝ˢ (C i), f i y = 1) (hU : ∀ i, IsOpen (U i)) (hCU : ∀ i, C i ⊆ U i)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ h : (Fin N → Fin (m + 1)) → C^∞⟮I, Y; 𝓘(ℝ), ℝ⟯,
      (∀ v, ∀ᶠ y in 𝓝ˢ (⋃ i, U i)ᶜ, h v y = outerLevel v) ∧
      (∀ v i, ∀ᶠ y in 𝓝ˢ (C i), h v y = innerLevel v i) ∧
      (∀ v i, ∀ y ∈ U i, h v y = outerLevel v + f i y * (innerLevel v i - outerLevel v)) ∧
      ∀ v w, w < v → ∀ y, h v y + 2 ≤ h w y := by
  let h (v : Fin N → Fin (m + 1)) : C^∞⟮I, Y; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun y => outerLevel v + ∑ i, f i y * (innerLevel v i - outerLevel v),
      contMDiff_const.add (contMDiff_finsetSum fun i _ => (f i).contMDiff.mul contMDiff_const)⟩
  have h0 {y : Y} (hy : ∀ i, f i y = 0) (v) : h v y = outerLevel v := by
    show outerLevel v + ∑ i, f i y * _ = _
    simp [hy]
  have h1 {y : Y} {i : Fin N} (hy : y ∈ U i) (v) :
      h v y = outerLevel v + f i y * (innerLevel v i - outerLevel v) :=
    congrArg _ (Fintype.sum_eq_single i fun j hj => by
      rw [(hf0 j).self_of_nhdsSet _ fun hy' => disjoint_left.1 (hd hj) hy' hy, zero_mul])
  refine ⟨h, fun v => ?_, fun v i => ?_, fun v i y hy => h1 hy v, fun v w hvw y => ?_⟩
  · filter_upwards [eventually_all.2 fun i => (hf0 i).filter_mono
      (nhdsSet_mono (compl_subset_compl.2 (subset_iUnion U i)))] with y hy using h0 hy v
  · filter_upwards [hf1 i, (hU i).mem_nhdsSet.2 (hCU i)] with y hy hy'
    rw [h1 hy', hy, one_mul, add_sub_cancel]
  · by_cases hy : ∃ i, y ∈ U i
    · obtain ⟨i, hy⟩ := hy
      rw [h1 hy, h1 hy]
      have := outerLevel_add_two_le hvw
      have := innerLevel_add_two_le hvw i
      have := hf i y
      nlinarith [this.1, this.2]
    · have h2 (i) : f i y = 0 := (hf0 i).self_of_nhdsSet _ fun hy' => hy ⟨i, hy'⟩
      rw [h0 h2, h0 h2]
      exact outerLevel_add_two_le hvw

end Manifold

end FurtherProofs.SingularCube
