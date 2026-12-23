/-
The end of the last of several pieces, made smooth, and functions that are switched on after it.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.FurtherProofs.SingularCube.CutLengths

/-!
# The end of the last piece

After the last of several pieces a function of the time is switched on.  If one piece comes long
after the others, then this happens as after this piece alone.

## Main definitions

* `FurtherProofs.SingularCube.lastTime`: the time of the last piece, made smooth.
* `FurtherProofs.SingularCube.onset`, `FurtherProofs.SingularCube.switch`: the function which is
  switched on.

## Main results

* `FurtherProofs.SingularCube.switch_union`: much earlier pieces do not count.
* `FurtherProofs.SingularCube.switch_singleton`: the function for one piece.
-/

open SingularInstanton Finset
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {A B : Finset (Fin N)} {τ τ' : Fin N → ℝ} {t c : ℝ} {i : Fin N}

/-! ### The last time -/

/-- **The time of the last piece** in `A`, made smooth. -/
def lastTime (A : Finset (Fin N)) (τ : Fin N → ℝ) : ℝ :=
  softMax (A ×ˢ {(0 : Fin 5)}) fun x => τ x.1

theorem contDiff_lastTime : ContDiff ℝ ∞ (lastTime A) :=
  (contDiff_softMax _).comp (contDiff_pi.2 fun x => contDiff_apply ℝ ℝ x.1)

/-- The last time moves with the pieces. -/
theorem lastTime_eq_add (hA : A.Nonempty) (h : ∀ i ∈ A, τ' i = τ i + c) :
    lastTime A τ' = lastTime A τ + c :=
  softMax_eq_add (hA.product (singleton_nonempty _)) fun x hx => h x.1 (mem_product.1 hx).1

theorem le_lastTime (hi : i ∈ A) : τ i ≤ lastTime A τ :=
  le_softMax (A := A ×ˢ {0}) (i := (i, 0)) (mem_product.2 ⟨hi, mem_singleton_self _⟩) fun x => τ x.1

theorem exists_lastTime_le (hA : A.Nonempty) (τ : Fin N → ℝ) :
    ∃ i ∈ A, lastTime A τ ≤ τ i + 1 / 2 := by
  have hA' : (A ×ˢ {(0 : Fin 5)}).Nonempty := hA.product (singleton_nonempty _)
  obtain ⟨x, hx, h⟩ := exists_mem_eq_sup' hA' fun x => τ x.1
  refine ⟨x.1, (mem_product.1 hx).1, ?_⟩
  have h1 := (abs_le.1 (abs_softMax_sub_le hA' fun x => τ x.1)).2
  rw [h] at h1
  rw [lastTime]
  linarith

/-- Much earlier pieces do not count. -/
theorem lastTime_union (hA : A.Nonempty) (h : ∀ i ∈ B, ∃ j ∈ A, τ i + 1 ≤ τ j) :
    lastTime (A ∪ B) τ = lastTime A τ := by
  rw [lastTime, union_product, softMax_union (hA.product (singleton_nonempty _)) fun x hx => ?_,
    lastTime]
  obtain ⟨hx, hx'⟩ := mem_product.1 hx
  obtain ⟨j, hj, hij⟩ := h x.1 hx
  exact ⟨(j, x.2), mem_product.2 ⟨hj, hx'⟩, hij⟩

theorem lastTime_singleton : lastTime {i} τ = τ i := by
  have h := sum_cutLength (C := {(i, (0 : Fin 5))}) (mem_singleton_self _) fun x => -τ x.1
  rw [sum_eq_zero fun A hA => ?_] at h
  · rw [lastTime, singleton_product_singleton]
    have h1 : (-fun x : Fin N × Fin 5 => -τ x.1) = fun x => τ x.1 := funext fun x => neg_neg _
    rw [h1] at h
    linarith
  · obtain ⟨hA, hA', j, hj⟩ := mem_filter.1 hA
    exact (hA' (mem_singleton.1 (mem_powerset.1 hA hj) ▸ hj)).elim

/-! ### The last pieces -/

/-- The weight of the times at which the last piece does not come long after the others. -/
def crowding (A : Finset (Fin N)) (τ : Fin N → ℝ) : ℝ :=
  1 - ∑ i ∈ A, ∏ j ∈ A.erase i, Real.smoothTransition (τ i - τ j - 1)

theorem contDiff_crowding : ContDiff ℝ ∞ (crowding A) :=
  contDiff_const.sub (ContDiff.sum fun i _ => contDiff_prod fun j _ =>
    Real.smoothTransition.contDiff.comp
      (((contDiff_apply ℝ ℝ i).sub (contDiff_apply ℝ ℝ j)).sub contDiff_const))

theorem crowding_congr (h : ∀ i ∈ A, τ' i = τ i + c) : crowding A τ' = crowding A τ := by
  refine congrArg (1 - ·) (sum_congr rfl fun i hi => prod_congr rfl fun j hj => ?_)
  rw [h i hi, h j (mem_of_mem_erase hj), add_sub_add_right_eq_sub]

/-- Much earlier pieces do not count. -/
theorem crowding_union (hA : A.Nonempty) (h : ∀ i ∈ B, ∀ j ∈ A, τ i + 2 ≤ τ j) :
    crowding (A ∪ B) τ = crowding A τ := by
  obtain ⟨k, hk⟩ := hA
  refine congrArg (1 - ·) ((sum_subset subset_union_left fun i hi hi' => ?_).symm.trans
    (sum_congr rfl fun i hi => (prod_subset (erase_subset_erase i subset_union_left)
      fun j hj hj' => ?_).symm))
  · have h1 := h i ((mem_union.1 hi).resolve_left hi') k hk
    exact prod_eq_zero (mem_erase.2 ⟨fun h2 => hi' (h2 ▸ hk), mem_union_left B hk⟩)
      (Real.smoothTransition.zero_of_nonpos (by linarith))
  · obtain ⟨hj, hj1⟩ := mem_erase.1 hj
    have h1 := h j ((mem_union.1 hj1).resolve_left fun h2 => hj' (mem_erase.2 ⟨hj, h2⟩)) i hi
    exact Real.smoothTransition.one_of_one_le (by linarith)

theorem crowding_singleton : crowding {i} τ = 0 := by simp [crowding]

/-- Otherwise the last piece comes later than the others, and it gives the last time. -/
theorem exists_lastTime_eq (h : crowding A τ ≠ 1) : ∃ i ∈ A, lastTime A τ = τ i := by
  obtain ⟨i, hi, h1⟩ := exists_ne_zero_of_sum_ne_zero fun h1 => h (by rw [crowding, h1, sub_zero])
  refine ⟨i, hi, ?_⟩
  rw [← lastTime_singleton (τ := τ), ← insert_erase hi, insert_eq]
  refine lastTime_union (singleton_nonempty i) fun j hj => ⟨i, mem_singleton_self i, ?_⟩
  by_contra h2
  exact h1 (prod_eq_zero hj (Real.smoothTransition.zero_of_nonpos (by linarith)))

/-! ### Functions that are switched on -/

/-- **A function which is switched on after the last piece** in `A`, at the time `t` after the end
of this piece. -/
def onset (A : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) : ℝ :=
  if A = ∅ then 1 else
    crowding A τ * Real.smoothTransition (4 * t - 1) + (1 - crowding A τ) * endCutoff t

theorem contDiff_onset : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × ℝ => onset A z.1 z.2 := by
  unfold onset
  split_ifs
  · exact contDiff_const
  have h : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × ℝ => crowding A z.1 :=
    contDiff_crowding.comp contDiff_fst
  exact (h.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub
    contDiff_const))).add ((contDiff_const.sub h).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))

theorem onset_congr (h : ∀ i ∈ A, τ' i = τ i + c) : onset A τ' t = onset A τ t := by
  rw [onset, onset, crowding_congr h]

theorem onset_empty : onset ∅ τ t = 1 := if_pos rfl

theorem onset_singleton : onset {i} τ t = endCutoff t := by
  rw [onset, if_neg (singleton_ne_empty i), crowding_singleton]
  ring

theorem onset_eq_zero (hA : A.Nonempty) (h : t ≤ 1 / 4) : onset A τ t = 0 := by
  rw [onset, if_neg hA.ne_empty, Real.smoothTransition.zero_of_nonpos (by linarith), endCutoff,
    Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero, add_zero]

theorem onset_eq_one (h : 1 ≤ t) : onset A τ t = 1 := by
  rw [onset, endCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one, add_sub_cancel, ite_self]

/-- Much earlier pieces do not count. -/
theorem onset_union (hA : A.Nonempty) (h : ∀ i ∈ B, ∀ j ∈ A, τ i + 2 ≤ τ j) :
    onset (A ∪ B) τ t = onset A τ t := by
  rw [onset, onset, if_neg (hA.mono subset_union_left).ne_empty, if_neg hA.ne_empty,
    crowding_union hA h]

/-- **A function which is switched on after the last piece** in `A`, during one unit of time. -/
def switch (A : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) : ℝ := onset A τ (t - lastTime A τ - 1)

theorem contDiff_switch : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × ℝ => switch A z.1 z.2 :=
  contDiff_onset.comp (contDiff_fst.prodMk
    ((contDiff_snd.sub (contDiff_lastTime.comp contDiff_fst)).sub contDiff_const))

theorem switch_congr (h : ∀ i ∈ A, τ' i = τ i + c) : switch A τ' (t + c) = switch A τ t := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rfl
  rw [switch, switch, onset_congr h, lastTime_eq_add hA h, add_sub_add_right_eq_sub]

theorem switch_empty : switch ∅ τ t = 1 := onset_empty

theorem switch_singleton : switch {i} τ t = endCutoff (t - τ i - 1) := by
  rw [switch, onset_singleton, lastTime_singleton]

/-- The function is zero until the last piece is over. -/
theorem switch_eq_zero (hi : i ∈ A) (h : t ≤ τ i + 1) : switch A τ t = 0 :=
  onset_eq_zero ⟨i, hi⟩ (by linarith [le_lastTime hi (τ := τ)])

/-- The function is one after one more unit of time. -/
theorem switch_eq_one (h : ∀ i ∈ A, τ i + 2 ≤ t) : switch A τ t = 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact switch_empty
  rw [switch]
  by_cases h1 : crowding A τ = 1
  · obtain ⟨i, hi, h2⟩ := exists_lastTime_le hA τ
    rw [onset, if_neg hA.ne_empty, h1,
      Real.smoothTransition.one_of_one_le (by linarith [h i hi])]
    ring
  · obtain ⟨i, hi, h2⟩ := exists_lastTime_eq h1
    exact onset_eq_one (by linarith [h i hi])

/-- **Much earlier pieces do not count.** -/
theorem switch_union (hA : A.Nonempty) (h : ∀ i ∈ B, ∀ j ∈ A, τ i + 2 ≤ τ j) :
    switch (A ∪ B) τ t = switch A τ t := by
  obtain ⟨k, hk⟩ := hA
  rw [switch, switch, onset_union ⟨k, hk⟩ h,
    lastTime_union ⟨k, hk⟩ fun i hi => ⟨k, hk, by linarith [h i hi k hk]⟩]

end FurtherProofs.SingularCube
