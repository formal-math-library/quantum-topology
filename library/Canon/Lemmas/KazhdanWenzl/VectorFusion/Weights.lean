/-
The weights of an alcove of an orthogonal Lie algebra and the steps between them.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Labelling
import Mathlib.Tactic

/-!
# Steps between weights

* `TubaWenzl.VectorStep x y`: the weight `y` is `x ± ε i` for some `i`.
* `TubaWenzl.weightsB_reach`, `TubaWenzl.weightsD_reach`: every weight of the alcove is reached from
  `0` by steps in the alcove.
-/

namespace TubaWenzl

variable {n : ℕ}

/-- The weights `x` and `y` differ by a weight `± ε i`. -/
def VectorStep (x y : Fin n → ℤ) : Prop := ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1

/-- The two ends of a step are different. -/
theorem VectorStep.ne {x y : Fin n → ℤ} (h : VectorStep x y) : y ≠ x := by
  obtain ⟨i, rfl | rfl⟩ := h
  · simp
  · simp

/-- A set of weights in which every weight but `0` has a smaller neighbour is reached from `0`. -/
theorem reach_of_descent {S : Set (Fin n → ℤ)}
    (h : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, VectorStep y x ∧ ∑ i, |y i| < ∑ i, |x i|) {x : Fin n → ℤ}
    (hx : x ∈ S) : Relation.ReflTransGen (fun x y => y ∈ S ∧ VectorStep x y) 0 x := by
  induction hN : (∑ i, |x i|).toNat using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hx0 : x = 0
    · rw [hx0]
    · obtain ⟨y, hy, hs, hlt⟩ := h x hx hx0
      have : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      exact (ih _ (by omega) hy rfl).tail ⟨hx, hs⟩

/-- The last coordinate of a nonzero vector that is not zero. -/
theorem exists_last_ne_zero {x : Fin n → ℤ} (hx : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ∀ j, i < j → x j = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨m, hm, h⟩ := (Finset.univ.filter fun i => x i ≠ 0).exists_max_image id
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨m, (Finset.mem_filter.1 hm).2, fun j hj => by_contra fun h0 => ?_⟩
  exact absurd (h j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)) (not_le.2 hj)

/-- A vector with one coordinate closer to zero has a smaller sum of absolute values. -/
theorem sum_abs_lt {x y : Fin n → ℤ} (i : Fin n) (hi : |y i| < |x i|)
    (h : ∀ j, j ≠ i → y j = x j) : ∑ j, |y j| < ∑ j, |x j| :=
  Finset.sum_lt_sum (fun j _ => by
    by_cases hj : j = i
    · exact hj ▸ hi.le
    · rw [h j hj]) ⟨i, Finset.mem_univ _, hi⟩

/-- The weights of the alcove of type `B` are reached from `0`. -/
theorem weightsB_reach {two : Bool} {M : ℕ} {x : Fin n → ℤ} (hx : x ∈ weightsB n two M) :
    Relation.ReflTransGen (fun x y => y ∈ weightsB n two M ∧ VectorStep x y) 0 x := by
  refine reach_of_descent (fun x hx hx0 => ?_) hx
  obtain ⟨i, hi, hlast⟩ := exists_last_ne_zero hx0
  have hpos : 0 < x i := lt_of_le_of_ne (hx.1 i i le_rfl).1 hi.symm
  have hval (j : Fin n) : (x - Pi.single i 1 : Fin n → ℤ) j = if j = i then x i - 1 else x j := by
    split_ifs with h
    · subst h
      simp
    · simp [h]
  refine ⟨x - Pi.single i 1, ⟨fun a b hab => ?_, fun a b ha => ?_⟩, ⟨i, .inl (by simp)⟩,
    sum_abs_lt i ?_ fun j hj => by rw [hval, if_neg hj]⟩
  · have h1 := hx.1 a b hab
    rw [hval, hval]
    by_cases hb : b = i
    · by_cases ha : a = i
      · rw [if_pos hb, if_pos ha]
        omega
      · rw [if_pos hb, if_neg ha]
        subst hb
        omega
    · by_cases ha : a = i
      · have := hlast b (ha ▸ lt_of_le_of_ne hab fun h => hb (h ▸ ha))
        rw [if_neg hb, if_pos ha]
        omega
      · rw [if_neg hb, if_neg ha]
        exact h1
  · have h1 := hx.2 a b ha
    have hle (j : Fin n) : (x - Pi.single i 1 : Fin n → ℤ) j ≤ x j := by
      rw [hval]
      split_ifs with h
      · subst h
        omega
      · exact le_rfl
    exact ⟨fun h h' => (add_le_add (hle a) (hle b)).trans (h1.1 h h'), (hle a).trans h1.2⟩
  · rw [hval, if_pos rfl, abs_of_nonneg (by omega), abs_of_pos hpos]
    omega

/-- The weights of the alcove of type `D` are reached from `0`. -/
theorem weightsD_reach (hn : 3 ≤ n) {M : ℕ} {x : Fin n → ℤ} (hx : x ∈ weightsD n M) :
    Relation.ReflTransGen (fun x y => y ∈ weightsD n M ∧ VectorStep x y) 0 x := by
  refine reach_of_descent (fun x hx hx0 => ?_) hx
  obtain ⟨i, hi, hlast⟩ := exists_last_ne_zero hx0
  -- only the last coordinate may be negative
  have hpos (b : Fin n) (hb : i < b) : 0 < x i :=
    lt_of_le_of_ne ((abs_nonneg _).trans (hx.1 i b hb)) hi.symm
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℤ, |x i - s| < |x i| ∧ (s = 1 ∨ s = -1 ∧ x i < 0) := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨-1, ?_, .inr ⟨rfl, h⟩⟩
      rw [abs_of_nonpos (by omega), abs_of_neg h]
      omega
    · refine ⟨1, ?_, .inl rfl⟩
      rw [abs_of_nonneg (by omega), abs_of_pos h]
      omega
  have hval (j : Fin n) : (x - Pi.single i s : Fin n → ℤ) j = if j = i then x i - s else x j := by
    split_ifs with h
    · subst h
      simp
    · simp [h]
  refine ⟨x - Pi.single i s, ⟨fun a b hab => ?_, fun a b ha hb => ?_⟩, ⟨i, ?_⟩,
    sum_abs_lt i (by rw [hval, if_pos rfl]; exact hs) fun j hj => by rw [hval, if_neg hj]⟩
  · have h1 := hx.1 a b hab
    rw [hval, hval]
    by_cases hb : b = i
    · rw [if_pos hb, if_neg (hb ▸ hab.ne)]
      subst hb
      exact hs.le.trans h1
    · by_cases ha : a = i
      · subst ha
        have := hpos b hab
        rw [if_neg hb, if_pos rfl, hlast b hab, abs_zero]
        omega
      · rw [if_neg hb, if_neg ha]
        exact h1
  · have h1 := hx.2 a b ha hb
    by_cases h2 : (i : ℕ) ≤ 1
    · have := hpos ⟨2, by omega⟩ (Fin.lt_def.2 (by simp only; omega))
      have hle (j : Fin n) : (x - Pi.single i s : Fin n → ℤ) j ≤ x j := by
        rw [hval]
        split_ifs with h
        · subst h
          omega
        · exact le_rfl
      exact (add_le_add (hle a) (hle b)).trans h1
    · rw [hval, hval, if_neg fun h => h2 (by rw [← h]; omega),
        if_neg fun h => h2 (by rw [← h]; omega)]
      exact h1
  · rcases hs1 with rfl | ⟨rfl, -⟩
    · exact .inl (by simp)
    · exact .inr (by simp [Pi.single_neg])

/-- The weights of `𝔰𝔬₃`. -/
theorem weightsB_one (two : Bool) (M : ℕ) :
    weightsB 1 two M = {x : Fin 1 → ℤ | 0 ≤ x 0 ∧ x 0 ≤ (M : ℤ)} := by
  ext x
  refine ⟨fun h => ⟨(h.1 0 0 le_rfl).1, (h.2 0 0 rfl).2⟩, fun h => ⟨fun i j _ => ?_,
    fun i j _ => ⟨fun _ hj => absurd hj (by omega), ?_⟩⟩⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ⟨h.1, le_rfl⟩
  · rw [Subsingleton.elim i 0]
    exact h.2

end TubaWenzl
