/-
The pure sphere braid Lie algebra with five strings in five generators.
-/
import Canon.Published2.SphereBraid.Relations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Five strings on the sphere

Of the generators of the pure sphere braid Lie algebra with five strings those of neighbouring
strings on a circle suffice.
-/

namespace Published2.SphereBraid

variable {L : Type*} [LieRing L] {n : ℕ}

/-- It suffices to look at pairs of strings in increasing order. -/
theorem isFamily_of_lt {X : Fin n → Fin n → L} (h1 : ∀ i, X i i = 0) (h2 : ∀ i j, X i j = X j i)
    (h3 : ∀ i, ∑ j, X i j = 0)
    (h4 : ∀ i j k l, i < j → k < l → i < k → j ≠ k → j ≠ l → ⁅X i j, X k l⁆ = 0) : IsFamily X := by
  have h5 : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → ⁅X i j, X k l⁆ = 0 := by
    intro i j k l hij hkl hik hil hjk hjl
    obtain h | h := lt_or_gt_of_ne hik
    · exact h4 i j k l hij hkl h hjk hjl
    · rw [← lie_skew, h4 k l i j hkl hij h hil.symm hjl.symm, neg_zero]
  have h6 : ∀ i j k l, i < j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → ⁅X i j, X k l⁆ = 0 := by
    intro i j k l hij hik hil hjk hjl
    obtain h | rfl | h := lt_trichotomy k l
    · exact h5 i j k l hij h hik hil hjk hjl
    · rw [h1, lie_zero]
    · rw [h2 k l]
      exact h5 i j l k hij h hil hik hjl hjk
  refine ⟨h1, h2, h3, fun i j k l hik hil hjk hjl => ?_⟩
  obtain h | rfl | h := lt_trichotomy i j
  · exact h6 i j k l h hik hil hjk hjl
  · rw [h1, zero_lie]
  · rw [h2 i j]
    exact h6 j i k l h hjk hjl hik hil

/-- The pairs of disjoint pairs of five strings. -/
theorem disjoint_pairs (i j k l : Fin 5) (hij : i < j) (hkl : k < l) (hik : i < k) (hjk : j ≠ k)
    (hjl : j ≠ l) : (i, j, k, l) ∈ ([(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 1, 3),
      (0, 2, 1, 4), (0, 2, 3, 4), (0, 3, 1, 2), (0, 3, 1, 4), (0, 3, 2, 4), (0, 4, 1, 2),
      (0, 4, 1, 3), (0, 4, 2, 3), (1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3)] :
        List (Fin 5 × Fin 5 × Fin 5 × Fin 5)) := by
  revert i j k l
  decide

/-- The family that five elements generate. -/
def ofCircle (a : Fin 5 → L) : Fin 5 → Fin 5 → L :=
  ![![0, a 0, a 3 - a 0 - a 1, a 1 - a 3 - a 4, a 4],
    ![a 0, 0, a 1, a 4 - a 1 - a 2, a 2 - a 4 - a 0],
    ![a 3 - a 0 - a 1, a 1, 0, a 2, a 0 - a 2 - a 3],
    ![a 1 - a 3 - a 4, a 4 - a 1 - a 2, a 2, 0, a 3],
    ![a 4, a 2 - a 4 - a 0, a 0 - a 2 - a 3, a 3, 0]]

theorem ofCircle_succ (a : Fin 5 → L) (i : Fin 5) : ofCircle a i (i + 1) = a i := by
  fin_cases i <;> rfl

theorem isFamily_ofCircle {a : Fin 5 → L} (h1 : ∀ i, ⁅a i, a (i + 2)⁆ = 0)
    (h2 : ∑ i, ⁅a i, a (i + 1)⁆ = 0) : IsFamily (ofCircle a) := by
  have c0 : ⁅a 0, a 2⁆ = 0 := h1 0
  have c1 : ⁅a 1, a 3⁆ = 0 := h1 1
  have c2 : ⁅a 2, a 4⁆ = 0 := h1 2
  have c3 : ⁅a 3, a 0⁆ = 0 := h1 3
  have c4 : ⁅a 4, a 1⁆ = 0 := h1 4
  have d0 : ⁅a 2, a 0⁆ = 0 := by rw [← lie_skew, c0, neg_zero]
  have d1 : ⁅a 3, a 1⁆ = 0 := by rw [← lie_skew, c1, neg_zero]
  have d2 : ⁅a 4, a 2⁆ = 0 := by rw [← lie_skew, c2, neg_zero]
  have d3 : ⁅a 0, a 3⁆ = 0 := by rw [← lie_skew, c3, neg_zero]
  have d4 : ⁅a 1, a 4⁆ = 0 := by rw [← lie_skew, c4, neg_zero]
  have r0 : ⁅a 1, a 0⁆ = -⁅a 0, a 1⁆ := (lie_skew _ _).symm
  have r1 : ⁅a 2, a 1⁆ = -⁅a 1, a 2⁆ := (lie_skew _ _).symm
  have r2 : ⁅a 3, a 2⁆ = -⁅a 2, a 3⁆ := (lie_skew _ _).symm
  have r3 : ⁅a 4, a 3⁆ = -⁅a 3, a 4⁆ := (lie_skew _ _).symm
  have r4 : ⁅a 0, a 4⁆ = -⁅a 4, a 0⁆ := (lie_skew _ _).symm
  have e : ⁅a 0, a 1⁆ + ⁅a 1, a 2⁆ + ⁅a 2, a 3⁆ + ⁅a 3, a 4⁆ + ⁅a 4, a 0⁆ = 0 := by
    rw [Fin.sum_univ_five] at h2
    exact h2
  have v01 : ofCircle a 0 1 = a 0 := rfl
  have v12 : ofCircle a 1 2 = a 1 := rfl
  have v23 : ofCircle a 2 3 = a 2 := rfl
  have v34 : ofCircle a 3 4 = a 3 := rfl
  have v04 : ofCircle a 0 4 = a 4 := rfl
  have v02 : ofCircle a 0 2 = a 3 - a 0 - a 1 := rfl
  have v13 : ofCircle a 1 3 = a 4 - a 1 - a 2 := rfl
  have v24 : ofCircle a 2 4 = a 0 - a 2 - a 3 := rfl
  have v03 : ofCircle a 0 3 = a 1 - a 3 - a 4 := rfl
  have v14 : ofCircle a 1 4 = a 2 - a 4 - a 0 := rfl
  refine isFamily_of_lt (fun i => ?_) (fun i j => ?_) (fun i => ?_)
    fun i j k l hij hkl hik hjk hjl => ?_
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · rw [Fin.sum_univ_five]
    fin_cases i
    · show 0 + a 0 + (a 3 - a 0 - a 1) + (a 1 - a 3 - a 4) + a 4 = 0
      abel
    · show a 0 + 0 + a 1 + (a 4 - a 1 - a 2) + (a 2 - a 4 - a 0) = 0
      abel
    · show a 3 - a 0 - a 1 + a 1 + 0 + a 2 + (a 0 - a 2 - a 3) = 0
      abel
    · show a 1 - a 3 - a 4 + (a 4 - a 1 - a 2) + a 2 + 0 + a 3 = 0
      abel
    · show a 4 + (a 2 - a 4 - a 0) + (a 0 - a 2 - a 3) + a 3 + 0 = 0
      abel
  · have := disjoint_pairs i j k l hij hkl hik hjk hjl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    have f : ∀ x : L, x = ⁅a 0, a 1⁆ + ⁅a 1, a 2⁆ + ⁅a 2, a 3⁆ + ⁅a 3, a 4⁆ + ⁅a 4, a 0⁆ ∨
        x = -(⁅a 0, a 1⁆ + ⁅a 1, a 2⁆ + ⁅a 2, a 3⁆ + ⁅a 3, a 4⁆ + ⁅a 4, a 0⁆) → x = 0 := by
      rintro x (h | h) <;> rw [h, e]
      rw [neg_zero]
    rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [v01, v12, v23, v34, v04, v02, v13, v24, v03, v14, lie_sub, sub_lie, lie_self, c0, c1,
      c3, c4, d0, d1, d2, d3, d4, r0, r2, r3, r4, sub_zero] <;>
    first
    | exact f _ (.inl (by abel1))
    | exact f _ (.inr (by abel1))

/-- If no element has order two, the generators of neighbouring strings determine a family. -/
theorem diagonals (hL : ∀ x : L, 2 • x = 0 → x = 0) {X : Fin 5 → Fin 5 → L} (h : IsFamily X) :
    X 0 2 = X 3 4 - X 0 1 - X 1 2 ∧ X 1 3 = X 0 4 - X 1 2 - X 2 3 ∧ X 2 4 = X 0 1 - X 2 3 - X 3 4 ∧
      X 0 3 = X 1 2 - X 3 4 - X 0 4 ∧ X 1 4 = X 2 3 - X 0 4 - X 0 1 := by
  have s0 := h.sum_eq_zero 0
  have s1 := h.sum_eq_zero 1
  have s2 := h.sum_eq_zero 2
  have s3 := h.sum_eq_zero 3
  have s4 := h.sum_eq_zero 4
  simp only [Fin.sum_univ_five, h.self, h.symm 1 0, h.symm 2 0, h.symm 3 0, h.symm 4 0, h.symm 2 1,
    h.symm 3 1, h.symm 4 1, h.symm 3 2, h.symm 4 2, h.symm 4 3] at s0 s1 s2 s3 s4
  have key : ∀ x y u v w s t : L, u = 0 → v = 0 → w = 0 → s = 0 → t = 0 →
      2 • (x - y) = u + v + w - s - t → x = y := by
    rintro x y _ _ _ _ _ rfl rfl rfl rfl rfl h
    exact sub_eq_zero.mp (hL _ (h.trans (by abel)))
  exact ⟨key _ _ _ _ _ _ _ s0 s1 s2 s3 s4 (by abel), key _ _ _ _ _ _ _ s1 s2 s3 s4 s0 (by abel),
    key _ _ _ _ _ _ _ s2 s3 s4 s0 s1 (by abel), key _ _ _ _ _ _ _ s3 s4 s0 s1 s2 (by abel),
    key _ _ _ _ _ _ _ s4 s0 s1 s2 s3 (by abel)⟩

/-- If no element has order two, a family is the one that the generators of neighbouring strings
generate. -/
theorem eq_ofCircle (hL : ∀ x : L, 2 • x = 0 → x = 0) {X : Fin 5 → Fin 5 → L} (h : IsFamily X)
    {a : Fin 5 → L} (ha : ∀ i, X i (i + 1) = a i) : X = ofCircle a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := diagonals hL h
  have a0 : X 0 1 = a 0 := ha 0
  have a1 : X 1 2 = a 1 := ha 1
  have a2 : X 2 3 = a 2 := ha 2
  have a3 : X 3 4 = a 3 := ha 3
  have a4 : X 0 4 = a 4 := (h.symm 0 4).trans (ha 4)
  rw [a0, a1, a3] at h1
  rw [a1, a2, a4] at h2
  rw [a0, a2, a3] at h3
  rw [a1, a3, a4] at h4
  rw [a0, a2, a4] at h5
  funext i j
  fin_cases i <;> fin_cases j
  exacts [h.self 0, a0, h1, h4, a4, (h.symm 1 0).trans a0, h.self 1, a1, h2, h5,
    (h.symm 2 0).trans h1, (h.symm 2 1).trans a1, h.self 2, a2, h3, (h.symm 3 0).trans h4,
    (h.symm 3 1).trans h2, (h.symm 3 2).trans a2, h.self 3, a3, (h.symm 4 0).trans a4,
    (h.symm 4 1).trans h5, (h.symm 4 2).trans h3, (h.symm 4 3).trans a3, h.self 4]

/-- The relations between the generators of neighbouring strings on a circle. -/
theorem relations_of_circle {a : Fin 5 → L} (h : IsFamily (ofCircle a)) :
    (∀ i, ⁅a i, a (i + 2)⁆ = 0) ∧ ∑ i, ⁅a i, a (i + 1)⁆ = 0 := by
  have h1 : ∀ i, ⁅a i, a (i + 2)⁆ = 0 := by
    intro i
    rw [← ofCircle_succ a i, ← ofCircle_succ a (i + 2)]
    exact h.lie_eq_zero _ _ _ _ (by revert i; decide) (by revert i; decide) (by revert i; decide)
      (by revert i; decide)
  refine ⟨h1, ?_⟩
  have h2 : ⁅a 3 - a 0 - a 1, a 4 - a 1 - a 2⁆ = 0 :=
    h.lie_eq_zero 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have c0 : ⁅a 0, a 2⁆ = 0 := h1 0
  have d1 : ⁅a 3, a 1⁆ = 0 := by rw [← lie_skew, show ⁅a 1, a 3⁆ = 0 from h1 1, neg_zero]
  have d4 : ⁅a 1, a 4⁆ = 0 := by rw [← lie_skew, show ⁅a 4, a 1⁆ = 0 from h1 4, neg_zero]
  have r2 : ⁅a 3, a 2⁆ = -⁅a 2, a 3⁆ := (lie_skew _ _).symm
  have r4 : ⁅a 0, a 4⁆ = -⁅a 4, a 0⁆ := (lie_skew _ _).symm
  simp only [lie_sub, sub_lie, lie_self, c0, d1, d4, r2, r4] at h2
  rw [Fin.sum_univ_five, ← h2]
  show ⁅a 0, a 1⁆ + ⁅a 1, a 2⁆ + ⁅a 2, a 3⁆ + ⁅a 3, a 4⁆ + ⁅a 4, a 0⁆ = _
  abel

/-- If no element has order two, the families for five strings correspond to the five elements for
which those that are two apart on the circle commute and for which the brackets of neighbours add up
to zero. -/
theorem existsUnique_isFamily_iff (hL : ∀ x : L, 2 • x = 0 → x = 0) (a : Fin 5 → L) :
    (∃! X : Fin 5 → Fin 5 → L, IsFamily X ∧ ∀ i, X i (i + 1) = a i) ↔
      (∀ i, ⁅a i, a (i + 2)⁆ = 0) ∧ ∑ i, ⁅a i, a (i + 1)⁆ = 0 := by
  constructor
  · rintro ⟨X, ⟨h, ha⟩, -⟩
    rw [eq_ofCircle hL h ha] at h
    exact relations_of_circle h
  · rintro ⟨h1, h2⟩
    exact ⟨ofCircle a, ⟨isFamily_ofCircle h1 h2, ofCircle_succ a⟩,
      fun X h => eq_ofCircle hL h.1 h.2⟩

end Published2.SphereBraid
