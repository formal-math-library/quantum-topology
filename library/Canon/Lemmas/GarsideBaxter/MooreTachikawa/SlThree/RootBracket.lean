/-
The coordinates of the root cell of the trinion of SL₃ and their brackets.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellBracket

/-!
# The root cell of the trinion of `SL₃`

On the cell where the entry `t` of the third moment at `(0, 2)` is invertible there are twenty-two
coordinates: `t`, the entries `(0, 1)` and `(1, 2)` of the third moment, the difference `h` of
its entries at `(0, 0)` and `(2, 2)`, the slice `a` of the tensor at the index `0` of the third
leg and the slice `b` of the cotensor at the index `2`.  Their brackets form a matrix that is
invertible with `t`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.RootVar`, `rootCoord`: the coordinates of the cell.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_sum_mul_rootBracket`: a covector killed by
  these brackets is zero where `t` is invertible.
-/

noncomputable section

open MvPolynomial Function

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The coordinates of the root cell. -/
inductive RootVar
  /-- The entry of the third moment at `(0, 2)`. -/
  | t
  /-- The entry of the third moment at `(0, 1)`. -/
  | m
  /-- The entry of the third moment at `(1, 2)`. -/
  | n
  /-- The difference of the entries of the third moment at `(0, 0)` and `(2, 2)`. -/
  | h
  /-- An entry of the slice of the tensor. -/
  | a (i j : Fin 3)
  /-- An entry of the slice of the cotensor. -/
  | b (i j : Fin 3)
  deriving DecidableEq, Fintype

/-- A coordinate of the root cell, as a combination of two coordinates. -/
def rootTerm : RootVar → Var × Var × ℂ
  | .t => (.moment 2 0 2, .moment 2 0 2, 0)
  | .m => (.moment 2 0 1, .moment 2 0 1, 0)
  | .n => (.moment 2 1 2, .moment 2 1 2, 0)
  | .h => (.moment 2 0 0, .moment 2 2 2, -1)
  | .a i j => (.tensor ![i, j, 0], .tensor ![i, j, 0], 0)
  | .b i j => (.cotensor ![i, j, 2], .cotensor ![i, j, 2], 0)

/-- A coordinate of the root cell. -/
def rootCoord (k : RootVar) : VarPolynomial :=
  X (rootTerm k).1 + (rootTerm k).2.2 • X (rootTerm k).2.1

/-- The bracket of two coordinates of the root cell. -/
def rootBracket (k k' : RootVar) : VarPolynomial :=
  bracketTable (rootTerm k).1 (rootTerm k').1 +
    (rootTerm k').2.2 • bracketTable (rootTerm k).1 (rootTerm k').2.1 +
    (rootTerm k).2.2 • (bracketTable (rootTerm k).2.1 (rootTerm k').1 +
      (rootTerm k').2.2 • bracketTable (rootTerm k).2.1 (rootTerm k').2.1)

/-- The coordinate that is paired with a given one. -/
def rootPartner : RootVar → RootVar
  | .t => .h
  | .h => .t
  | .m => .n
  | .n => .m
  | .a i j => .b i j
  | .b i j => .a i j

/-- The brackets of a coordinate with all coordinates but `h` and its partner vanish. -/
theorem rootBracket_eq_zero {k k' : RootVar} (hk : k ≠ .h) (hk' : k' ≠ .h)
    (h : k' ≠ rootPartner k) : rootBracket k k' = 0 := by
  have hT : ∀ {i j i' j' : Fin 3} w, legSign ![i, j, 0] ![i', j', 0] w = 0 :=
    fun {i j i' j'} w ↦ legSign_eq_zero w (l := 2) rfl
  have hC : ∀ {i j i' j' : Fin 3} w, legSign ![i, j, 2] ![i', j', 2] w = 0 :=
    fun {i j i' j'} w ↦ legSign_eq_zero w (l := 2) rfl
  have hTC : ∀ {i j i' j' : Fin 3}, (i, j) ≠ (i', j') → ∀ l : Fin 3,
      update ![i, j, 0] l 0 ≠ update ![i', j', 2] l (0 : Fin 3) := by
    intro i j i' j' hne l e
    fin_cases l
    · simpa using congrFun e 2
    · simpa using congrFun e 2
    · exact hne (Prod.ext (by simpa using congrFun e 0) (by simpa using congrFun e 1))
  cases k <;> cases k' <;> simp only [rootPartner, ne_eq, not_true_eq_false, RootVar.a.injEq,
    RootVar.b.injEq] at hk hk' h <;>
    simp only [rootBracket, rootTerm, zero_smul, add_zero, bracketTable, hT, hC,
      Finset.sum_const_zero, neg_zero, smul_zero]
  all_goals first
    | (simp (config := { decide := true })
       done)
    | (simp only [neg_eq_zero]
       exact Finset.sum_eq_zero fun l _ ↦ if_neg (hTC (fun e ↦ h (by simp_all)) l))
    | exact Finset.sum_eq_zero fun l _ ↦ if_neg (hTC (fun e ↦ h (by simp_all)) l)

/-- The brackets of the coordinates with their partners. -/
theorem rootBracket_partner (k : RootVar) :
    ∃ c : ℂ, c ≠ 0 ∧ rootBracket k (rootPartner k) = c • X (.moment 2 0 2) := by
  have hsum : ∀ i j : Fin 3, (∑ l : Fin 3,
      if update ![i, j, (0 : Fin 3)] l 0 = update ![i, j, (2 : Fin 3)] l 0
      then momentEntry l (![i, j, (0 : Fin 3)] l) (![i, j, (2 : Fin 3)] l) else 0) =
        X (.moment 2 0 2) := by
    intro i j
    rw [Fintype.sum_eq_single 2 fun l hl ↦ if_neg fun e ↦ ?_]
    · rw [if_pos (by ext1 l; fin_cases l <;> simp)]
      simp [momentEntry]
    · have h2 := congrFun e 2
      fin_cases l
      · simp at h2
      · simp at h2
      · exact hl rfl
  cases k with
  | t => exact ⟨2, two_ne_zero, by simp [rootBracket, rootPartner, rootTerm, bracketTable]; module⟩
  | h => exact ⟨-2, by norm_num, by simp [rootBracket, rootPartner, rootTerm, bracketTable]; module⟩
  | m => exact ⟨-1, by norm_num, by simp [rootBracket, rootPartner, rootTerm, bracketTable]⟩
  | n => exact ⟨1, one_ne_zero, by simp [rootBracket, rootPartner, rootTerm, bracketTable]⟩
  | a i j =>
    refine ⟨-1, by norm_num, ?_⟩
    simp only [rootBracket, rootPartner, rootTerm, zero_smul, add_zero, bracketTable, hsum,
      neg_one_smul]
  | b i j =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp only [rootBracket, rootPartner, rootTerm, zero_smul, add_zero, bracketTable, hsum,
      one_smul]

variable {B : Type*} [CommRing B] [Algebra ℂ B] (φ : VarPolynomial →ₐ[ℂ] B)

/-- A covector on the root cell killed by the brackets with all its coordinates is zero where `t`
is invertible. -/
theorem eq_zero_of_sum_mul_rootBracket (ht : IsUnit (φ (X (.moment 2 0 2)))) {c : RootVar → B}
    (hc : ∀ k, ∑ i, c i * φ (rootBracket k i) = 0) : c = 0 := by
  classical
  have key : ∀ k, (∀ i, i ≠ rootPartner k → c i * φ (rootBracket k i) = 0) →
      c (rootPartner k) = 0 := fun k h' ↦ by
    obtain ⟨a, ha, h⟩ := rootBracket_partner k
    have := hc k
    rw [Finset.sum_eq_single (rootPartner k) (fun i _ hi ↦ h' i hi) (by simp), h, map_smul,
      mul_smul_comm] at this
    exact ht.mul_left_eq_zero.1 ((smul_eq_zero_iff_right ha).1 this)
  have hh : c .h = 0 := key .t fun i hi ↦ by
    rw [rootBracket_eq_zero (by simp) (by simpa [rootPartner] using hi) hi, map_zero, mul_zero]
  have h0 : ∀ k, k ≠ .h → c (rootPartner k) = 0 := fun k hk ↦ key k fun i hi ↦ by
    rcases eq_or_ne i .h with rfl | hi'
    · rw [hh, zero_mul]
    · rw [rootBracket_eq_zero hk hi' hi, map_zero, mul_zero]
  have hk : ∀ i, i ≠ .t → c i = 0 := fun i hi ↦ by
    rcases eq_or_ne i .h with rfl | hi'
    · exact hh
    · cases i with
      | t => exact absurd rfl hi
      | h => exact absurd rfl hi'
      | m => exact h0 .n (by simp)
      | n => exact h0 .m (by simp)
      | a i j => exact h0 (.b i j) (by simp)
      | b i j => exact h0 (.a i j) (by simp)
  funext i
  rcases eq_or_ne i .t with rfl | hi
  · exact key .h fun i hi ↦ by rw [hk i hi, zero_mul]
  · exact hk i hi

end GarsideBaxter.MooreTachikawa.SlThree
