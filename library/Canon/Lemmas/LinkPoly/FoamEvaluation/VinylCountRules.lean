/-
The rules of the colouring count of closed positive webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylCount
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The rules of the colouring count

The number of colourings does not change under rotation and the exchange of distant letters, a
repeated letter doubles it, it satisfies the braid rule, a free strand multiplies it by `N` and a
single letter at the last strand by `N - 1`.
-/

namespace GlFoam

namespace Vinyl

variable {N k : ℕ}

/-- Multiplying by a letter adds the row and the row with two labels exchanged, if they differ. -/
theorem letterMatrix_mul_apply {a : ℕ} (h : a + 1 < k)
    (M : Matrix (Fin k → Fin N) (Fin k → Fin N) ℕ) (c d : Fin k → Fin N) :
    (letterMatrix N k a * M) c d = if c ⟨a, by omega⟩ = c ⟨a + 1, h⟩ then 0
      else M c d + M (c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩) d := by
  simp only [Matrix.mul_apply, letterMatrix, dif_pos h]
  split_ifs with he
  · simp
  · simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

/-- The empty word on `k` strands is counted `N ^ k` times. -/
theorem vinylCount_nil (N k : ℕ) : vinylCount N k [] = N ^ k := by
  simp [vinylCount, Matrix.trace_one]

/-- Rotating a word keeps the count. -/
theorem vinylCount_append_singleton (a : ℕ) (w : List ℕ) :
    vinylCount N k (w ++ [a]) = vinylCount N k (a :: w) := by
  simp [vinylCount, Matrix.trace_mul_comm (letterMatrix N k a)]

/-- The square of a letter is twice the letter. -/
theorem letterMatrix_mul_self {a : ℕ} (h : a + 1 < k) :
    letterMatrix N k a * letterMatrix N k a = 2 • letterMatrix N k a := by
  ext c d
  rw [letterMatrix_mul_apply h, Matrix.smul_apply]
  have hss : (c ∘ Equiv.swap (⟨a, by omega⟩ : Fin k) ⟨a + 1, h⟩) ∘
      Equiv.swap (⟨a, by omega⟩ : Fin k) ⟨a + 1, h⟩ = c := by
    funext x
    simp
  simp only [letterMatrix, dif_pos h, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hss, eq_comm (a := c ⟨a + 1, h⟩), smul_eq_mul]
  split_ifs <;> ring

/-- Two equal neighbours count twice. -/
theorem vinylCount_double {a : ℕ} (h : a + 1 < k) (w : List ℕ) :
    vinylCount N k (a :: a :: w) = 2 * vinylCount N k (a :: w) := by
  simp only [vinylCount, List.map_cons, List.prod_cons, ← mul_assoc, letterMatrix_mul_self h,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

/-- Distant letters commute. -/
theorem letterMatrix_comm {a b : ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) :
    letterMatrix N k a * letterMatrix N k b = letterMatrix N k b * letterMatrix N k a := by
  ext c d
  rw [letterMatrix_mul_apply ha, letterMatrix_mul_apply hb]
  simp only [letterMatrix, dif_pos ha, dif_pos hb, Function.comp_apply]
  set i : Fin k := ⟨a, by omega⟩ with hi
  set j : Fin k := ⟨a + 1, ha⟩ with hj
  set l : Fin k := ⟨b, by omega⟩ with hl
  set m : Fin k := ⟨b + 1, hb⟩ with hm
  have hne : i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m := by
    simp [hi, hj, hl, hm]
    omega
  obtain ⟨hil, him, hjl, hjm⟩ := hne
  simp only [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
    Equiv.swap_apply_of_ne_of_ne him.symm hjm.symm, Equiv.swap_apply_of_ne_of_ne hil him,
    Equiv.swap_apply_of_ne_of_ne hjl hjm]
  have hswap : (c ∘ Equiv.swap i j) ∘ Equiv.swap l m = (c ∘ Equiv.swap l m) ∘ Equiv.swap i j := by
    funext p
    simp only [Function.comp_apply]
    congr 1
    by_cases h₁ : p = i ∨ p = j
    · rcases h₁ with rfl | rfl <;>
        simp [Equiv.swap_apply_of_ne_of_ne, hil, him, hjl, hjm]
    by_cases h₂ : p = l ∨ p = m
    · rcases h₂ with rfl | rfl <;>
        simp [Equiv.swap_apply_of_ne_of_ne, hil.symm, him.symm, hjl.symm, hjm.symm]
    simp only [not_or] at h₁ h₂
    simp [Equiv.swap_apply_of_ne_of_ne, h₁, h₂]
  rw [hswap]
  split_ifs <;> ring

/-- Exchanging distant letters keeps the count. -/
theorem vinylCount_comm {a b : ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) (w : List ℕ) :
    vinylCount N k (a :: b :: w) = vinylCount N k (b :: a :: w) := by
  simp only [vinylCount, List.map_cons, List.prod_cons, ← mul_assoc,
    letterMatrix_comm ha hb hab]

/-- The braid rule for the matrices of the letters. -/
theorem letterMatrix_braid {a : ℕ} (h : a + 1 + 1 < k) :
    letterMatrix N k a * (letterMatrix N k (a + 1) * letterMatrix N k a) +
        letterMatrix N k (a + 1) =
      letterMatrix N k (a + 1) * (letterMatrix N k a * letterMatrix N k (a + 1)) +
        letterMatrix N k a := by
  have h' : a + 1 < k := by omega
  ext c d
  simp only [Matrix.add_apply, letterMatrix_mul_apply h, letterMatrix_mul_apply h', letterMatrix,
    dif_pos h, dif_pos h', Function.comp_apply]
  set i : Fin k := ⟨a, by omega⟩ with hi
  set j : Fin k := ⟨a + 1, h'⟩ with hj
  set l : Fin k := ⟨a + 1 + 1, h⟩ with hl
  have hne : i ≠ j ∧ j ≠ l ∧ i ≠ l := by
    simp [hi, hj, hl]
    omega
  obtain ⟨hij, hjl, hil⟩ := hne
  have hss : ∀ (f : Fin k → Fin N) (p q : Fin k), (f ∘ Equiv.swap p q) ∘ Equiv.swap p q = f :=
    fun f p q => by funext x; simp
  have hbraid : ((c ∘ Equiv.swap j l) ∘ Equiv.swap i j) ∘ Equiv.swap j l =
      ((c ∘ Equiv.swap i j) ∘ Equiv.swap j l) ∘ Equiv.swap i j := by
    funext p
    simp only [Function.comp_apply]
    congr 1
    by_cases h₁ : p = i
    · subst h₁
      simp [Equiv.swap_apply_of_ne_of_ne, hij, hil, hjl.symm, hil.symm]
    by_cases h₂ : p = j
    · subst h₂
      simp [Equiv.swap_apply_of_ne_of_ne, hij, hil, hjl.symm, hil.symm]
    by_cases h₃ : p = l
    · subst h₃
      simp [Equiv.swap_apply_of_ne_of_ne, hij, hil, hjl.symm, hil.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hil, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm, hbraid,
    hss]
  by_cases e₁ : c i = c j <;> by_cases e₂ : c j = c l <;> by_cases e₃ : c i = c l
  all_goals
    simp only [e₁, e₂, e₃, if_true, if_false, eq_comm (a := c l), eq_comm (a := c j),
      eq_self, add_zero, zero_add]
  all_goals ring1

/-- The braid rule for the count. -/
theorem vinylCount_braid {a : ℕ} (h : a + 1 + 1 < k) (w : List ℕ) :
    vinylCount N k (a :: (a + 1) :: a :: w) + vinylCount N k ((a + 1) :: w) =
      vinylCount N k ((a + 1) :: a :: (a + 1) :: w) + vinylCount N k (a :: w) := by
  simp only [vinylCount, List.map_cons, List.prod_cons, ← mul_assoc, ← Matrix.trace_add,
    ← add_mul]
  rw [mul_assoc (letterMatrix N k a), mul_assoc (letterMatrix N k (a + 1)), letterMatrix_braid h]

/-- Letters away from the last strand keep its label and act on the others. -/
theorem prod_letterMatrix_snoc :
    ∀ (w : List ℕ), (∀ x ∈ w, x + 1 < k) → ∀ (c d : Fin k → Fin N) (x y : Fin N),
      (w.map (letterMatrix N (k + 1))).prod (Fin.snoc c x) (Fin.snoc d y) =
        if x = y then (w.map (letterMatrix N k)).prod c d else 0
  | [], _, c, d, x, y => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Fin.snoc_inj]
    split_ifs <;> simp_all
  | a :: w, hw, c, d, x, y => by
    have ha := hw a (by simp)
    have ih := prod_letterMatrix_snoc w fun x hx => hw x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      letterMatrix_mul_apply (show a + 1 < k + 1 by omega), letterMatrix_mul_apply ha]
    have e₁ : (⟨a, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨a, by omega⟩ := rfl
    have e₂ : (⟨a + 1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨a + 1, ha⟩ := rfl
    have hsnoc : (Fin.snoc c x : Fin (k + 1) → Fin N) ∘
          Equiv.swap (Fin.castSucc ⟨a, by omega⟩) (Fin.castSucc ⟨a + 1, ha⟩) =
        Fin.snoc (c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) x := by
      funext p
      cases p using Fin.lastCases with
      | last =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm]
        simp
      | cast p =>
        rw [Function.comp_apply, (Fin.castSucc_injective k).swap_apply, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
        rfl
    simp only [e₁, e₂, Fin.snoc_castSucc, hsnoc, ih]
    split_ifs <;> simp

/-- The count on one more strand, summed over the label of the last strand. -/
theorem vinylCount_succ (w : List ℕ) :
    vinylCount N (k + 1) w = ∑ x : Fin N, ∑ c : Fin k → Fin N,
      (w.map (letterMatrix N (k + 1))).prod (Fin.snoc c x) (Fin.snoc c x) := by
  rw [vinylCount, Matrix.trace, ← (Fin.snocEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A free strand multiplies the count by `N`. -/
theorem vinylCount_addStrand (w : List ℕ) (hw : ∀ x ∈ w, x + 1 < k) :
    vinylCount N (k + 1) w = N * vinylCount N k w := by
  rw [vinylCount_succ]
  simp [prod_letterMatrix_snoc w hw, vinylCount, Matrix.trace]

/-- A single letter at the last strand multiplies the count by `N - 1`. -/
theorem vinylCount_markov (w : List ℕ) (hw : ∀ x ∈ w, x + 1 < k + 1) :
    vinylCount N (k + 2) (k :: w) = (N - 1) * vinylCount N (k + 1) w := by
  rw [vinylCount_succ]
  have e₁ : (⟨k, by omega⟩ : Fin (k + 2)) = Fin.castSucc (Fin.last k) := rfl
  have e₂ : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  have key : ∀ (x : Fin N) (c : Fin (k + 1) → Fin N),
      ((k :: w).map (letterMatrix N (k + 2))).prod (Fin.snoc c x) (Fin.snoc c x) =
        if c (Fin.last k) = x then 0 else (w.map (letterMatrix N (k + 1))).prod c c := by
    intro x c
    rw [List.map_cons, List.prod_cons, letterMatrix_mul_apply (show k + 1 < k + 2 by omega)]
    simp only [e₁, e₂, Fin.snoc_castSucc, Fin.snoc_last]
    split_ifs with hx
    · rfl
    rw [prod_letterMatrix_snoc w hw, if_pos rfl, add_eq_left]
    have hsnoc : (Fin.snoc c x : Fin (k + 2) → Fin N) ∘
          Equiv.swap (Fin.castSucc (Fin.last k)) (Fin.last (k + 1)) =
        Fin.snoc (Function.update c (Fin.last k) x) (c (Fin.last k)) := by
      funext p
      cases p using Fin.lastCases with
      | last => simp
      | cast p =>
        by_cases hp : p = Fin.last k
        · subst hp
          simp
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hp)
            (Fin.castSucc_ne_last _), Fin.snoc_castSucc, Fin.snoc_castSucc,
            Function.update_of_ne hp]
    rw [hsnoc, prod_letterMatrix_snoc w hw, if_neg hx]
  simp only [key]
  rw [Finset.sum_comm, vinylCount, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

end Vinyl

end GlFoam
