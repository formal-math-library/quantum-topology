/-
The idempotent of a divided power splits through a merge.
-/
import Canon.Lemmas.FoamCategories.Invariance.LoopNilHecke
import Canon.Lemmas.KLR.NilHeckeBothEnds
import Canon.Lemmas.KLR.NilHeckeDrag
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Endomorphism

/-!
# The longest word of a nilHecke ring through a merge

Let the nilHecke ring on `n + 1` strands act on an object `T` and let `M : T ⟶ P` be killed by all
crossings and have a section. If `M` factors through an object `Q` whose identity is a combination
of the powers `j ≤ n` of the first dot before it, and the longest word of the last `n` strands
factors through `Q` as well, then the longest word of all strands factors through `M`. Hence the
idempotent of the divided power is `M` followed by a left inverse of `M`.

* `FoamCat.nilLong_succ_eq_after_mul`: the longest word with the first strand moved last.
* `FoamCat.comp_merge_eq_self`: the idempotent fixes the merge.
* `FoamCat.exists_nilLong_eq_merge_comp`: the inductive step.
-/

universe v u

open CategoryTheory

namespace FoamCat

open KLRAlgebra

section Ring

variable {A : Type*} [Ring A] {X U : ℕ → A} {N : ℕ}

/-- The longest word is that of the strands after the first times the word that moves the first
strand last. -/
theorem nilLong_succ_eq_after_mul (h : IsNilHecke X U N) {m : ℕ} (hm : m + 1 ≤ N) :
    nilLong U (m + 1) = nilLong (fun a => U (a + 1)) m * nilCycUp U m := by
  rw [h.nilLong_succ_eq_nilCycUp_mul hm]
  exact semiconjBy_nilLong fun a ha => by rw [SemiconjBy, h.nilCycUp_mul_cross ha (by omega)]

end Ring

variable {C : Type u} [Category.{v} C] [Preadditive C] {T Q P : C} {X U : ℕ → End T} {n : ℕ}
  {M : T ⟶ P} {N : P ⟶ T}

/-- A morphism killed by the crossings, followed by a section, is killed by them in the ring. -/
theorem mul_cross_eq_zero {a : ℕ} (hU : U a ≫ M = 0) : (End.of (M ≫ N)) * U a = 0 := by
  change U a ≫ M ≫ N = 0
  rw [reassoc_of% hU, Limits.zero_comp]

/-- A morphism killed by the crossings that has a section is fixed by the idempotent of the
longest word followed by the staircase. -/
theorem comp_merge_eq_self (h : IsNilHecke X U n) (hN : N ≫ M = 𝟙 P)
    (hU : ∀ a, a + 1 < n → U a ≫ M = 0) :
    (nilLong U n : End T) ≫ (nilStair X n : End T) ≫ M = M := by
  have e := h.mul_nilStair_mul_nilLong le_rfl (End.of (M ≫ N))
    fun a ha => mul_cross_eq_zero (hU a ha)
  replace e := congrArg (· ≫ M) (show (nilLong U n : End T) ≫ (nilStair X n : End T) ≫ M ≫
      N = M ≫ N from e)
  simpa only [Category.assoc, hN, Category.comp_id] using e

omit [Preadditive C] in
/-- Powers of an intertwined endomorphism intertwine. -/
theorem pow_comp_comm {x : End T} {d : End Q} {w : T ⟶ Q} (h : x ≫ w = w ≫ d) :
    ∀ j : ℕ, (x ^ j : End T) ≫ w = w ≫ (d ^ j : End Q)
  | 0 => by
    rw [pow_zero, pow_zero]
    exact (Category.id_comp w).trans (Category.comp_id w).symm
  | j + 1 => by
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, pow_comp_comm h j,
      reassoc_of% h]

/-- **The inductive step.** The longest word of all strands factors through the merge. -/
theorem exists_nilLong_eq_merge_comp (h : IsNilHecke X U (n + 1)) (hN : N ≫ M = 𝟙 P)
    (hU : ∀ a, a < n → U a ≫ M = 0) {w : T ⟶ Q} {m : Q ⟶ P} (hM : w ≫ m = M)
    {d : End Q} (hd : X 0 ≫ w = w ≫ d) {Z : ℕ → (P ⟶ Q)}
    (hQ : 𝟙 Q = ∑ j ∈ Finset.range (n + 1), (d ^ j : End Q) ≫ m ≫ Z j)
    {y : Q ⟶ T} (hy : (nilLong (fun a => U (a + 1)) n : End T) = w ≫ y) :
    ∃ S : P ⟶ T, (nilLong U (n + 1) : End T) = M ≫ S := by
  have hs := h.shift 1 (m := n) (by omega)
  simp only [Nat.add_comm 1] at hs
  let L' : End T := nilLong (fun a => U (a + 1)) n
  let D' : End T := nilStair (fun a => X (a + 1)) n
  have hlong : (nilLong U (n + 1) : End T) ≫ D' ≫ L' = (nilLong U (n + 1) : End T) :=
    hs.nilLong_mul_nilStair_mul _ fun a ha => h.cross_mul_nilLong (by omega) le_rfl
  have hvan : ∀ j ∈ Finset.range (n + 1),
      (nilLong U (n + 1) : End T) ≫ D' ≫ (X 0 ^ j : End T) ≫ M = if j = n then M else 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    let P' : End T := End.of (M ≫ N)
    have hkill : ∀ a, a + 1 < n → P' * X 0 ^ j * U (a + 1) = 0 := fun a ha => by
      have hc : Commute (U (a + 1)) (X 0) :=
        h.cross_dot (a + 1) 0 (by omega) (by omega) (by omega) (by omega)
      rw [mul_assoc, ← (hc.pow_right j).eq, ← mul_assoc, mul_cross_eq_zero (hU _ (by omega)),
        zero_mul]
    have e : P' * X 0 ^ j * D' * nilLong U (n + 1) = if j = n then P' else 0 := by
      rw [nilLong_succ_eq_after_mul h le_rfl, ← mul_assoc,
        hs.mul_nilStair_mul_nilLong le_rfl _ hkill,
        h.mul_dot_pow_mul_nilCycUp (by omega) P' (fun a ha => mul_cross_eq_zero (hU a ha))
          (by omega)]
    replace e : (nilLong U (n + 1) : End T) ≫ D' ≫ (X 0 ^ j : End T) ≫ M ≫ N =
        if j = n then M ≫ N else 0 := by
      exact e
    split_ifs at e ⊢
    all_goals simpa only [Category.assoc, hN, Category.comp_id, Limits.zero_comp] using
      congrArg (· ≫ M) e
  refine ⟨∑ j ∈ Finset.range (n + 1), if j = n then Z j ≫ y else 0, ?_⟩
  rw [Preadditive.comp_sum, ← hlong, show L' = w ≫ y from hy]
  conv_lhs => rw [← Category.id_comp y, hQ, Preadditive.sum_comp]
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e := hvan j hj
  rw [← hM, reassoc_of% pow_comp_comm hd j] at e
  simp only [Category.assoc]
  rw [reassoc_of% e, hM]
  split_ifs <;> simp

/-- If the longest word factors through a merge with a section, both idempotents that it gives
with the staircase split through the merge. -/
theorem merge_splits (h : IsNilHecke X U n) (hN : N ≫ M = 𝟙 P)
    (hU : ∀ a, a + 1 < n → U a ≫ M = 0) {S : P ⟶ T} (hS : (nilLong U n : End T) = M ≫ S) :
    let e : T ⟶ T := (nilLong U n : End T) ≫ (nilStair X n : End T)
    let e' : T ⟶ T := (nilStair X n : End T) ≫ (nilLong U n : End T)
    ((N ≫ e) ≫ M = 𝟙 P ∧ M ≫ N ≫ e = e) ∧
      (N ≫ (nilLong U n : End T)) ≫ (nilStair X n : End T) ≫ M = 𝟙 P ∧
      ((nilStair X n : End T) ≫ M) ≫ N ≫ (nilLong U n : End T) = e' := by
  intro e e'
  have hfix := comp_merge_eq_self h hN hU
  have hl : M ≫ N ≫ (nilLong U n : End T) = (nilLong U n : End T) := by
    rw [hS, reassoc_of% hN]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [e, Category.assoc, hfix, hN]
  · simp only [e, reassoc_of% hl]
  · simp only [Category.assoc, hfix, hN]
  · simp only [e', Category.assoc, hl]

end FoamCat
