/-
Triangular quantum matrices are determined by their minors.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FrameSolve
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlagMinors

/-!
# Triangular matrices with given minors

An upper triangular matrix of quantum determinant `1` is determined by its quantum minors of
consecutive rows and of the last columns, if these are units.  The minors of the last rows and
columns determine its diagonal.

## Main results

* `FurtherTheorems.SLnNaturality.diag_eq_of_flagMinor`: the diagonal.
* `FurtherTheorems.SLnNaturality.eq_of_flagMinor`: the matrix.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Matrix QuantumGroup

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {q : Rˣ}
  {X Y : Matrix (Fin n) (Fin n) B}

/-- The minor of the last rows and columns of a triangular matrix. -/
theorem flagMinor_last (hX : ∀ s t, t < s → X s t = 0) {l : ℕ} (hl : n - l + l ≤ n) :
    flagMinor q X hl =
      (List.ofFn fun r : Fin l => X ⟨n - l + r, by omega⟩ ⟨n - l + r, by omega⟩).prod :=
  qdet_of_triangular (.inr fun _ _ hrc => hX _ _ (Nat.add_lt_add_left hrc _)) q

/-- The minors of the last rows and columns, one after the other. -/
theorem flagMinor_last_succ (hX : ∀ s t, t < s → X s t = 0) {l : ℕ} (hl : n - l + l ≤ n)
    (hl' : n - (l + 1) + (l + 1) ≤ n) : flagMinor q X hl' =
      X ⟨n - (l + 1), by omega⟩ ⟨n - (l + 1), by omega⟩ * flagMinor q X hl := by
  rw [flagMinor_last hX, flagMinor_last hX, List.ofFn_succ, List.prod_cons]
  refine congrArg₂ _ rfl (congrArg List.prod (congrArg List.ofFn (funext fun r => ?_)))
  have h : (⟨n - (l + 1) + r.succ, by have := r.2; rw [Fin.val_succ]; omega⟩ : Fin n) =
      ⟨n - l + r, by omega⟩ := Fin.ext (by dsimp only; rw [Fin.val_succ]; omega)
  rw [h]

/-- Triangular matrices of quantum determinant `1` have the same diagonal if they have the same
minors of the last rows and columns. -/
theorem diag_eq_of_flagMinor (hX : ∀ s t, t < s → X s t = 0) (hY : ∀ s t, t < s → Y s t = 0)
    (hX1 : qdet q X = 1) (hY1 : qdet q Y = 1)
    (h : ∀ {l : ℕ} (hl : n - l + l ≤ n), 0 < l → l < n →
      IsUnit (flagMinor q Y hl) ∧ flagMinor q X hl = flagMinor q Y hl) (t : Fin n) :
    X t t = Y t t := by
  have h0 : ∀ Z : Matrix (Fin n) (Fin n) B, ∀ hl : n - 0 + 0 ≤ n, flagMinor q Z hl = 1 :=
    fun Z hl => by
      rw [flagMinor, qdet_of_triangular (.inl fun r => r.elim0), List.ofFn_zero, List.prod_nil]
  have hn : ∀ Z : Matrix (Fin n) (Fin n) B, ∀ hl : n - n + n ≤ n, flagMinor q Z hl = qdet q Z :=
    fun Z hl => by
      simp only [flagMinor, Nat.sub_self, Nat.zero_add]
  have h' : ∀ {l : ℕ} (hl : n - l + l ≤ n),
      IsUnit (flagMinor q Y hl) ∧ flagMinor q X hl = flagMinor q Y hl := fun {l} hl => by
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [h0, h0]
      exact ⟨isUnit_one, rfl⟩
    · rcases Nat.lt_or_ge l n with hln | hln
      · exact h hl hl0 hln
      · obtain rfl : l = n := by omega
        rw [hn, hn, hX1, hY1]
        exact ⟨isUnit_one, rfl⟩
  have ht := t.2
  have h1 : n - (n - 1 - t) + (n - 1 - t) ≤ n := by omega
  have h2 : n - (n - 1 - t + 1) + (n - 1 - t + 1) ≤ n := by omega
  have e := (h' h2).2
  rw [flagMinor_last_succ hX h1 h2, flagMinor_last_succ hY h1 h2, (h' h1).2] at e
  have ht' : (⟨n - (n - 1 - t + 1), by omega⟩ : Fin n) = t := Fin.ext (by dsimp only; omega)
  rw [ht'] at e
  exact (h' h1).1.mul_right_cancel e

/-- **A triangular matrix of quantum determinant `1` is determined by its minors** of consecutive
rows and of the last columns, if they are units. -/
theorem eq_of_flagMinor (hX : ∀ s t, t < s → X s t = 0) (hY : ∀ s t, t < s → Y s t = 0)
    (hX1 : qdet q X = 1) (hY1 : qdet q Y = 1)
    (h : ∀ {i k : ℕ} (hik : i + k ≤ n), 0 < k → k < n →
      IsUnit (flagMinor q Y hik) ∧ flagMinor q X hik = flagMinor q Y hik) : X = Y := by
  let N : Matrix (Fin n) (Fin n) B → ℕ → ℕ → B := fun Z i j =>
    if h : i < n ∧ j < n then Z ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hN : ∀ Z (s t : Fin n), N Z s t = Z s t := fun Z s t => dif_pos ⟨s.2, t.2⟩
  have hN0 : ∀ Z : Matrix (Fin n) (Fin n) B, (∀ s t, t < s → Z s t = 0) →
      ∀ i j, j < i → N Z i j = 0 := fun Z hZ i j hij => by
    simp only [N]
    split_ifs with h
    · exact hZ _ _ hij
    · rfl
  have hflag : ∀ (Z : Matrix (Fin n) (Fin n) B) {i j k : ℕ} (hijk : i + j + k = n),
      (qdet q fun r c : Fin k => N Z (i + r) (i + j + c)) =
        flagMinor q Z (show i + k ≤ n by omega) := fun Z i j k hijk =>
    congrArg (qdet q) (funext fun r => funext fun c => by
      rw [show i + j + (c : ℕ) = n - k + c by omega]
      exact dif_pos ⟨by omega, by omega⟩)
  have key := eq_of_minors (hN0 X hX) (hN0 Y hY) fun i j k hijk hk hkn => by
    rw [hflag X hijk, hflag Y hijk]
    exact h _ hk hkn
  ext s t
  rcases Nat.eq_zero_or_pos (t : ℕ) with ht | ht
  · rcases Nat.eq_zero_or_pos (s : ℕ) with hs | hs
    · obtain rfl : s = t := Fin.ext (hs.trans ht.symm)
      exact diag_eq_of_flagMinor hX hY hX1 hY1 (fun hl => h hl) s
    · rw [hX s t (Fin.lt_def.2 (by omega)), hY s t (Fin.lt_def.2 (by omega))]
  · have := key (n - t) (by omega) (by omega) s
    rwa [Nat.sub_sub_self t.2.le, hN, hN] at this

end FurtherTheorems.SLnNaturality
