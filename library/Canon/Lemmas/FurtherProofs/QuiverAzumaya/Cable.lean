import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StrandRing

/-!
# All strands do the same

The strands of a braid do one letter each, one strand after the other: each strand is braided to the
first place, where the letter acts. If the letter can be exchanged with itself, then the strands can
be braided before or after this cabled letter.

* `FurtherProofs.QuiverAzumaya.cable`: the word, in any ring.
* `FurtherProofs.QuiverAzumaya.mul_cable`: braiding before and after it.
* `FurtherProofs.QuiverAzumaya.cabled`: the cabled letter of a quiver algebra.
* `FurtherProofs.QuiverAzumaya.strandBraid_mul_cabled`: braiding before and after it.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

section Ring

variable {R : Type*} [Ring R]

/-- `T (m - 1) * ... * T 0`. -/
def down (T : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 => T m * down T m

/-- `T 0 * ... * T (m - 1)`. -/
def up (T : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 => up T m * T m

/-- The word in which the first `m` strands do `a` one after the other. -/
def cable (T : ℕ → R) (a : R) : ℕ → R
  | 0 => 1
  | m + 1 => cable T a m * (down T m * a)

variable {T : ℕ → R} {a : R} {n : ℕ}

/-- A braiding commutes with the products of those far below it. -/
theorem commute_down (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j)) {m k : ℕ}
    (hmk : m < k) (hk : k + 1 < n) : Commute (T k) (down T m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih => exact (hT m k hmk hk).symm.mul_right (ih (by omega))

/-- A braiding commutes with the products of those far below it, in the other order. -/
theorem commute_up (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j)) {m k : ℕ}
    (hmk : m < k) (hk : k + 1 < n) : Commute (T k) (up T m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih => exact (ih (by omega)).mul_right (hT m k hmk hk).symm

/-- A braiding commutes with what the strands below it do. -/
theorem commute_cable (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j))
    (ha : ∀ i, 0 < i → i + 1 < n → Commute a (T i)) {m k : ℕ} (hmk : m ≤ k) (hk : k + 1 < n) :
    Commute (T k) (cable T a m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    exact (ih (by omega)).mul_right ((commute_down hT hmk hk).mul_right (ha k (by omega) hk).symm)

/-- The first strand may begin. -/
theorem cable_succ' (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j))
    (ha : ∀ i, 0 < i → i + 1 < n → Commute a (T i)) {m : ℕ} (hm : m < n) :
    cable T a (m + 1) = a * (up T m * cable T a m) := by
  induction m with
  | zero => simp [cable, up, down]
  | succ m ih =>
    calc cable T a (m + 1) * (down T (m + 1) * a)
        = a * (up T m * (cable T a m * T m * (down T m * a))) := by
          rw [ih (by omega), down]
          simp only [mul_assoc]
      _ = a * (up T (m + 1) * cable T a (m + 1)) := by
          rw [← (commute_cable hT ha le_rfl hm).eq, up]
          simp only [mul_assoc, cable]

/-- A braiding passes a strand that goes down. -/
theorem mul_down (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j))
    (hb : ∀ i, i + 2 < n → T i * (T (i + 1) * T i) = T (i + 1) * (T i * T (i + 1))) {m j : ℕ}
    (hm : m < n) (hj : j + 2 ≤ m) : T j * down T m = down T m * T (j + 1) := by
  induction m, hj using Nat.le_induction with
  | base =>
    have h := (commute_down hT (m := j) (k := j + 1) (by omega) hm).eq
    simp only [down, mul_assoc]
    rw [← h, ← mul_assoc (T (j + 1)), ← mul_assoc (T j), hb j hm]
    simp only [mul_assoc]
  | succ m hj ih =>
    rw [down, ← mul_assoc, (hT j m hj hm).eq, mul_assoc, ih (by omega), mul_assoc]

/-- A braiding passes a strand that goes up. -/
theorem up_mul (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j))
    (hb : ∀ i, i + 2 < n → T i * (T (i + 1) * T i) = T (i + 1) * (T i * T (i + 1))) {m i : ℕ}
    (hm : m < n) (hi : i + 2 ≤ m) : up T m * T i = T (i + 1) * up T m := by
  induction m, hi using Nat.le_induction with
  | base =>
    have h := (commute_up hT (m := i) (k := i + 1) (by omega) hm).eq
    simp only [up, mul_assoc]
    rw [hb i hm, ← mul_assoc, ← h]
    simp only [mul_assoc]
  | succ m hi ih =>
    rw [up, mul_assoc, ← (hT i m hi hm).eq, ← mul_assoc, ih (by omega), mul_assoc]

/-- **What all strands do in the same way can be braided before or after.** -/
theorem mul_cable (hT : ∀ i j, i + 1 < j → j + 1 < n → Commute (T i) (T j))
    (hb : ∀ i, i + 2 < n → T i * (T (i + 1) * T i) = T (i + 1) * (T i * T (i + 1)))
    (ha : ∀ i, 0 < i → i + 1 < n → Commute a (T i))
    (h0 : a * (T 0 * (a * T 0)) = T 0 * (a * (T 0 * a))) {m i : ℕ} (hm : m ≤ n) (hi : i + 1 < m) :
    T i * cable T a m = cable T a m * T (m - 2 - i) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [cable, ← mul_assoc, ih (by omega) h, mul_assoc, ← mul_assoc (T _),
        mul_down hT hb (by omega) (by omega), mul_assoc, ← (ha _ (by omega) (by omega)).eq,
        show m + 1 - 2 - i = m - 2 - i + 1 by omega]
      simp only [mul_assoc]
    · obtain rfl : m = i + 1 := by omega
      rcases i with _ | i
      · simpa [cable, down, mul_assoc] using h0.symm
      · rw [cable_succ' hT ha (by omega), ← mul_assoc, ← (ha _ (by omega) (by omega)).eq, mul_assoc,
          ← mul_assoc (T (i + 1)), ← up_mul hT hb (by omega) le_rfl, mul_assoc,
          ih (by omega) (by omega)]
        simp only [mul_assoc]
        congr 4
        omega

end Ring

section Strands

variable {k : Type*} [Field k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {V : Type*} [Fintype V]
  [DecidableEq V] {d : V → ℕ} (n : ℕ)

/-- All of `n + 1` strands do `P`. -/
def cabled (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) :
    Matrix (Fin (n + 1) → Σ v, Fin (d v)) (Fin (n + 1) → Σ v, Fin (d v)) B :=
  cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 P) (n + 1)

/-- A matrix that is exchanged with itself. -/
def IsSelfExchange (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) : Prop :=
  (P ⊗ₖ 1) * (braiding q B d true * ((P ⊗ₖ 1) * braiding q B d true)) =
    braiding q B d true * ((P ⊗ₖ 1) * (braiding q B d true * (P ⊗ₖ 1)))

variable {q n}

/-- Braiding before a letter of all strands is braiding after it, in the opposite place. -/
theorem strandBraid_mul_cabled {P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B}
    (hP : IsSelfExchange q P) {i : ℕ} (hi : i < n) :
    strandBraid q B d (n + 1) true i * cabled q n P =
      cabled q n P * strandBraid q B d (n + 1) true (n - 1 - i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hi)
  have h0 := congrArg (SiteMatrix.pair (0 : Fin (n + 2)) 1) hP
  simp only [SiteMatrix.pair_mul zero_ne_one, pair_kronecker_one] at h0
  refine mul_cable (fun i j h _ => commute_strandBraid q true true h)
    (fun i h => strandBraid_braid q h) (fun i h _ => commute_single_strandBraid q P true h) ?_
    le_rfl (by omega)
  rw [strandBraid, dif_pos (by omega)]
  exact h0

end Strands

end FurtherProofs.QuiverAzumaya
