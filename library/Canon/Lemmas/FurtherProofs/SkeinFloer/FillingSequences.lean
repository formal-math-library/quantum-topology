/-
Double sequences which describe the functionals on the figure-eight module that descend to the
filling of slope four.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sequences of the filling of slope four

Let `q` be a non-zero element of a field which is no root of unity.  There is a seven-parameter
family of pairs of a sequence `P` and a double sequence `s` which satisfy the recurrence of `P` with
step four, a recurrence of `s` in its first argument and a second relation between its values.

## Main results

* `FurtherProofs.SkeinFloer.exists_int_sequence`: relations solvable forwards and backwards have
  solutions on the integers.
* `FurtherProofs.SkeinFloer.exists_filling_sequences`: the family.
-/

namespace FurtherProofs.SkeinFloer

/-- A relation between `m + 2` consecutive terms which can be solved for the last one from `0` on
and for the first one below `0` has a solution with any `m + 1` values at `0`, ..., `m`. -/
theorem exists_int_sequence {S : Type*} {m : ℕ} (r : ℤ → (Fin (m + 2) → S) → Prop)
    (a : Fin (m + 1) → S) (hu : ∀ (n : ℕ) (x : Fin (m + 1) → S), ∃ y, r n (Fin.snoc x y))
    (hd : ∀ (n : ℕ) (x : Fin (m + 1) → S), ∃ y, r (Int.negSucc n) (Fin.cons y x)) :
    ∃ f : ℤ → S, (∀ i : Fin (m + 1), f i = a i) ∧ ∀ k : ℤ, r k fun i => f (k + i) := by
  choose u hu using hu
  choose d hd using hd
  let up : ℕ → Fin (m + 1) → S := fun n =>
    n.rec a fun n x => Fin.tail (α := fun _ => S) (Fin.snoc x (u n x))
  let down : ℕ → Fin (m + 1) → S := fun n =>
    n.rec a fun n x => Fin.init (α := fun _ => S) (Fin.cons (d n x) x)
  let g : ℤ → Fin (m + 1) → S := fun k => Int.casesOn k up fun n => down (n + 1)
  have hg : ∀ k, ∃ z : Fin (m + 2) → S, r k z ∧ g k = Fin.init z ∧ g (k + 1) = Fin.tail z := by
    rintro (n | n)
    · exact ⟨_, hu n (up n), (Fin.init_snoc (α := fun _ => S) _ (up n)).symm, rfl⟩
    · obtain _ | n := n
      · exact ⟨_, hd 0 (down 0), rfl, (Fin.tail_cons (α := fun _ => S) _ (down 0)).symm⟩
      · exact ⟨_, hd (n + 1) (down (n + 1)), rfl,
          (Fin.tail_cons (α := fun _ => S) _ (down (n + 1))).symm⟩
  have hs : ∀ (i : ℕ) (hi : i < m + 1) k, g k ⟨i, hi⟩ = g (k + i) 0 := by
    intro i
    induction i with
    | zero => intro hi k; simp
    | succ i ih =>
      intro hi k
      obtain ⟨z, -, h1, h2⟩ := hg k
      have h3 : g k ⟨i + 1, hi⟩ = g (k + 1) ⟨i, by omega⟩ := by rw [h1, h2]; rfl
      rw [h3, ih]
      congr 1
      push_cast
      ring_nf
  refine ⟨fun k => g k 0, fun i => ?_, fun k => ?_⟩
  · have h := hs i i.2 0
    rw [zero_add] at h
    exact h.symm
  · obtain ⟨z, hz, h1, h2⟩ := hg k
    convert hz using 1
    funext i
    induction i using Fin.lastCases with
    | last =>
      have h3 := hs m (by omega) (k + 1)
      rw [h2] at h3
      rw [show z (Fin.last (m + 1)) = Fin.tail z ⟨m, by omega⟩ from rfl, h3]
      congr 1
      simp
      ring_nf
    | cast i =>
      have h3 := hs i i.2 k
      rw [h1] at h3
      exact h3.symm

variable {F : Type*} [Field F] {q : F}

/-- A linear recurrence has a solution on the integers with any first values, when its last
coefficient does not vanish from `0` on and its first one does not vanish below `0`. -/
theorem exists_linear_recurrence {m : ℕ} (c : ℤ → Fin (m + 2) → F) (e : ℤ → F)
    (hu : ∀ n : ℕ, c n (Fin.last _) ≠ 0) (hd : ∀ n : ℕ, c (Int.negSucc n) 0 ≠ 0)
    (a : Fin (m + 1) → F) :
    ∃ f : ℤ → F, (∀ i : Fin (m + 1), f i = a i) ∧ ∀ k : ℤ, ∑ i, c k i * f (k + i) + e k = 0 := by
  have solve : ∀ a b : F, a ≠ 0 → ∃ y, a * y + b = 0 := fun a b ha =>
    ⟨a⁻¹ * -b, by rw [mul_inv_cancel_left₀ ha, neg_add_cancel]⟩
  refine exists_int_sequence (fun k z => ∑ i, c k i * z i + e k = 0) a (fun n x => ?_) fun n x => ?_
  · obtain ⟨y, hy⟩ := solve _ (∑ i : Fin (m + 1), c n i.castSucc * x i + e n) (hu n)
    refine ⟨y, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    linear_combination hy
  · obtain ⟨y, hy⟩ := solve _ (∑ i : Fin (m + 1), c (Int.negSucc n) i.succ * x i +
      e (Int.negSucc n)) (hd n)
    refine ⟨y, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    linear_combination hy

/-- A sequence with the recurrence of step four and prescribed even values near `0`. -/
theorem exists_step_four (hq : q ≠ 0) (p₀ p₁ p₂ : F) :
    ∃ P : ℤ → F, P 0 = p₀ ∧ P 1 = p₁ ∧ P (-1) = p₁ ∧ P 2 = p₂ ∧
      ∀ a : ℤ, P a = q ^ 4 * q ^ (2 * a) * P (a + 4) := by
  obtain ⟨P, h0, h⟩ := exists_linear_recurrence (m := 3)
    (fun k => ![-1, 0, 0, 0, q ^ 4 * q ^ (2 * k)]) 0
    (fun n => mul_ne_zero (pow_ne_zero 4 hq) (zpow_ne_zero _ hq)) (fun _ => neg_ne_zero.2 one_ne_zero)
    ![p₀, p₁, p₂, (q ^ 2)⁻¹ * p₁]
  have h' : ∀ a : ℤ, P a = q ^ 4 * q ^ (2 * a) * P (a + 4) := fun a => by
    have h1 := h a
    simp [Fin.sum_univ_succ] at h1
    linear_combination -h1
  refine ⟨P, by simpa using h0 0, by simpa using h0 1, ?_, by simpa using h0 2, h'⟩
  rw [h' (-1), show (-1 : ℤ) + 4 = (3 : Fin 4) by rfl, h0 3]
  simp
  field_simp

/-- The row at `2`: a recurrence of the first order with any value at `0`. -/
theorem exists_even_row (hq : q ≠ 0) (hu : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (p a : F) :
    ∃ α : ℤ → F, α 0 = a ∧ ∀ k : ℤ, q ^ 6 * q ^ (4 * k) * α (k + 1) =
      (q ^ (4 * k) - q ^ 2) * α k + (q ^ 2 - 1) * p := by
  obtain ⟨α, h0, h⟩ := exists_linear_recurrence (m := 0)
    (fun k => ![q ^ (4 * k) - q ^ 2, -(q ^ 6 * q ^ (4 * k))]) (fun _ => (q ^ 2 - 1) * p)
    (fun n => neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 6 hq) (zpow_ne_zero _ hq)))
    (fun n h => hu (4 * Int.negSucc n - 2) (by omega) <| by
      rw [zpow_sub₀ hq, sub_eq_zero.1 h, zpow_ofNat, div_self (pow_ne_zero 2 hq)]) ![a]
  refine ⟨α, by simpa using h0 0, fun k => ?_⟩
  have h1 := h k
  simp at h1
  linear_combination -h1

/-- The row at `1`: a recurrence of the third order with any values at `-1`, `0` and `1`. -/
theorem exists_odd_row (hq : q ≠ 0) (hu : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (p₀ p₂ b₀ b₁ b₂ : F) :
    ∃ β : ℤ → F, β (-1) = b₀ ∧ β 0 = b₁ ∧ β 1 = b₂ ∧ ∀ k : ℤ,
      q ^ 16 * (q ^ (4 * k)) ^ 2 * β (k + 2) +
        (q ^ 12 + q ^ 8 + q ^ 12 * q ^ (4 * k)) * q ^ (4 * k) * β (k + 1) +
        (q ^ 8 * q ^ (4 * k) + q ^ 8 - q ^ 4 * (q ^ (4 * k)) ^ 2) * β k +
        (q ^ 4 - q ^ (4 * k)) * q ^ (4 * k) * β (k - 1) + q ^ 8 * (p₂ - p₀) +
        (q ^ 4 - q ^ 8) * q ^ (4 * k) * p₀ = 0 := by
  obtain ⟨β, h0, h⟩ := exists_linear_recurrence (m := 2)
    (fun k => ![(q ^ 4 - q ^ (4 * k)) * q ^ (4 * k),
      q ^ 8 * q ^ (4 * k) + q ^ 8 - q ^ 4 * (q ^ (4 * k)) ^ 2,
      (q ^ 12 + q ^ 8 + q ^ 12 * q ^ (4 * k)) * q ^ (4 * k), q ^ 16 * (q ^ (4 * k)) ^ 2])
    (fun k => q ^ 8 * (p₂ - p₀) + (q ^ 4 - q ^ 8) * q ^ (4 * k) * p₀)
    (fun n => mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (zpow_ne_zero _ hq)))
    (fun n => mul_ne_zero (fun h => hu (4 * Int.negSucc n - 4) (by omega) <| by
      rw [zpow_sub₀ hq, ← sub_eq_zero.1 h, zpow_ofNat, div_self (pow_ne_zero 4 hq)])
      (zpow_ne_zero _ hq)) ![b₀, b₁, b₂]
  refine ⟨fun k => β (k + 1), by simpa using h0 0, by simpa using h0 1, by simpa using h0 2,
    fun k => ?_⟩
  have h1 := h k
  simp [Fin.sum_univ_succ] at h1
  beta_reduce
  rw [show k + 2 + 1 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring, sub_add_cancel]
  linear_combination h1

/-- The second relation propagates through the recurrence of the rows. -/
theorem second_relation_step (hq : q ≠ 0) {P : ℤ → F} {s : ℤ → ℤ → F}
    (hP : ∀ a : ℤ, P a = q ^ 4 * q ^ (2 * a) * P (a + 4))
    (hs : ∀ a k : ℤ, q ^ 4 * q ^ (4 * k) * (s (a + 2) k + s (a - 2) k) =
      q ^ 4 * s a k + q ^ 8 * q ^ (4 * k) * s a (k + 1) + q ^ (4 * k) * s a (k - 1) +
        q ^ 4 * (P (a + 1) - P (a - 1)))
    {D : ℤ → ℤ → F} (hD : ∀ a k : ℤ, D a k = q ^ 10 * q ^ (2 * a) * s (a + 4) k -
      q ^ 12 * q ^ (4 * k) * s (a - 2) (k + 1) - q ^ (4 * k) * s (a + 2) (k - 1) +
        q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s a k + q ^ 4 * P (a + 1) - q ^ 8 * P (a - 1))
    (a k : ℤ) :
    q ^ (4 * k) * D (a + 2) k + q ^ 8 * q ^ (4 * k) * D (a - 2) k =
      q ^ 4 * D a k + q ^ 8 * q ^ (4 * k) * D a (k + 1) + q ^ (4 * k) * D a (k - 1) := by
  have hx : ∀ b : ℤ, q ^ (2 * (b + 2)) = q ^ 4 * q ^ (2 * b) := fun b => by
    rw [show 2 * (b + 2) = 4 + 2 * b by ring, zpow_add₀ hq, zpow_ofNat]
  have hy : ∀ b : ℤ, q ^ (4 * (b + 1)) = q ^ 4 * q ^ (4 * b) := fun b => by
    rw [show 4 * (b + 1) = 4 + 4 * b by ring, zpow_add₀ hq, zpow_ofNat]
  have x1 : q ^ (2 * a) = q ^ 4 * q ^ (2 * (a - 2)) := by simpa using hx (a - 2)
  have y1 : q ^ (4 * k) = q ^ 4 * q ^ (4 * (k - 1)) := by simpa using hy (k - 1)
  have p1 := hP (a + 1)
  have p2 := hP (a - 1)
  have s1 := hs (a + 4) k
  have s2 := hs (a - 2) (k + 1)
  have s3 := hs (a + 2) (k - 1)
  have s4 := hs a k
  rw [show 2 * (a + 1) = 2 * a + 2 by ring, zpow_add₀ hq] at p1
  rw [show 2 * (a - 1) = 2 * (a - 2) + 2 by ring, zpow_add₀ hq] at p2
  simp only [hD, hx, hy, x1, y1, zpow_ofNat] at p1 p2 s1 s2 s3 s4 ⊢
  clear hx hy hD hs hP x1 y1
  generalize q ^ (2 * (a - 2)) = x at *
  generalize q ^ (4 * (k - 1)) = y at *
  ring_nf at *
  linear_combination q ^ 14 * x * s1 - q ^ 16 * y * s2 - q ^ 4 * y * s3 +
    q ^ 8 * y * (q ^ 4 + 1) * s4 - q ^ 8 * p1 + q ^ 12 * p2

/-- **The seven-parameter family.** -/
theorem exists_filling_sequences (hq : q ≠ 0) (hu : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (p₀ p₁ p₂ b₀ b₁ b₂ a₀ : F) :
    ∃ (P : ℤ → F) (s : ℤ → ℤ → F),
      P 0 = p₀ ∧ P 1 = p₁ ∧ P (-1) = p₁ ∧ P 2 = p₂ ∧ s 1 (-1) = b₀ ∧ s 1 0 = b₁ ∧ s 1 1 = b₂ ∧
      s 2 0 = a₀ ∧ (∀ k, s 0 k = 0) ∧ (∀ k, s (-1) k = -s 1 k) ∧ (∀ k, s (-2) k = -s 2 k) ∧
      (∀ a : ℤ, P a = q ^ 4 * q ^ (2 * a) * P (a + 4)) ∧
      (∀ a k : ℤ, q ^ 4 * q ^ (4 * k) * (s (a + 2) k + s (a - 2) k) =
        q ^ 4 * s a k + q ^ 8 * q ^ (4 * k) * s a (k + 1) + q ^ (4 * k) * s a (k - 1) +
          q ^ 4 * (P (a + 1) - P (a - 1))) ∧
      ∀ a k : ℤ, q ^ 10 * q ^ (2 * a) * s (a + 4) k - q ^ 12 * q ^ (4 * k) * s (a - 2) (k + 1) -
        q ^ (4 * k) * s (a + 2) (k - 1) + q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s a k +
          q ^ 4 * P (a + 1) - q ^ 8 * P (a - 1) = 0 := by
  obtain ⟨P, h0, h1, h1', h2, hP⟩ := exists_step_four hq p₀ p₁ p₂
  obtain ⟨α, hα0, hα⟩ := exists_even_row hq hu p₁ a₀
  obtain ⟨β, hβ0, hβ1, hβ2, hβ⟩ := exists_odd_row hq hu p₀ p₂ b₀ b₁ b₂
  have hne : ∀ k : ℤ, q ^ 4 * q ^ (4 * k) ≠ 0 := fun k =>
    mul_ne_zero (pow_ne_zero 4 hq) (zpow_ne_zero _ hq)
  let c : ℤ → (ℤ → F) → ℤ → F := fun a z k => q ^ 4 * z k + q ^ 8 * q ^ (4 * k) * z (k + 1) +
    q ^ (4 * k) * z (k - 1) + q ^ 4 * (P (a + 2) - P a)
  obtain ⟨f, hf0, hf⟩ := exists_int_sequence (S := ℤ → F) (m := 3)
    (fun a z => ∀ k, q ^ 4 * q ^ (4 * k) * (z 4 k + z 0 k) = c a (z 2) k) ![-β, 0, β, α]
    (fun n x => ⟨fun k => (q ^ 4 * q ^ (4 * k))⁻¹ * c n (x 2) k - x 0 k, fun k => by
      show _ * ((_⁻¹ * _ - x 0 k) + x 0 k) = _
      rw [sub_add_cancel, mul_inv_cancel_left₀ (hne k)]
      rfl⟩)
    (fun n x => ⟨fun k => (q ^ 4 * q ^ (4 * k))⁻¹ * c (Int.negSucc n) (x 1) k - x 3 k, fun k => by
      show _ * (x 3 k + (_⁻¹ * _ - x 3 k)) = _
      rw [add_sub_cancel, mul_inv_cancel_left₀ (hne k)]
      rfl⟩)
  let s : ℤ → ℤ → F := fun a => f (a + 1)
  have r1 : s (-1) = -β := hf0 0
  have r2 : s 0 = 0 := hf0 1
  have r3 : s 1 = β := hf0 2
  have r4 : s 2 = α := hf0 3
  have hs : ∀ a k : ℤ, q ^ 4 * q ^ (4 * k) * (s (a + 2) k + s (a - 2) k) =
      q ^ 4 * s a k + q ^ 8 * q ^ (4 * k) * s a (k + 1) + q ^ (4 * k) * s a (k - 1) +
        q ^ 4 * (P (a + 1) - P (a - 1)) := fun a k => by
    have h := hf (a - 1) k
    have e4 : a - 1 + (((4 : Fin 5) : ℕ) : ℤ) = a + 2 + 1 := by
      show a - 1 + 4 = _
      ring
    have e0 : a - 1 + (((0 : Fin 5) : ℕ) : ℤ) = a - 2 + 1 := by
      show a - 1 + 0 = _
      ring
    have e2 : a - 1 + (((2 : Fin 5) : ℕ) : ℤ) = a + 1 := by
      show a - 1 + 2 = _
      ring
    simp only [c, e4, e0, e2, show a - 1 + 2 = a + 1 by ring] at h
    exact h
  have r5 : s (-2) = -α := funext fun k => by
    have h := hs 0 k
    have e := mul_eq_zero.1 (h.trans (by simp [r2, h1, h1']))
    simp only [zero_add, zero_sub, r4] at e
    exact eq_neg_of_add_eq_zero_right (e.resolve_left (hne k))
  let D : ℤ → ℤ → F := fun a k => q ^ 10 * q ^ (2 * a) * s (a + 4) k -
    q ^ 12 * q ^ (4 * k) * s (a - 2) (k + 1) - q ^ (4 * k) * s (a + 2) (k - 1) +
      q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s a k + q ^ 4 * P (a + 1) - q ^ 8 * P (a - 1)
  have hD := second_relation_step hq hP hs (D := D) fun _ _ => rfl
  have hy : ∀ b : ℤ, q ^ (4 * (b + 1)) = q ^ 4 * q ^ (4 * b) := fun b => by
    rw [show 4 * (b + 1) = 4 + 4 * b by ring, zpow_add₀ hq, zpow_ofNat]
  have hP3 : P (-1) = q ^ 2 * P 3 := by
    refine (hP (-1)).trans ?_
    rw [show 2 * (-1 : ℤ) = -2 by ring, zpow_neg, zpow_ofNat, show (-1 : ℤ) + 4 = 3 by ring]
    field_simp
  have hP3' : q ^ 2 * P (-3) = P 1 := by
    rw [hP (-3), show 2 * (-3 : ℤ) = -6 by ring, zpow_neg, zpow_ofNat,
      show (-3 : ℤ) + 4 = 1 by ring]
    field_simp
  have hP2 : P (-2) = P 2 := by
    rw [hP (-2), show 2 * (-2 : ℤ) = -4 by ring, zpow_neg, zpow_ofNat,
      show (-2 : ℤ) + 4 = 2 by ring]
    field_simp
  have hP4 : P 0 = q ^ 4 * P 4 := by
    refine (hP 0).trans ?_
    rw [mul_zero, zpow_zero, mul_one, zero_add]
  have d0 : ∀ k, D 0 k = 0 := fun k => by
    have e1 : q ^ 4 * q ^ (4 * k) * (s 4 k + s 0 k) = q ^ 4 * s 2 k +
      q ^ 8 * q ^ (4 * k) * s 2 (k + 1) + q ^ (4 * k) * s 2 (k - 1) + q ^ 4 * (P 3 - P 1) := hs 2 k
    have e2 := hα k
    have e3 := hα (k - 1)
    have y1 : q ^ (4 * k) = q ^ 4 * q ^ (4 * (k - 1)) := by simpa using hy (k - 1)
    refine (mul_eq_zero.1 ?_).resolve_left (hne k)
    show _ * (q ^ 10 * q ^ (0 : ℤ) * s 4 k - q ^ 12 * q ^ (4 * k) * s (-2) (k + 1) -
      q ^ (4 * k) * s 2 (k - 1) + q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s 0 k + q ^ 4 * P 1 -
        q ^ 8 * P (-1)) = (0 : F)
    rw [r2, r4] at e1
    rw [sub_add_cancel] at e3
    rw [h1'] at hP3 ⊢
    rw [h1] at e1 ⊢
    rw [r2, r4, r5, zpow_zero]
    simp only [Pi.neg_apply, Pi.zero_apply, y1] at *
    generalize q ^ (4 * (k - 1)) = y at *
    linear_combination q ^ 10 * e1 + (q ^ 12 + q ^ 14 * y) * e2 + q ^ 12 * y * e3 - q ^ 12 * hP3
  have d2 : ∀ k, D (-2) k = 0 := fun k => by
    have e1 : q ^ 4 * q ^ (4 * (k + 1)) * (s 0 (k + 1) + s (-4) (k + 1)) =
      q ^ 4 * s (-2) (k + 1) + q ^ 8 * q ^ (4 * (k + 1)) * s (-2) (k + 1 + 1) +
        q ^ (4 * (k + 1)) * s (-2) (k + 1 - 1) + q ^ 4 * (P (-1) - P (-3)) := hs (-2) (k + 1)
    have e2 := hα k
    have e3 := hα (k + 1)
    show q ^ 10 * q ^ (-4 : ℤ) * s 2 k - q ^ 12 * q ^ (4 * k) * s (-4) (k + 1) -
      q ^ (4 * k) * s 0 (k - 1) + q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s (-2) k + q ^ 4 * P (-1) -
        q ^ 8 * P (-3) = (0 : F)
    have e4 : q ^ 10 * q ^ (-4 : ℤ) = q ^ 6 := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
    rw [r2, r5, add_sub_cancel_right] at e1
    rw [h1'] at e1 ⊢
    rw [h1] at hP3'
    rw [r2, r4, r5, e4]
    simp only [Pi.neg_apply, Pi.zero_apply, hy] at *
    generalize q ^ (4 * k) = y at *
    linear_combination q ^ 6 * e3 + q ^ 4 * e2 - q ^ 4 * e1
  have d1' : ∀ k, D (-1) k = 0 := fun k => by
    have e1 : q ^ 4 * q ^ (4 * k) * (s 3 k + s (-1) k) = q ^ 4 * s 1 k +
      q ^ 8 * q ^ (4 * k) * s 1 (k + 1) + q ^ (4 * k) * s 1 (k - 1) + q ^ 4 * (P 2 - P 0) := hs 1 k
    have e2 : q ^ 4 * q ^ (4 * (k + 1)) * (s 1 (k + 1) + s (-3) (k + 1)) =
      q ^ 4 * s (-1) (k + 1) + q ^ 8 * q ^ (4 * (k + 1)) * s (-1) (k + 1 + 1) +
        q ^ (4 * (k + 1)) * s (-1) (k + 1 - 1) + q ^ 4 * (P 0 - P (-2)) := hs (-1) (k + 1)
    have e3 := hβ k
    refine (mul_eq_zero.1 ?_).resolve_left (hne k)
    show _ * (q ^ 10 * q ^ (-2 : ℤ) * s 3 k - q ^ 12 * q ^ (4 * k) * s (-3) (k + 1) -
      q ^ (4 * k) * s 1 (k - 1) + q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s (-1) k + q ^ 4 * P 0 -
        q ^ 8 * P (-2)) = (0 : F)
    have e4 : q ^ 10 * q ^ (-2 : ℤ) = q ^ 8 := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
    rw [r1, r3] at e1 e2
    rw [add_sub_cancel_right, show k + 1 + 1 = k + 2 by ring] at e2
    rw [hP2] at e2 ⊢
    rw [h0, h2] at *
    rw [r1, r3, e4]
    simp only [Pi.neg_apply, hy] at *
    generalize q ^ (4 * k) = y at *
    linear_combination q ^ 4 * e3 + q ^ 8 * e1 - q ^ 8 * y * e2
  have d1 : ∀ k, D 1 k = 0 := fun k => by
    have e1 : ∀ k, q ^ 4 * q ^ (4 * k) * (s 3 k + s (-1) k) = q ^ 4 * s 1 k +
      q ^ 8 * q ^ (4 * k) * s 1 (k + 1) + q ^ (4 * k) * s 1 (k - 1) + q ^ 4 * (P 2 - P 0) := hs 1
    have e2 : q ^ 4 * q ^ (4 * k) * (s 5 k + s 1 k) = q ^ 4 * s 3 k +
      q ^ 8 * q ^ (4 * k) * s 3 (k + 1) + q ^ (4 * k) * s 3 (k - 1) + q ^ 4 * (P 4 - P 2) := hs 3 k
    have e3 := hβ k
    have e4 := hβ (k - 1)
    have f1 := e1 k
    have f2 := e1 (k + 1)
    have f3 := e1 (k - 1)
    have y1 : q ^ (4 * k) = q ^ 4 * q ^ (4 * (k - 1)) := by simpa using hy (k - 1)
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (hne k) (hne k))
    show _ * (q ^ 10 * q ^ (2 : ℤ) * s 5 k - q ^ 12 * q ^ (4 * k) * s (-1) (k + 1) -
      q ^ (4 * k) * s 3 (k - 1) + q ^ 4 * q ^ (4 * k) * (q ^ 4 + 1) * s 1 k + q ^ 4 * P 2 -
        q ^ 8 * P 0) = (0 : F)
    rw [sub_add_cancel, show k - 1 + 2 = k + 1 by ring] at e4
    rw [r1, r3] at f1 f2 f3
    rw [add_sub_cancel_right, show k + 1 + 1 = k + 2 by ring] at f2
    rw [sub_add_cancel] at f3
    rw [r3] at e2
    rw [r1, r3, zpow_ofNat]
    rw [h0, h2] at *
    simp only [Pi.neg_apply, hy, y1] at *
    generalize q ^ (4 * (k - 1)) = y at *
    linear_combination q ^ 16 * (q ^ 4 * y) * e2 + q ^ 16 * f1 + q ^ 16 * (q ^ 4 * y) * f2 +
      (q ^ 16 - q ^ 12 * y) * (q ^ 4 * y) * f3 + q ^ 12 * e3 + q ^ 12 * (q ^ 4 * y) * e4 -
      q ^ 16 * (q ^ 4 * y) * hP4
  have hyk : ∀ k : ℤ, q ^ (4 * k) ≠ 0 := fun k => zpow_ne_zero _ hq
  have up : ∀ a, (∀ k, D (a - 2) k = 0) → (∀ k, D a k = 0) → ∀ k, D (a + 2) k = 0 :=
    fun a e1 e2 k => by simpa [e1, e2, hyk k] using hD a k
  have down : ∀ a, (∀ k, D (a + 2) k = 0) → (∀ k, D a k = 0) → ∀ k, D (a - 2) k = 0 :=
    fun a e1 e2 k => by simpa [e1, e2, hyk k, hq] using hD a k
  have all : ∀ a : ℤ, (∀ k, D (a - 2) k = 0) ∧ (∀ k, D (a - 1) k = 0) ∧ (∀ k, D a k = 0) ∧
      ∀ k, D (a + 1) k = 0 := fun a => by
    induction a with
    | zero => exact ⟨d2, d1', d0, d1⟩
    | succ a ih =>
      obtain ⟨e1, e2, e3, e4⟩ := ih
      refine ⟨?_, ?_, e4, ?_⟩
      · rwa [show (a : ℤ) + 1 - 2 = a - 1 by ring]
      · rwa [add_sub_cancel_right]
      · rw [add_assoc]
        exact up _ e1 e3
    | pred a ih =>
      obtain ⟨e1, e2, e3, e4⟩ := ih
      refine ⟨down _ ?_ e2, ?_, e2, ?_⟩
      · rwa [show -(a : ℤ) - 1 + 2 = -a + 1 by ring]
      · rwa [sub_sub]
      · rwa [sub_add_cancel]
  refine ⟨P, s, h0, h1, h1', h2, ?_, ?_, ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, hP, hs,
    fun a => (all a).2.2.1⟩
  · rw [r3, hβ0]
  · rw [r3, hβ1]
  · rw [r3, hβ2]
  · rw [r4, hα0]
  · rw [r2, Pi.zero_apply]
  · rw [r1, r3, Pi.neg_apply]
  · rw [r5, r4, Pi.neg_apply]

end FurtherProofs.SkeinFloer
