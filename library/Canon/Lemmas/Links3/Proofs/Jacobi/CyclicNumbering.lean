import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numberings of points on an oriented circle

Finitely many points of the circle `ℝ/ℤ`, numbered along its orientation, have parameters that
increase within one turn. Such a numbering is unique up to a rotation of the numbers, and rotating
the numbers gives such a numbering again.
-/

namespace Published3.Links.CyclicNumbering

/-- The real numbers `t 0 < t 1 < …` increase within one turn of the circle `ℝ/ℤ`: any two of them
differ by less than `1`. -/
def IsTurn {n : ℕ} (t : Fin n → ℝ) : Prop :=
  StrictMono t ∧ ∀ p q, t q < t p + 1

variable {n : ℕ}

/-- When the points of the circle with parameters `t` are numbered from the second on, they still
have parameters that increase within one turn. -/
theorem IsTurn.rotate {t : Fin n → ℝ} (ht : IsTurn t) :
    ∃ t' : Fin n → ℝ, IsTurn t' ∧ ∀ p, ∃ m : ℤ, t' p = t (finRotate n p) + m := by
  rcases n with - | n
  · exact ⟨t, ht, fun p => p.elim0⟩
  · refine ⟨Fin.snoc (α := fun _ => ℝ) (fun p : Fin n => t p.succ) (t 0 + 1), ⟨?_, ?_⟩, ?_⟩
    · intro p q hpq
      induction q using Fin.lastCases with
      | last =>
        induction p using Fin.lastCases with
        | last => exact absurd hpq (lt_irrefl _)
        | cast p => simpa using ht.2 0 p.succ
      | cast q =>
        induction p using Fin.lastCases with
        | last => exact absurd hpq (not_lt.2 (Fin.le_last _))
        | cast p =>
          simp only [Fin.snoc_castSucc]
          exact ht.1 (by simpa using hpq)
    · intro p q
      induction q using Fin.lastCases with
      | last =>
        induction p using Fin.lastCases with
        | last => simp
        | cast p => simpa using ht.1 p.succ_pos
      | cast q =>
        induction p using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          linarith [ht.2 0 q.succ]
        | cast p => simpa using ht.2 p.succ q.succ
    · intro p
      induction p using Fin.lastCases with
      | last => exact ⟨1, by simp⟩
      | cast p => exact ⟨0, by simp⟩

/-- When the numbers of the points of the circle with parameters `t` are rotated by `r` places, the
points still have parameters that increase within one turn. -/
theorem IsTurn.rotate_pow {t : Fin n → ℝ} (ht : IsTurn t) (r : ℕ) :
    ∃ t' : Fin n → ℝ, IsTurn t' ∧ ∀ p, ∃ m : ℤ, t' p = t ((finRotate n ^ r) p) + m := by
  induction r with
  | zero => exact ⟨t, ht, fun p => ⟨0, by simp⟩⟩
  | succ r ih =>
    obtain ⟨t₁, h₁, h₁'⟩ := ih
    obtain ⟨t₂, h₂, h₂'⟩ := h₁.rotate
    refine ⟨t₂, h₂, fun p => ?_⟩
    obtain ⟨m, hm⟩ := h₂' p
    obtain ⟨m', hm'⟩ := h₁' (finRotate n p)
    exact ⟨m' + m, by rw [hm, hm', pow_succ, Equiv.Perm.mul_apply]; push_cast; ring⟩

/-- An increasing permutation of `Fin n` is the identity. -/
theorem perm_eq_one_of_strictMono {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) : σ = 1 := by
  have h1 : StrictMono.orderIsoOfSurjective σ h σ.surjective = OrderIso.refl _ :=
    Subsingleton.elim _ _
  exact Equiv.ext fun p => DFunLike.congr_fun h1 p

/-- Two numberings of the same points of the circle, both within one turn and with the same first
point, agree. -/
theorem IsTurn.eq_one {t t' : Fin (n + 1) → ℝ} (ht : IsTurn t) (ht' : IsTurn t')
    {σ : Equiv.Perm (Fin (n + 1))} (h : ∀ p, ∃ m : ℤ, t' (σ p) = t p + m) (h0 : σ 0 = 0) :
    σ = 1 := by
  choose m hm using h
  have key : ∀ p, m p = m 0 := by
    intro p
    have h1 := hm p
    have h2 := hm 0
    rw [h0] at h2
    have a1 : t 0 ≤ t p := ht.1.monotone (Fin.zero_le p)
    have a2 := ht.2 0 p
    have a3 : t' 0 ≤ t' (σ p) := ht'.1.monotone (Fin.zero_le _)
    have a4 := ht'.2 0 (σ p)
    have b1 : ((m p : ℤ) : ℝ) < m 0 + 1 := by linarith
    have b2 : ((m 0 : ℤ) : ℝ) < m p + 1 := by linarith
    have c1 : m p < m 0 + 1 := by exact_mod_cast b1
    have c2 : m 0 < m p + 1 := by exact_mod_cast b2
    omega
  refine perm_eq_one_of_strictMono fun p q hpq => ht'.1.lt_iff_lt.1 ?_
  rw [hm, hm, key p, key q]
  exact add_lt_add_left (ht.1 hpq) _

/-- Two numberings of the same points of the circle, both within one turn, differ by a rotation of
the numbers. -/
theorem IsTurn.exists_eq_pow {t t' : Fin n → ℝ} (ht : IsTurn t) (ht' : IsTurn t')
    {σ : Equiv.Perm (Fin n)} (h : ∀ p, ∃ m : ℤ, t' (σ p) = t p + m) :
    ∃ r : ℕ, σ = finRotate n ^ r := by
  rcases n with - | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  · set r : ℕ := (σ⁻¹ 0 : Fin (n + 1)).val with hr
    have h0 : (finRotate (n + 1) ^ r) 0 = σ⁻¹ 0 := by
      have h1 := congrFun (finCycle_eq_finRotate_iterate (k := σ⁻¹ 0)) 0
      rw [← Equiv.Perm.coe_pow, finCycle_apply, zero_add] at h1
      exact h1.symm
    obtain ⟨t₂, h₂, h₂'⟩ := ht.rotate_pow r
    have h1 : σ * finRotate (n + 1) ^ r = 1 := by
      refine h₂.eq_one ht' (fun p => ?_) (by simp [Equiv.Perm.mul_apply, h0])
      obtain ⟨m, hm⟩ := h₂' p
      obtain ⟨m', hm'⟩ := h ((finRotate (n + 1) ^ r) p)
      exact ⟨m' - m, by rw [Equiv.Perm.mul_apply, hm', hm]; push_cast; ring⟩
    have h2 : σ ∈ Submonoid.powers (finRotate (n + 1)) := by
      rw [mem_powers_iff_mem_zpowers, mul_eq_one_iff_eq_inv.1 h1]
      exact inv_mem (pow_mem (Subgroup.mem_zpowers _) r)
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, hk.symm⟩

end Published3.Links.CyclicNumbering
