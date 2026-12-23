/-
Staircases of a slope on a square lattice of a torus and their chains.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Staircases of a slope

A lattice torus is `ℤ × ℤ` modulo `N ℤ × N ℤ`.  For a slope `α, β` put `l (i, j) = α i - β j`.  The
`b`-th staircase bounds the squares `[i, i+1] × [j, j+1]` on whose corners `l` is at least `b h`,
for `N = 2 h`; it is invariant under `(β N, α N)`, and the translation by `(bN, aN)` carries it to
the staircase `b + 2`.  A square is therefore above the `b`-th staircase after exactly the
translations by `e (bN, aN)` with `e ≥ level b`, and the chains of the staircases and of the bands
between them, pushed to the torus with the powers of `P`, are differences of an antiderivative of
the powers.

* `Gauge.SeifertTorsion.Slope`: a slope with a dual one.
* `Gauge.SeifertTorsion.Slope.level`: the least translation above a staircase.
* `Gauge.SeifertTorsion.Slope.arcCoeff`, `Gauge.SeifertTorsion.Slope.fibreCoeff`,
  `Gauge.SeifertTorsion.Slope.bandCoeff`: the chains.
* `Gauge.SeifertTorsion.Slope.boundary_discCoeff`,
  `Gauge.SeifertTorsion.Slope.boundary_bandCoeff_arc`,
  `Gauge.SeifertTorsion.Slope.boundary_bandCoeff_fibre`:
  staircases are cycles and bound the bands.
-/

open Finset

namespace Gauge.SeifertTorsion

/-- A slope `α, β` with `β` positive and a dual slope. -/
structure Slope where
  /-- The number of turns along the fibre. -/
  α : ℤ
  /-- The number of turns along the circle. -/
  β : ℤ
  /-- The first entry of the dual slope. -/
  a : ℤ
  /-- The second entry of the dual slope. -/
  b : ℤ
  det : α * b - β * a = 1
  β_pos : 0 < β

namespace Slope

variable (s : Slope) {A : Type*} [Ring A]

/-- The power of `P` of the translation by `e (bN, aN)`. -/
def rot (P : A) (e : ℤ) : A := P ^ ((e * s.b) % s.β).toNat

/-- An antiderivative of the powers. -/
def potential (P : A) (t : ℤ) : A := ∑ e ∈ Ico 0 t, s.rot P e - ∑ e ∈ Ico t 0, s.rot P e

/-- The difference of the antiderivative at `t + 1` and `t`. -/
theorem potential_succ (P : A) (t : ℤ) : s.potential P (t + 1) = s.potential P t + s.rot P t := by
  rcases lt_or_ge t 0 with h | h
  · have h1 : Ico t 0 = insert t (Ico (t + 1) 0) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [potential, potential, Ico_eq_empty (a := (0 : ℤ)) (b := t + 1) (by omega),
      Ico_eq_empty (a := (0 : ℤ)) (b := t) (by omega), h1,
      sum_insert (by simp)]
    abel
  · have h1 : Ico 0 (t + 1) = insert t (Ico 0 t) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [potential, potential, Ico_eq_empty (a := t + 1) (b := 0) (by omega),
      Ico_eq_empty (a := t) (b := 0) (by omega), h1, sum_insert (by simp)]
    abel

/-- A ring homomorphism carries the antiderivative to that of the image. -/
theorem map_potential {B : Type*} [Ring B] (f : A →+* B) (P : A) (t : ℤ) :
    f (s.potential P t) = s.potential (f P) t := by
  simp [potential, rot, map_sum]

/-- The antiderivative of the constant `1` is the identity. -/
theorem potential_one (t : ℤ) : s.potential (1 : A) t = t := by
  induction t using Int.induction_on with
  | zero => simp [potential]
  | succ k ih => rw [s.potential_succ, ih]; simp [rot]
  | pred k ih =>
    have h := s.potential_succ (1 : A) (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih, rot, one_pow, ← sub_eq_iff_eq_add] at h
    rw [← h]
    simp

variable {s} {P : A}

/-- Congruent exponents give the same power. -/
theorem pow_toNat_emod_congr (hP : P ^ s.β.toNat = 1) {x : ℕ} {y : ℤ}
    (h : Int.ModEq s.β x y) : P ^ x = P ^ (y % s.β).toNat := by
  have hβ : ((s.β.toNat : ℕ) : ℤ) = s.β := Int.toNat_of_nonneg s.β_pos.le
  rw [pow_eq_pow_mod x hP]
  congr 1
  have h1 : ((x % s.β.toNat : ℕ) : ℤ) = y % s.β := by rw [Int.natCast_mod, hβ, h]
  rw [← h1, Int.toNat_natCast]

/-- The powers of two translations multiply. -/
theorem rot_add (hP : P ^ s.β.toNat = 1) (d e : ℤ) :
    s.rot P (d + e) = s.rot P d * s.rot P e := by
  rw [rot, rot, rot, ← pow_add]
  refine (pow_toNat_emod_congr hP ?_).symm
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ s.β_pos.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ s.β_pos.ne'), add_mul]
  exact (Int.mod_modEq _ _).add (Int.mod_modEq _ _)

/-- A translation multiplies the differences of the antiderivative. -/
theorem potential_add_sub (hP : P ^ s.β.toNat = 1) (d t t' : ℤ) :
    s.potential P (t + d) - s.potential P (t' + d) =
      s.rot P d * (s.potential P t - s.potential P t') := by
  have key : ∀ u, s.potential P (u + d) - s.rot P d * s.potential P u =
      s.potential P d - s.rot P d * s.potential P 0 := by
    intro u
    induction u using Int.induction_on with
    | zero => rw [zero_add]
    | succ k ih =>
      rw [← ih, show (k : ℤ) + 1 + d = k + d + 1 by ring, s.potential_succ, s.potential_succ,
        add_comm (k : ℤ) d, rot_add hP, mul_add]
      abel
    | pred k ih =>
      obtain ⟨u, hu⟩ : ∃ u, u = -(k : ℤ) - 1 := ⟨_, rfl⟩
      rw [← hu, ← ih, show -(k : ℤ) = u + 1 by omega, show u + 1 + d = u + d + 1 by ring,
        s.potential_succ, s.potential_succ, add_comm u d, rot_add hP, mul_add]
      abel
  have h := (key t).trans (key t').symm
  rw [mul_sub, sub_eq_sub_iff_add_eq_add, ← sub_eq_zero] at *
  rw [← h]
  abel

variable (s)

/-- A multiple of `β` translates trivially. -/
theorem rot_β (P : A) : s.rot P s.β = 1 := by simp [rot]

/-- The translation by `(N, 0)` is undone by `P`. -/
theorem mul_rot_neg_α (hP : P ^ s.β.toNat = 1) : P * s.rot P (-s.α) = 1 := by
  rw [rot, ← pow_succ', pow_toNat_emod_congr hP (y := -(s.a * s.β)) ?_]
  · simp
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ s.β_pos.ne')]
  refine ((Int.mod_modEq _ _).add_right 1).trans (congrArg (· % s.β) ?_)
  linear_combination -s.det

variable (h : ℤ)

/-- The least value of `α i - β j` on the corners of a square. -/
def low (x : ℤ × ℤ) : ℤ := s.α * x.1 - s.β * (x.2 + 1) + min s.α 0

/-- The least `e` whose translation `e (2 b h, 2 a h)` carries a square above the staircase `k`. -/
def level (k : ℤ) (x : ℤ × ℤ) : ℤ := -((s.low x - k * h) / (2 * h))

/-- The chain of the staircase `k` on the arcs, the edges from `(i, j)` to `(i + 1, j)`. -/
def arcCoeff (P : A) (k : ℤ) (x : ℤ × ℤ) : A :=
  s.potential P (s.level h k x) - s.potential P (s.level h k (x.1, x.2 - 1))

/-- The chain of the staircase `k` on the edges along the fibre, from `(i, j)` to `(i, j + 1)`. -/
def fibreCoeff (P : A) (k : ℤ) (x : ℤ × ℤ) : A :=
  s.potential P (s.level h k (x.1 - 1, x.2)) - s.potential P (s.level h k x)

/-- The chain of the band from the staircase `k` to the next one, with the sign `-1`. -/
def bandCoeff (P : A) (k : ℤ) (x : ℤ × ℤ) : A :=
  s.potential P (s.level h k x) - s.potential P (s.level h (k + 1) x)

/-- A staircase is a cycle. -/
theorem boundary_discCoeff (P : A) (k i j : ℤ) :
    s.arcCoeff h P k (i - 1, j) - s.arcCoeff h P k (i, j) + s.fibreCoeff h P k (i, j - 1) -
      s.fibreCoeff h P k (i, j) = 0 := by
  simp only [arcCoeff, fibreCoeff]
  abel

/-- The boundary of a band on the arcs. -/
theorem boundary_bandCoeff_arc (P : A) (k : ℤ) (x : ℤ × ℤ) :
    s.bandCoeff h P k x - s.bandCoeff h P k (x.1, x.2 - 1) =
      s.arcCoeff h P k x - s.arcCoeff h P (k + 1) x := by
  simp only [arcCoeff, bandCoeff]
  abel

/-- The boundary of a band on the edges along the fibre. -/
theorem boundary_bandCoeff_fibre (P : A) (k : ℤ) (x : ℤ × ℤ) :
    s.bandCoeff h P k (x.1 - 1, x.2) - s.bandCoeff h P k x =
      s.fibreCoeff h P k x - s.fibreCoeff h P (k + 1) x := by
  simp only [fibreCoeff, bandCoeff]
  abel

variable {s h}

/-- The level after a translation by `(2 h, 0)`. -/
theorem level_add_fst (hh : h ≠ 0) (k i j : ℤ) :
    s.level h k (i + 2 * h, j) = s.level h k (i, j) + -s.α := by
  rw [level, level, show s.low (i + 2 * h, j) - k * h = s.low (i, j) - k * h + s.α * (2 * h) by
    simp only [low]; ring, Int.add_mul_ediv_right _ _ (by omega)]
  ring

/-- The level after a translation by `(0, 2 h)`. -/
theorem level_add_snd (hh : h ≠ 0) (k i j : ℤ) :
    s.level h k (i, j + 2 * h) = s.level h k (i, j) + s.β := by
  rw [level, level, show s.low (i, j + 2 * h) - k * h = s.low (i, j) - k * h + -s.β * (2 * h) by
    simp only [low]; ring, Int.add_mul_ediv_right _ _ (by omega)]
  ring

/-- The level of the staircase `k + 2`. -/
theorem level_add_two (hh : h ≠ 0) (k : ℤ) (x : ℤ × ℤ) :
    s.level h (k + 2) x = s.level h k x + 1 := by
  rw [level, level, show s.low x - (k + 2) * h = s.low x - k * h + -1 * (2 * h) by ring,
    Int.add_mul_ediv_right _ _ (by omega)]
  ring

/-- An arc one turn along the circle further. -/
theorem mul_arcCoeff_add (hh : h ≠ 0) (hP : P ^ s.β.toNat = 1) (k i j : ℤ) :
    P * s.arcCoeff h P k (i + 2 * h, j) = s.arcCoeff h P k (i, j) := by
  simp only [arcCoeff, level_add_fst hh, potential_add_sub hP, ← mul_assoc, s.mul_rot_neg_α hP,
    one_mul]

/-- A square one turn along the circle further. -/
theorem mul_bandCoeff_add (hh : h ≠ 0) (hP : P ^ s.β.toNat = 1) (k i j : ℤ) :
    P * s.bandCoeff h P k (i + 2 * h, j) = s.bandCoeff h P k (i, j) := by
  simp only [bandCoeff, level_add_fst hh, potential_add_sub hP, ← mul_assoc, s.mul_rot_neg_α hP,
    one_mul]

/-- An edge along the fibre one turn along the fibre further. -/
theorem fibreCoeff_add (hh : h ≠ 0) (hP : P ^ s.β.toNat = 1) (k i j : ℤ) :
    s.fibreCoeff h P k (i, j + 2 * h) = s.fibreCoeff h P k (i, j) := by
  simp only [fibreCoeff, level_add_snd hh, potential_add_sub hP, rot_β, one_mul]

/-- A square one turn along the fibre further. -/
theorem bandCoeff_add (hh : h ≠ 0) (hP : P ^ s.β.toNat = 1) (k i j : ℤ) :
    s.bandCoeff h P k (i, j + 2 * h) = s.bandCoeff h P k (i, j) := by
  simp only [bandCoeff, level_add_snd hh, potential_add_sub hP, rot_β, one_mul]

/-- The chain of the staircase `k + 2` on the arcs. -/
theorem arcCoeff_add_two (hh : h ≠ 0) (hP : P ^ s.β.toNat = 1) (k : ℤ) (x : ℤ × ℤ) :
    s.arcCoeff h P (k + 2) x = s.arcCoeff h P k x * s.rot P 1 := by
  have hc : ∀ t, Commute (s.rot P 1) (s.potential P t) := fun t =>
    ((Commute.sum_right _ _ _ fun e _ => Commute.pow_pow (Commute.refl P) _ _).sub_right
      (Commute.sum_right _ _ _ fun e _ => Commute.pow_pow (Commute.refl P) _ _))
  simp only [arcCoeff, level_add_two hh, potential_add_sub hP, ((hc _).sub_right (hc _)).eq]

/-- The chain of the staircase `k + 2` on the edges along the fibre. -/
theorem fibreCoeff_add_two (hh : h ≠ 0) (hP : P ^ s.β.toNat = 1) (k : ℤ) (x : ℤ × ℤ) :
    s.fibreCoeff h P (k + 2) x = s.fibreCoeff h P k x * s.rot P 1 := by
  have hc : ∀ t, Commute (s.rot P 1) (s.potential P t) := fun t =>
    ((Commute.sum_right _ _ _ fun e _ => Commute.pow_pow (Commute.refl P) _ _).sub_right
      (Commute.sum_right _ _ _ fun e _ => Commute.pow_pow (Commute.refl P) _ _))
  simp only [fibreCoeff, level_add_two hh, potential_add_sub hP, ((hc _).sub_right (hc _)).eq]

end Slope

end Gauge.SeifertTorsion
