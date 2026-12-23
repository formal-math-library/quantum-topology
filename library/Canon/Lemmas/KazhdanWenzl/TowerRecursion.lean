import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Towers of algebras with idempotents and partial traces

This file holds the algebra behind the first step of the reconstruction of a tensor category
with the fusion rules of `SL_n` from a Hecke algebra. It is stated for a tower
`A 0 → A 1 → A 2 → ⋯` of algebras over a field `F` and uses no category theory.

In the application `A k` is the algebra of endomorphisms of the `k`-th tensor power of an
object `X`, the map `A k → A (k + 1)` is `f ↦ f ⊗ 𝟙 X`, the element `e k` of `A (k + 2)` is a
fixed idempotent of `X ⊗ X` placed on the last two factors, and `E k : A (k + 1) → A k` is a
partial trace over the last factor.

* `KazhdanWenzl.Tower`: such a tower, with a scalar `τ` for which
  `e e' e - τ e = e' e e' - τ e'` holds for neighbouring idempotents.
* `KazhdanWenzl.Tower.compl`: the tower of the complementary idempotents `1 - e k`.
* `KazhdanWenzl.Tower.Chain`: a chain of idempotents `z k` of `A k`, each below the previous
  one and below the `e`'s, with the scalars `s j` of the compression of `e j` to `z (j + 1)`.
* `KazhdanWenzl.Tower.Chain.step`: `(s (j + 1) - 1) * (s (j + 1) * (1 - s j) - τ) = 0`.
* `KazhdanWenzl.Tower.Chain.recursion`: `s 0 = 0`, `s j ≠ 1` and
  `s (j + 1) * (1 - s j) = τ`.
* `KazhdanWenzl.Tower.Chain.tau_ne_zero`: if the chain stops, `τ ≠ 0`.
* `KazhdanWenzl.Tower.Chain.geom_sum_ne_zero`: if the chain never stops and
  `τ * (1 + q) ^ 2 = q`, then `1 + q + ⋯ + q ^ k ≠ 0` for all `k`; hence `q` is `1` or not a
  root of unity.
-/

namespace KazhdanWenzl

universe u v

/-- A tower of algebras `A 0 → A 1 → ⋯` over a field with idempotents `e k` in `A (k + 2)`
that commute with the image of `A k`, satisfy `e e' e - τ e = e' e e' - τ e'` for neighbours,
and with maps `E k : A (k + 1) → A k` that are linear over `A k` on both sides, send `1` to
`d` and send `e k` to `η`. -/
structure Tower (F : Type u) [Field F] (A : ℕ → Type v) [∀ k, Ring (A k)]
    [∀ k, Algebra F (A k)] where
  /-- The inclusion of a level in the next one. -/
  ι : ∀ k, A k →ₐ[F] A (k + 1)
  /-- The idempotent on the last two strands. -/
  e : ∀ k, A (k + 1 + 1)
  /-- The partial trace over the last strand. -/
  E : ∀ k, A (k + 1) →ₗ[F] A k
  /-- The scalar of the relation between neighbouring idempotents. -/
  τ : F
  /-- The partial trace of the idempotent. -/
  η : F
  /-- The partial trace of the identity. -/
  d : F
  e_mul_self : ∀ k, e k * e k = e k
  comm : ∀ k (x : A k), ι (k + 1) (ι k x) * e k = e k * ι (k + 1) (ι k x)
  braid : ∀ k, ι (k + 1 + 1) (e k) * e (k + 1) * ι (k + 1 + 1) (e k) - τ • ι (k + 1 + 1) (e k) =
    e (k + 1) * ι (k + 1 + 1) (e k) * e (k + 1) - τ • e (k + 1)
  E_mul : ∀ k (x y : A k) (w : A (k + 1)), E k (ι k x * w * ι k y) = x * E k w * y
  E_one : ∀ k, E k 1 = d • (1 : A k)
  E_e : ∀ k, E (k + 1) (e k) = η • (1 : A (k + 1))

namespace Tower

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]

/-- The partial trace of an element of the lower level is `d` times the element. -/
theorem E_ι (T : Tower F A) (k : ℕ) (x : A k) : T.E k (T.ι k x) = T.d • x := by
  have h := T.E_mul k x 1 1
  rw [map_one, mul_one, mul_one, T.E_one, mul_one, mul_smul_comm, mul_one] at h
  exact h

/-- For an idempotent `a`, the elements `1 - a`, `1 - b` satisfy the relation
`x y x - τ x = y x y - τ y` whenever `a`, `b` do. -/
theorem braid_compl {B : Type*} [Ring B] [Algebra F B] {a b : B} {τ : F} (ha : a * a = a)
    (hb : b * b = b) (h : a * b * a - τ • a = b * a * b - τ • b) :
    (1 - a) * (1 - b) * (1 - a) - τ • (1 - a) = (1 - b) * (1 - a) * (1 - b) - τ • (1 - b) := by
  have e1 : (1 - a) * (1 - b) * (1 - a) = 1 - a - b + a * b + b * a - a * b * a - (a - a * a) := by
    noncomm_ring
  have e2 : (1 - b) * (1 - a) * (1 - b) = 1 - a - b + a * b + b * a - b * a * b - (b - b * b) := by
    noncomm_ring
  rw [e1, e2, ha, hb, smul_sub, smul_sub]
  have h' : a * b * a - b * a * b = τ • a - τ • b := by
    calc a * b * a - b * a * b = a * b * a - τ • a + τ • a - b * a * b := by abel
      _ = b * a * b - τ • b + τ • a - b * a * b := by rw [h]
      _ = τ • a - τ • b := by abel
  calc 1 - a - b + a * b + b * a - a * b * a - (a - a) - (τ • (1 : B) - τ • a)
      = 1 - a - b + a * b + b * a - τ • (1 : B) - (a * b * a - b * a * b) - b * a * b + τ • a := by
        abel
    _ = 1 - a - b + a * b + b * a - τ • (1 : B) - (τ • a - τ • b) - b * a * b + τ • a := by
        rw [h']
    _ = 1 - a - b + a * b + b * a - b * a * b - (b - b) - (τ • (1 : B) - τ • b) := by abel

/-- The tower of the complementary idempotents `1 - e k`, with the same `τ` and `d` and with
`d - η` in the place of `η`. -/
def compl (T : Tower F A) : Tower F A where
  ι := T.ι
  e k := 1 - T.e k
  E := T.E
  τ := T.τ
  η := T.d - T.η
  d := T.d
  e_mul_self k := by
    have h := T.e_mul_self k
    calc (1 - T.e k) * (1 - T.e k) = 1 - T.e k - (T.e k - T.e k * T.e k) := by noncomm_ring
      _ = 1 - T.e k := by rw [h, sub_self, sub_zero]
  comm k x := by rw [mul_sub, sub_mul, mul_one, one_mul, T.comm]
  braid k := by
    rw [map_sub, map_one]
    exact braid_compl ((map_mul _ _ _).symm.trans (congrArg _ (T.e_mul_self k)))
      (T.e_mul_self (k + 1)) (T.braid k)
  E_mul := T.E_mul
  E_one := T.E_one
  E_e k := by rw [map_sub, T.E_one, T.E_e, sub_smul]

@[simp] theorem compl_e (T : Tower F A) (k : ℕ) : T.compl.e k = 1 - T.e k := rfl
@[simp] theorem compl_ι (T : Tower F A) : T.compl.ι = T.ι := rfl
@[simp] theorem compl_E (T : Tower F A) : T.compl.E = T.E := rfl
@[simp] theorem compl_τ (T : Tower F A) : T.compl.τ = T.τ := rfl
@[simp] theorem compl_η (T : Tower F A) : T.compl.η = T.d - T.η := rfl
@[simp] theorem compl_d (T : Tower F A) : T.compl.d = T.d := rfl

/-- The algebraic identity behind the recursion. In a ring `B` let `a ≤ p` and `a ≤ e` be
idempotents (`a p = a = p a`, `a e = a = e a`), `b` an idempotent commuting with `p`, `z ≤ a`
an idempotent different from `a`, and suppose `p e p = t p + (1 - t) a`,
`a b a = t' a + (1 - t') z` and `e b e - τ e = b e b - τ b`. Then
`(t' - 1) (t' (1 - t) - τ) = 0`. -/
theorem step_aux {B : Type*} [Ring B] [Algebra F B] {a p e b z : B} {τ t t' : F}
    (haa : a * a = a) (hae : a * e = a) (hea : e * a = a) (hap : a * p = a) (hpa : p * a = a)
    (hpb : p * b = b * p) (hbb : b * b = b) (hza : z * a = z) (haz : a * z = z)
    (hzz : z * z = z) (hne : a ≠ z)
    (hpep : p * e * p = t • p + (1 - t) • a) (haba : a * b * a = t' • a + (1 - t') • z)
    (hbr : e * b * e - τ • e = b * e * b - τ • b) :
    (t' - 1) * (t' * (1 - t) - τ) = 0 := by
  -- sandwich the relation between `a` and `a`
  have h1 : a * (e * b * e - τ • e) * a = a * b * a - τ • a := by
    calc a * (e * b * e - τ • e) * a = (a * e) * b * (e * a) - τ • ((a * e) * a) := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = a * b * a - τ • a := by rw [hae, hea, haa]
  have h2 : a * b * e * b * a = t • (a * b * a) + (1 - t) • (a * b * a * (a * b * a)) := by
    have e1 : a * b * e * b * a = a * b * (p * e * p) * b * a := by
      calc a * b * e * b * a = (a * p) * b * e * b * (p * a) := by rw [hap, hpa]
        _ = a * (p * b) * e * (b * p) * a := by simp only [mul_assoc]
        _ = a * (b * p) * e * (p * b) * a := by rw [hpb]
        _ = a * b * (p * e * p) * b * a := by simp only [mul_assoc]
    have e2 : a * b * p * b * a = a * b * a := by
      calc a * b * p * b * a = a * (b * p) * b * a := by simp only [mul_assoc]
        _ = a * (p * b) * b * a := by rw [hpb]
        _ = (a * p) * (b * b) * a := by simp only [mul_assoc]
        _ = a * b * a := by rw [hap, hbb]
    rw [e1, hpep]
    calc a * b * (t • p + (1 - t) • a) * b * a
        = t • (a * b * p * b * a) + (1 - t) • (a * b * a * b * a) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = t • (a * b * a) + (1 - t) • (a * b * a * (a * b * a)) := by
          rw [e2]
          congr 2
          calc a * b * a * b * a = a * b * (a * a) * b * a := by rw [haa]
            _ = a * b * a * (a * b * a) := by simp only [mul_assoc]
  have h3 : a * (b * e * b - τ • b) * a = a * b * e * b * a - τ • (a * b * a) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hsq : (t' • a + (1 - t') • z) * (t' • a + (1 - t') • z) =
      (t' * t') • a + (1 - t' * t') • z := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, haa, haz, hza, hzz]
    module
  have key : a * b * a - τ • a =
      t • (a * b * a) + (1 - t) • (a * b * a * (a * b * a)) - τ • (a * b * a) := by
    rw [← h1, hbr, h3, h2]
  rw [haba, hsq] at key
  -- compare the coefficients of `a - z`
  have l1 : a * (a - z) = a - z := by rw [mul_sub, haa, haz]
  have l2 : z * (a - z) = 0 := by rw [mul_sub, hza, hzz, sub_self]
  have hk := congrArg (fun x => x * (a - z)) key
  simp only [add_mul, sub_mul, smul_mul_assoc, l1, l2, smul_zero, add_zero] at hk
  have hcoef : ((t' - 1) * (t' * (1 - t) - τ)) • (a - z) = 0 := by
    calc ((t' - 1) * (t' * (1 - t) - τ)) • (a - z)
        = (t • t' • (a - z) + (1 - t) • (t' * t') • (a - z) - τ • t' • (a - z)) -
            (t' • (a - z) - τ • (a - z)) := by module
      _ = 0 := by rw [hk, sub_self]
  rcases smul_eq_zero.1 hcoef with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) hne

/-- A chain of idempotents in a tower: `z k` in `A k` with `z 1 = 1`, `z 2 = e 0`,
`z (k + 1) ≤ ι (z k)` and `z (k + 2) ≤ e k`, such that for `j < N` the compression of `e j` to
`ι (z (j + 1))` is `s j • ι (z (j + 1)) + (1 - s j) • z (j + 2)`. The `z k` with `k ≤ N` are
not zero, and `ι (z (j + 2)) ≠ z (j + 3)` for `j + 1 < N`. In the application `z k` is the
projection of the `k`-th tensor power onto its antisymmetric, or symmetric, part. -/
structure Chain (T : Tower F A) (N : ℕ) where
  /-- The idempotents. -/
  z : ∀ k, A k
  /-- The scalars of the compressions. -/
  s : ℕ → F
  z_one : z 1 = 1
  z_two : z 2 = T.e 0
  e_ne_one : T.e 0 ≠ 1
  idem : ∀ k, z k * z k = z k
  le_ι : ∀ k, z (k + 1) * T.ι k (z k) = z (k + 1) ∧ T.ι k (z k) * z (k + 1) = z (k + 1)
  le_e : ∀ k, z (k + 1 + 1) * T.e k = z (k + 1 + 1) ∧ T.e k * z (k + 1 + 1) = z (k + 1 + 1)
  corner : ∀ j, j < N → T.ι (j + 1) (z (j + 1)) * T.e j * T.ι (j + 1) (z (j + 1)) =
    s j • T.ι (j + 1) (z (j + 1)) + (1 - s j) • z (j + 1 + 1)
  ne_zero : ∀ k, 1 ≤ k → k ≤ N → z k ≠ 0
  ι_ne : ∀ j, j + 1 < N → T.ι (j + 1 + 1) (z (j + 1 + 1)) ≠ z (j + 1 + 1 + 1)

namespace Chain

variable {T : Tower F A} {N : ℕ}

/-- The first scalar of a chain is `0`. -/
theorem s_zero (c : T.Chain N) (hN : 0 < N) : c.s 0 = 0 := by
  have h := c.corner 0 hN
  rw [c.z_one, map_one, one_mul, mul_one, c.z_two] at h
  have h' : c.s 0 • (1 - T.e 0) = 0 := by
    calc c.s 0 • (1 - T.e 0)
        = c.s 0 • (1 : A (0 + 1 + 1)) + (1 - c.s 0) • T.e 0 - T.e 0 := by module
      _ = 0 := by rw [← h, sub_self]
  rcases smul_eq_zero.1 h' with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.1 h0).symm c.e_ne_one

/-- The partial trace of the corner relation: `η z = s d z + (1 - s) E z'`. -/
theorem trace_corner (c : T.Chain N) {j : ℕ} (hj : j < N) :
    T.η • c.z (j + 1) = (c.s j * T.d) • c.z (j + 1) +
      (1 - c.s j) • T.E (j + 1) (c.z (j + 1 + 1)) := by
  have h := congrArg (T.E (j + 1)) (c.corner j hj)
  rw [T.E_mul, T.E_e, map_add, map_smul, map_smul, T.E_ι, mul_smul_comm, mul_one,
    smul_mul_assoc, c.idem, smul_smul] at h
  exact h

/-- No scalar of a chain is `1`, if the partial traces of `1` and of `e` differ. -/
theorem s_ne_one (c : T.Chain N) (hηd : T.η ≠ T.d) {j : ℕ} (hj : j < N) : c.s j ≠ 1 := by
  intro h1
  have h := c.trace_corner hj
  rw [h1, one_mul, sub_self, zero_smul, add_zero] at h
  have h' : (T.η - T.d) • c.z (j + 1) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h' with h0 | h0
  · exact hηd (sub_eq_zero.1 h0)
  · exact c.ne_zero (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj h0

/-- The quadratic relation between consecutive scalars of a chain. -/
theorem step (c : T.Chain N) {j : ℕ} (hj : j + 1 < N) :
    (c.s (j + 1) - 1) * (c.s (j + 1) * (1 - c.s j) - T.τ) = 0 := by
  have hj' : j < N := Nat.lt_of_succ_lt hj
  refine step_aux (a := T.ι (j + 1 + 1) (c.z (j + 1 + 1)))
    (p := T.ι (j + 1 + 1) (T.ι (j + 1) (c.z (j + 1)))) (e := T.ι (j + 1 + 1) (T.e j))
    (b := T.e (j + 1)) (z := c.z (j + 1 + 1 + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_mul, c.idem]
  · rw [← map_mul, (c.le_e j).1]
  · rw [← map_mul, (c.le_e j).2]
  · rw [← map_mul, (c.le_ι (j + 1)).1]
  · rw [← map_mul, (c.le_ι (j + 1)).2]
  · exact T.comm (j + 1) (c.z (j + 1))
  · exact T.e_mul_self (j + 1)
  · exact (c.le_ι (j + 1 + 1)).1
  · exact (c.le_ι (j + 1 + 1)).2
  · exact c.idem _
  · exact c.ι_ne j hj
  · rw [← map_mul, ← map_mul, c.corner j hj', map_add, map_smul, map_smul]
  · exact c.corner (j + 1) hj
  · exact T.braid j

/-- The recursion for the scalars of a chain: `s (j + 1) * (1 - s j) = τ`. -/
theorem recursion (c : T.Chain N) (hηd : T.η ≠ T.d) {j : ℕ} (hj : j + 1 < N) :
    c.s (j + 1) * (1 - c.s j) = T.τ := by
  rcases mul_eq_zero.1 (c.step hj) with h | h
  · exact absurd (sub_eq_zero.1 h) (c.s_ne_one hηd hj)
  · exact sub_eq_zero.1 h

/-- If `τ = 0`, all scalars of a chain vanish. -/
theorem s_eq_zero_of_tau (c : T.Chain N) (hηd : T.η ≠ T.d) (hτ : T.τ = 0) :
    ∀ j, j < N → c.s j = 0 := by
  intro j
  induction j with
  | zero => exact fun h => c.s_zero h
  | succ j ih =>
    intro hj
    have h := c.recursion hηd hj
    rw [ih (Nat.lt_of_succ_lt hj), sub_zero, mul_one, hτ] at h
    exact h

/-- If a chain stops, that is `z (N + 1) = 0` with `N ≥ 1`, then `η = s (N - 1) * d`. -/
theorem eta_eq (c : T.Chain (N + 1)) (hz : c.z (N + 1 + 1) = 0) :
    T.η = c.s N * T.d := by
  have h := c.trace_corner (Nat.lt_succ_self N)
  rw [hz, map_zero, smul_zero, add_zero] at h
  have h' : (T.η - c.s N * T.d) • c.z (N + 1) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h' with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (c.ne_zero (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) le_rfl)

/-- If a chain stops and the partial trace `η` of the idempotent is neither `0` nor the
partial trace `d` of `1`, then `τ ≠ 0`. -/
theorem tau_ne_zero (c : T.Chain (N + 1)) (hz : c.z (N + 1 + 1) = 0) (hη : T.η ≠ 0)
    (hηd : T.η ≠ T.d) : T.τ ≠ 0 := by
  intro hτ
  apply hη
  rw [c.eta_eq hz, c.s_eq_zero_of_tau hηd hτ N (Nat.lt_succ_self N), zero_mul]

/-- For a chain that never stops and `q` with `τ * (1 + q) ^ 2 = q`: the scalars are
`s j = q [j] / ((1 + q) [j + 1])` and `[j + 1] ≠ 0`, where `[k] = 1 + q + ⋯ + q ^ (k - 1)`. -/
theorem s_mul_geom_sum (c : ∀ N, T.Chain N) (hc : ∀ N j, (c N).s j = (c (j + 1)).s j)
    (hηd : T.η ≠ T.d) (q : F) (hq : T.τ * (1 + q) ^ 2 = q) (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), q ^ i) ≠ 0 ∧
      (c (j + 1)).s j * ((1 + q) * ∑ i ∈ Finset.range (j + 1), q ^ i) =
        q * ∑ i ∈ Finset.range j, q ^ i := by
  have hq1 : (1 + q) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, mul_zero] at hq
    rw [← hq, add_zero] at h
    exact one_ne_zero h
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [(c 1).s_zero Nat.one_pos]
    simp
  | succ j ih =>
    obtain ⟨hu, hs⟩ := ih
    have hrec := (c (j + 1 + 1)).recursion hηd (Nat.lt_succ_self (j + 1))
    rw [hc (j + 1 + 1) j] at hrec
    have hs1 : (c (j + 1)).s j ≠ 1 := (c (j + 1)).s_ne_one hηd (Nat.lt_succ_self j)
    have hb : ∑ i ∈ Finset.range (j + 1), q ^ i = q * ∑ i ∈ Finset.range j, q ^ i + 1 :=
      geom_sum_succ
    have hcc : ∑ i ∈ Finset.range (j + 1 + 1), q ^ i =
        q * ∑ i ∈ Finset.range (j + 1), q ^ i + 1 := geom_sum_succ
    generalize (c (j + 1)).s j = s at hs hs1 hrec
    generalize (c (j + 1 + 1)).s (j + 1) = s' at hrec
    generalize ∑ i ∈ Finset.range j, q ^ i = a at hs hb
    generalize ∑ i ∈ Finset.range (j + 1), q ^ i = b at hu hs hb hcc
    generalize ∑ i ∈ Finset.range (j + 1 + 1), q ^ i = c' at hcc
    -- `(1 - s) (1 + q) [j + 1] = [j + 2]`
    have h1 : (1 - s) * ((1 + q) * b) = c' := by
      linear_combination (-1 : F) * hs - hcc + hb
    have hu' : c' ≠ 0 := by
      rw [← h1]
      exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hs1)) (mul_ne_zero hq1 hu)
    refine ⟨hu', ?_⟩
    linear_combination (-s' * (1 + q)) * h1 + ((1 + q) ^ 2 * b) * hrec + b * hq

/-- For a chain that never stops and `q` with `τ * (1 + q) ^ 2 = q`, no sum
`1 + q + ⋯ + q ^ k` vanishes. -/
theorem geom_sum_ne_zero (c : ∀ N, T.Chain N) (hc : ∀ N j, (c N).s j = (c (j + 1)).s j)
    (hηd : T.η ≠ T.d) (q : F) (hq : T.τ * (1 + q) ^ 2 = q) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), q ^ i) ≠ 0 :=
  (s_mul_geom_sum c hc hηd q hq k).1

end Chain

end Tower

end KazhdanWenzl
