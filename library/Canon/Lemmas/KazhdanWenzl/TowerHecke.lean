import Canon.Hecke.Tower
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.KazhdanWenzl.TowerRecursion

/-!
# The Hecke homomorphism of a tower

Let `T` be a tower of algebras `A 0 → A 1 → ⋯` in the sense of `KazhdanWenzl.Tower`, with its
idempotents `T.e k` of `A (k + 2)` and the scalar `T.τ` of the relation between neighbouring
idempotents. Carried up the tower, the idempotents give in every level `m` an idempotent for
each pair of neighbouring strands, and for a scalar `q` with `τ (1 + q) ^ 2 = q` the elements
`q - (1 + q) e` satisfy the relations of the Hecke algebra with the quadratic relation
`(g - q) (g + 1) = 0`.

* `KazhdanWenzl.Tower.ePos`: `T.ePos m i` is the idempotent of `A m` on the strands `i + 1` and
  `i + 2`, for `i + 1 < m`; it is zero for other `i`.
* `KazhdanWenzl.Tower.ePos_mul_self`, `KazhdanWenzl.Tower.ePos_comm`,
  `KazhdanWenzl.Tower.ePos_braid`: these elements are idempotent, commute when their positions
  differ by at least two, and satisfy `e e' e - τ e = e' e e' - τ e'` for neighbours.
* `KazhdanWenzl.Tower.compl_ePos`: the tower of the complementary idempotents has the
  complementary elements.
* `KazhdanWenzl.Tower.heckeHom`: the algebra homomorphism from the Hecke algebra on `m` strands
  to `A m` that sends the `i`-th generator to `q - (1 + q) e`, with `e` on the strands `i + 1`
  and `i + 2`.
* `KazhdanWenzl.Tower.heckeHom_incl`: these homomorphisms commute with the inclusions of the
  two towers.
-/

namespace KazhdanWenzl

universe u v

namespace Tower

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]

/-- The idempotent on the last two strands of level `m + 1`: the element `T.e (m - 1)` for
`m ≥ 1`, and zero in level `1`, which has one strand only. -/
def eLast (T : Tower F A) : ∀ m, A (m + 1)
  | 0 => 0
  | m + 1 => T.e m

/-- The idempotent of level `m` on the strands `i + 1` and `i + 2`, the strands being numbered
from `1` to `m`: for `i + 2 = m` it is the idempotent on the last two strands, and for
`i + 2 < m` it is the image of the idempotent of level `m - 1` on the same strands. For
`m < i + 2` it is zero. -/
def ePos (T : Tower F A) : ∀ m, ℕ → A m
  | 0, _ => 0
  | m + 1, i => if i + 1 = m then T.eLast m else T.ι m (T.ePos m i)

/-- There are no idempotents in level `0`. -/
@[simp]
theorem ePos_zero (T : Tower F A) (i : ℕ) : T.ePos 0 i = 0 :=
  rfl

/-- The idempotent on the last two strands of level `m + 2` is `T.e m`. -/
@[simp]
theorem ePos_last (T : Tower F A) (m : ℕ) : T.ePos (m + 1 + 1) m = T.e m := by
  rw [ePos, if_pos rfl, eLast]

/-- Below the last two strands, the idempotents of level `m + 1` are the images of those of
level `m`. -/
theorem ePos_succ_of_ne (T : Tower F A) {m i : ℕ} (h : i + 1 ≠ m) :
    T.ePos (m + 1) i = T.ι m (T.ePos m i) := by
  rw [ePos, if_neg h]

/-- Past the last two strands there is no idempotent: `T.ePos m i = 0` for `m ≤ i + 1`. -/
theorem ePos_eq_zero (T : Tower F A) : ∀ {m i : ℕ}, m ≤ i + 1 → T.ePos m i = 0
  | 0, _, _ => rfl
  | m + 1, i, h => by
    rw [T.ePos_succ_of_ne (by omega), T.ePos_eq_zero (by omega), map_zero]

/-- The elements `T.ePos m i` are idempotent. -/
theorem ePos_mul_self (T : Tower F A) : ∀ m i : ℕ, T.ePos m i * T.ePos m i = T.ePos m i
  | 0, _ => mul_zero _
  | m + 1, i => by
    by_cases h : i + 1 = m
    · subst h
      rw [ePos_last]
      exact T.e_mul_self i
    · rw [T.ePos_succ_of_ne h, ← map_mul, T.ePos_mul_self m i]

/-- Idempotents whose positions differ by at least two commute. -/
theorem ePos_comm (T : Tower F A) :
    ∀ (m : ℕ) {i j : ℕ}, i + 2 ≤ j → T.ePos m i * T.ePos m j = T.ePos m j * T.ePos m i
  | 0, _, _, _ => rfl
  | m + 1, i, j, hij => by
    by_cases hj : j + 1 = m
    · -- `j` is the last position: `m = j + 1`, and `i + 3 ≤ m`
      subst hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [ePos_last, T.ePos_succ_of_ne (by omega), T.ePos_succ_of_ne (by omega)]
      exact T.comm (k + 1) (T.ePos (k + 1) i)
    · by_cases hi : i + 1 = m
      · rw [T.ePos_eq_zero (i := j) (by omega), mul_zero, zero_mul]
      · rw [T.ePos_succ_of_ne hi, T.ePos_succ_of_ne hj, ← map_mul, ← map_mul,
          T.ePos_comm m hij]

/-- Neighbouring idempotents `e`, `e'` of a level satisfy `e e' e - τ e = e' e e' - τ e'`. -/
theorem ePos_braid (T : Tower F A) :
    ∀ (m : ℕ) {i : ℕ}, i + 2 < m →
      T.ePos m i * T.ePos m (i + 1) * T.ePos m i - T.τ • T.ePos m i =
        T.ePos m (i + 1) * T.ePos m i * T.ePos m (i + 1) - T.τ • T.ePos m (i + 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    by_cases hi : i + 2 = m
    · subst hi
      rw [ePos_last, T.ePos_succ_of_ne (by omega), ePos_last]
      exact T.braid i
    · rw [T.ePos_succ_of_ne (by omega), T.ePos_succ_of_ne (by omega), ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, ← map_smul, ← map_sub, ← map_sub,
        T.ePos_braid m (by omega)]

/-- In the tower of the complementary idempotents, the idempotent on the strands `i + 1` and
`i + 2` of level `m` is the complement of that of the tower, for `i + 2 ≤ m`. -/
theorem compl_ePos (T : Tower F A) :
    ∀ {m i : ℕ}, i + 1 < m → T.compl.ePos m i = 1 - T.ePos m i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    by_cases hi : i + 1 = m
    · subst hi
      rw [ePos_last, ePos_last, compl_e]
    · rw [T.compl.ePos_succ_of_ne hi, T.ePos_succ_of_ne hi, compl_ι,
        T.compl_ePos (m := m) (by omega), map_sub, map_one]

/-- For an idempotent `x` of an algebra over a field, the element `g = q - (1 + q) x` satisfies
`g g = (q - 1) g + q`. -/
theorem hecke_quadratic {B : Type*} [Ring B] [Algebra F B] (q : F) {x : B} (hx : x * x = x) :
    (q • (1 : B) - (1 + q) • x) * (q • (1 : B) - (1 + q) • x) =
      (q - 1) • (q • (1 : B) - (1 + q) • x) + algebraMap F B q := by
  rw [Algebra.algebraMap_eq_smul_one]
  have e1 : (q • (1 : B) - (1 + q) • x) * (q • (1 : B) - (1 + q) • x) =
      (q * q) • (1 : B) - (2 * q * (1 + q)) • x + ((1 + q) * (1 + q)) • (x * x) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub]
    module
  rw [e1, hx]
  module

/-- For idempotents `x`, `y` with `x y x - τ x = y x y - τ y` and a scalar `q` with
`τ (1 + q) ^ 2 = q`, the elements `q - (1 + q) x` and `q - (1 + q) y` satisfy the braid
relation. -/
theorem hecke_braid {B : Type*} [Ring B] [Algebra F B] (q τ : F) (hq : τ * (1 + q) ^ 2 = q)
    {x y : B} (hx : x * x = x) (hy : y * y = y)
    (h : x * y * x - τ • x = y * x * y - τ • y) :
    (q • (1 : B) - (1 + q) • x) * (q • (1 : B) - (1 + q) • y) * (q • (1 : B) - (1 + q) • x) =
      (q • (1 : B) - (1 + q) • y) * (q • (1 : B) - (1 + q) • x) *
        (q • (1 : B) - (1 + q) • y) := by
  have e1 : (q • (1 : B) - (1 + q) • x) * (q • (1 : B) - (1 + q) • y) *
      (q • (1 : B) - (1 + q) • x) =
      (q * q * q) • (1 : B) - (q * q * (1 + q)) • (x + y + x) +
        (q * (1 + q) * (1 + q)) • (x * y + y * x + x * x) -
        ((1 + q) * (1 + q) * (1 + q)) • (x * y * x) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub, smul_add]
    module
  have e2 : (q • (1 : B) - (1 + q) • y) * (q • (1 : B) - (1 + q) • x) *
      (q • (1 : B) - (1 + q) • y) =
      (q * q * q) • (1 : B) - (q * q * (1 + q)) • (y + x + y) +
        (q * (1 + q) * (1 + q)) • (y * x + x * y + y * y) -
        ((1 + q) * (1 + q) * (1 + q)) • (y * x * y) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub, smul_add]
    module
  have h' : x * y * x = y * x * y - τ • y + τ • x := by
    rw [← h]
    abel
  have hq' : (1 + q) * (1 + q) * (1 + q) * τ = (1 + q) * q := by
    linear_combination (1 + q) * hq
  have kx : ((1 + q) * (1 + q) * (1 + q)) • (τ • x) = ((1 + q) * q) • x := by
    rw [smul_smul, hq']
  have ky : ((1 + q) * (1 + q) * (1 + q)) • (τ • y) = ((1 + q) * q) • y := by
    rw [smul_smul, hq']
  rw [e1, e2, hx, hy, h', smul_add ((1 + q) * (1 + q) * (1 + q)) (y * x * y - τ • y) (τ • x),
    smul_sub ((1 + q) * (1 + q) * (1 + q)) (y * x * y) (τ • y), kx, ky]
  module

/-- **The Hecke homomorphism of a tower.** For a scalar `q` with `τ (1 + q) ^ 2 = q`, the
algebra homomorphism from the Hecke algebra on `m` strands with the quadratic relation
`(g - q) (g + 1) = 0` to the level `m` of the tower that sends the `i`-th generator to
`q - (1 + q) e`, where `e` is the idempotent on the strands `i + 1` and `i + 2`. -/
noncomputable def heckeHom (T : Tower F A) (q : F) (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) :
    HeckeAlgebraB F (q - 1) q m →ₐ[F] A m :=
  HeckeAlgebraB.lift (q - 1) q (fun i => q • (1 : A m) - (1 + q) • T.ePos m i)
    (fun i => hecke_quadratic q (T.ePos_mul_self m i))
    (fun i j hij => by
      have hj : (j : ℕ) = i + 1 := hij
      have hlt : (i : ℕ) + 2 < m := by
        have := j.isLt
        omega
      simp only [hj]
      exact hecke_braid q T.τ hq (T.ePos_mul_self m i) (T.ePos_mul_self m (i + 1))
        (T.ePos_braid m hlt))
    (fun i j hij => by
      have h := T.ePos_comm m hij
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
      module)

/-- The Hecke homomorphism sends the `i`-th generator to `q - (1 + q) e`, with `e` the
idempotent on the strands `i + 1` and `i + 2`. -/
theorem heckeHom_T (T : Tower F A) (q : F) (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ)
    (i : Fin (m - 1)) :
    T.heckeHom q hq m (HeckeAlgebraB.T (q - 1) q i) = q • (1 : A m) - (1 + q) • T.ePos m i :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- The Hecke homomorphisms of a tower commute with the inclusions: on the Hecke algebra on
`m` strands, the homomorphism of level `m + 1` after the standard inclusion is the inclusion
of the tower after the homomorphism of level `m`. -/
theorem heckeHom_incl (T : Tower F A) (q : F) (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ)
    (x : HeckeAlgebraB F (q - 1) q m) :
    T.heckeHom q hq (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x) =
      T.ι m (T.heckeHom q hq m x) := by
  have key : (T.heckeHom q hq (m + 1)).comp (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m)) =
      (T.ι m).comp (T.heckeHom q hq m) := by
    refine HeckeAlgebraB.algHom_ext (q - 1) q fun i => ?_
    have hi : (i : ℕ) + 1 ≠ m := by
      have := i.isLt
      omega
    rw [AlgHom.comp_apply, AlgHom.comp_apply, HeckeAlgebraB.incl_T, heckeHom_T, heckeHom_T,
      map_sub, map_smul, map_smul, map_one, Fin.val_castLE, T.ePos_succ_of_ne hi]
  exact congrArg (fun f => f x) key

end Tower

end KazhdanWenzl
