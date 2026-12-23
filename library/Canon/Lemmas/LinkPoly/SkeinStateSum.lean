/-
Kauffman and Jones state sums over Boolean states: one index, complementary states, more circles.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# State sums over Boolean states: one crossing, complementary states, additional circles

The Kauffman and Jones state sums of a link diagram with `n` crossings are sums over the
functions `s : Fin n → Bool`, the states, of monomials with exponents read from the state and
from a circle count `nc s`; the Jones sum is taken at a unit `x` of a commutative ring and
carries a further monomial read from the signs of the crossings.  This file proves identities
between such sums for arbitrary circle counts and signs.  Nothing about diagrams is used, so the
results can be quoted where the definitions of the Kauffman bracket and of the Jones polynomial
cannot be imported.

## One crossing

The sums are split at one index `c`, the other indices being listed by an injection
`e : Fin n' → Fin n`:

* the Kauffman sum is `a` times the sum over the states with `false` at `c` plus `b` times the
  sum over the states with `true` at `c`, and the two weights are exchanged when the circle count
  is composed with the change of the state at `c`;
* three Jones sums satisfy the skein relation `x⁻¹ ^ 2 * V₊ - x ^ 2 * V₋ = (x - x⁻¹) * V₀` when
  their data are related as the data of the three diagrams of a skein triple are: the index `c`
  carries the sign `1` in the first sum and `-1` in the second, the circle count of the second
  sum is that of the first with the state changed at `c`, and the third sum runs over the states
  on the remaining indices, with the circle count of the first sum at the states that are `false`
  at `c`.

## Complementary states and additional circles

* When the circle count is precomposed with the complement `s ↦ !s` of states and the signs are
  reversed, which is what the passage to the mirror image does, `x` is replaced by `x⁻¹`.
* When a constant is added to a positive circle count, which is what additional components
  without crossings do, the sum is multiplied by a power of `-x - x⁻¹`.

## Main results

* `StateSum.extendState`: a state on the remaining indices extended by a value at `c`.
* `StateSum.sum_eq_sum_extendState_add`: a sum over all states, split by the value at `c`.
* `StateSum.sum_bracket_expand`, `StateSum.sum_bracket_expand_update`: the expansion of a Kauffman
  state sum at one index, and the same after the circle count is composed with the change of the
  state at that index.
* `StateSum.sum_jones_skein`: the skein relation.
* `StateSum.compl`: complementing states, as a permutation.
* `StateSum.sum_jones_compl`: the Jones sum of the complementary data at `x` is the Jones sum
  at `x⁻¹`.
* `StateSum.sum_jones_add_const`: `k` more circles in every state multiply the Jones sum by
  `(-x - x⁻¹) ^ k`.
-/

namespace StateSum

open Finset

section OneIndex

variable {n n' : ℕ} {e : Fin n' → Fin n} {c : Fin n}

/-- A sum over all indices is the sum over the indices other than `c`, listed by `e`, plus the
term at `c`. -/
theorem sum_eq_sum_comp_add {M : Type*} [AddCommMonoid M] (he : Function.Injective e)
    (hc : ∀ j, e j ≠ c) (hsurj : ∀ i, i ≠ c → ∃ j, e j = i) (f : Fin n → M) :
    ∑ i, f i = ∑ j, f (e j) + f c := by
  have h : univ.erase c = univ.map ⟨e, he⟩ := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact hsurj i hi
    · rintro ⟨j, rfl⟩
      exact hc j
  rw [← sum_erase_add univ f (mem_univ c), h, sum_map]
  rfl

/-- The indices with a property are those among the indices other than `c`, listed by `e`,
and possibly `c`. -/
theorem card_filter_eq_card_filter_comp_add (he : Function.Injective e) (hc : ∀ j, e j ≠ c)
    (hsurj : ∀ i, i ≠ c → ∃ j, e j = i) (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun j => p (e j)).card + if p c then 1 else 0 := by
  rw [card_filter, card_filter, sum_eq_sum_comp_add he hc hsurj]

/-- The state with the value `b` at the index outside the range of `e` and the values of `t` at
the other indices. -/
noncomputable def extendState (e : Fin n' → Fin n) (b : Bool) (t : Fin n' → Bool) : Fin n → Bool :=
  Function.extend e t fun _ => b

/-- The extended state has the values of the given state on the range of `e`. -/
theorem extendState_apply (he : Function.Injective e) (b : Bool) (t : Fin n' → Bool)
    (j : Fin n') : extendState e b t (e j) = t j :=
  he.extend_apply _ _ _

/-- The extended state has the chosen value at the index outside the range of `e`. -/
theorem extendState_self (hc : ∀ j, e j ≠ c) (b : Bool) (t : Fin n' → Bool) :
    extendState e b t c = b :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hc j hj

/-- A sum over all states is the sum over the states with the value `false` at `c` plus the sum
over the states with the value `true` at `c`, both indexed by the states on the other indices. -/
theorem sum_eq_sum_extendState_add {M : Type*} [AddCommMonoid M] (he : Function.Injective e)
    (hc : ∀ j, e j ≠ c) (hsurj : ∀ i, i ≠ c → ∃ j, e j = i) (G : (Fin n → Bool) → M) :
    ∑ s, G s = ∑ t : Fin n' → Bool, G (extendState e false t) +
      ∑ t : Fin n' → Bool, G (extendState e true t) := by
  have hbij : Function.Bijective fun p : Bool × (Fin n' → Bool) => extendState e p.1 p.2 := by
    constructor
    · rintro ⟨b, t⟩ ⟨b', t'⟩ h
      have h1 : b = b' := by
        have h' : extendState e b t c = extendState e b' t' c := congrFun h c
        rwa [extendState_self hc, extendState_self hc] at h'
      have h2 : t = t' := funext fun j => by
        have h' : extendState e b t (e j) = extendState e b' t' (e j) := congrFun h (e j)
        rwa [extendState_apply he, extendState_apply he] at h'
      rw [h1, h2]
    · intro s
      refine ⟨(s c, fun j => s (e j)), funext fun i => ?_⟩
      by_cases hi : i = c
      · subst hi
        exact extendState_self hc _ _
      · obtain ⟨j, rfl⟩ := hsurj i hi
        exact extendState_apply he _ _ j
  rw [← Fintype.sum_bijective _ hbij (fun p => G (extendState e p.1 p.2)) G fun _ => rfl,
    Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

/-- The indices at which an extended state takes a given value are those of the given state,
and `c` if the chosen value is that value. -/
theorem card_filter_extendState (he : Function.Injective e) (hc : ∀ j, e j ≠ c)
    (hsurj : ∀ i, i ≠ c → ∃ j, e j = i) (b v : Bool) (t : Fin n' → Bool) :
    (univ.filter fun i => extendState e b t i = v).card =
      (univ.filter fun j => t j = v).card + if b = v then 1 else 0 := by
  rw [card_filter_eq_card_filter_comp_add he hc hsurj, extendState_self hc]
  exact congrArg (· + _) (congrArg card (filter_congr fun j _ => by rw [extendState_apply he]))

/-- Changing an extended state at `c` gives the extension by the other value. -/
theorem update_extendState (he : Function.Injective e) (hc : ∀ j, e j ≠ c)
    (hsurj : ∀ i, i ≠ c → ∃ j, e j = i) (b : Bool) (t : Fin n' → Bool) :
    Function.update (extendState e b t) c (!extendState e b t c) = extendState e (!b) t := by
  funext i
  by_cases hi : i = c
  · subst hi
    rw [Function.update_self, extendState_self hc, extendState_self hc]
  · rw [Function.update_of_ne hi]
    obtain ⟨j, rfl⟩ := hsurj i hi
    rw [extendState_apply he, extendState_apply he]

/-- **Expansion of a Kauffman state sum at one index.**  Let `e` list the indices other than `c`,
and let `ncA` and `ncB` be the circle count `nc` of the states that are `false` at `c` and of
those that are `true` at `c`.  The sum over all states of `a ^ i * b ^ j * w k`, for a state
with `i` values `false`, `j` values `true` and circle count `k`, is `a` times the sum for `ncA`
plus `b` times the sum for `ncB`. -/
theorem sum_bracket_expand {R : Type*} [CommRing R] (a b : R) (w : ℕ → R)
    (he : Function.Injective e) (hc : ∀ j, e j ≠ c) (hsurj : ∀ i, i ≠ c → ∃ j, e j = i)
    (nc : (Fin n → Bool) → ℕ) (ncA ncB : (Fin n' → Bool) → ℕ)
    (hA : ∀ s, s c = false → nc s = ncA fun j => s (e j))
    (hB : ∀ s, s c = true → nc s = ncB fun j => s (e j)) :
    ∑ s : Fin n → Bool, a ^ (univ.filter fun i => s i = false).card *
        b ^ (univ.filter fun i => s i = true).card * w (nc s) =
      a * ∑ t : Fin n' → Bool, a ^ (univ.filter fun j => t j = false).card *
          b ^ (univ.filter fun j => t j = true).card * w (ncA t) +
        b * ∑ t : Fin n' → Bool, a ^ (univ.filter fun j => t j = false).card *
          b ^ (univ.filter fun j => t j = true).card * w (ncB t) := by
  have hXA : ∀ t, nc (extendState e false t) = ncA t := fun t => by
    rw [hA _ (extendState_self hc false t)]
    exact congrArg ncA (funext fun j => extendState_apply he false t j)
  have hXB : ∀ t, nc (extendState e true t) = ncB t := fun t => by
    rw [hB _ (extendState_self hc true t)]
    exact congrArg ncB (funext fun j => extendState_apply he true t j)
  rw [sum_eq_sum_extendState_add he hc hsurj, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) (sum_congr rfl fun t _ => ?_)
  · rw [card_filter_extendState he hc hsurj, card_filter_extendState he hc hsurj, hXA,
      if_pos rfl, if_neg Bool.false_ne_true, add_zero, pow_succ]
    ring
  · rw [card_filter_extendState he hc hsurj, card_filter_extendState he hc hsurj, hXB,
      if_pos rfl, if_neg (by decide), add_zero, pow_succ]
    ring

/-- **Expansion of a Kauffman state sum after a crossing change.**  If the circle count `ncM` is
the circle count `nc` with the state changed at `c`, the roles of `a` and `b` in the expansion
at `c` are exchanged: the sum for `ncM` is `b` times the sum for `ncA` plus `a` times the sum
for `ncB`. -/
theorem sum_bracket_expand_update {R : Type*} [CommRing R] (a b : R) (w : ℕ → R)
    (he : Function.Injective e) (hc : ∀ j, e j ≠ c) (hsurj : ∀ i, i ≠ c → ∃ j, e j = i)
    (nc ncM : (Fin n → Bool) → ℕ) (ncA ncB : (Fin n' → Bool) → ℕ)
    (hncM : ∀ s, ncM s = nc (Function.update s c (!s c)))
    (hA : ∀ s, s c = false → nc s = ncA fun j => s (e j))
    (hB : ∀ s, s c = true → nc s = ncB fun j => s (e j)) :
    ∑ s : Fin n → Bool, a ^ (univ.filter fun i => s i = false).card *
        b ^ (univ.filter fun i => s i = true).card * w (ncM s) =
      b * ∑ t : Fin n' → Bool, a ^ (univ.filter fun j => t j = false).card *
          b ^ (univ.filter fun j => t j = true).card * w (ncA t) +
        a * ∑ t : Fin n' → Bool, a ^ (univ.filter fun j => t j = false).card *
          b ^ (univ.filter fun j => t j = true).card * w (ncB t) := by
  have key : ∀ (v : Bool) (s : Fin n → Bool) (j : Fin n'),
      Function.update s c v (e j) = s (e j) := fun v s j => Function.update_of_ne (hc j) _ _
  rw [sum_bracket_expand a b w he hc hsurj ncM ncB ncA, add_comm]
  · intro s hs
    rw [hncM, hs, Bool.not_false, hB _ (Function.update_self c true s)]
    exact congrArg ncB (funext fun j => key true s j)
  · intro s hs
    rw [hncM, hs, Bool.not_true, hA _ (Function.update_self c false s)]
    exact congrArg ncA (funext fun j => key false s j)

/-- **The skein relation of the Jones state sum.**  Let `c` be an index with sign `1`, let the
signs `sgM` be the signs `sg` with the sign at `c` reversed and the circle count `ncM` be the
circle count `nc` with the state changed at `c`; let `e` list the indices other than `c`, and let
`sgZ` and `ncZ` be the signs at these indices and the circle count `nc` of the states that are
`false` at `c`.  Then the three Jones state sums at a unit `x` satisfy
`x⁻¹ ^ 2 * V₊ - x ^ 2 * V₋ = (x - x⁻¹) * V₀`. -/
theorem sum_jones_skein {R : Type*} [CommRing R] (x : Rˣ) (he : Function.Injective e)
    (hc : ∀ j, e j ≠ c) (hsurj : ∀ i, i ≠ c → ∃ j, e j = i) (sg sgM : Fin n → ℤ)
    (sgZ : Fin n' → ℤ) (nc ncM : (Fin n → Bool) → ℕ) (ncZ : (Fin n' → Bool) → ℕ)
    (hpos : sg c = 1) (hMc : sgM c = -sg c) (hM : ∀ i, i ≠ c → sgM i = sg i)
    (hZ : ∀ j, sgZ j = sg (e j)) (hncM : ∀ s, ncM s = nc (Function.update s c (!s c)))
    (hncZ : ∀ s, s c = false → nc s = ncZ fun j => s (e j)) :
    ((x⁻¹ : Rˣ) : R) ^ 2 * ((-1) ^ n * (x : R) ^ (univ.filter fun i => sg i = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun i => sg i = -1).card) *
        ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun i => s i = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc s - 1)) -
      (x : R) ^ 2 * ((-1) ^ n * (x : R) ^ (univ.filter fun i => sgM i = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun i => sgM i = -1).card) *
        ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun i => s i = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (ncM s - 1)) =
      ((x : R) - ((x⁻¹ : Rˣ) : R)) * ((-1) ^ n' *
        (x : R) ^ (univ.filter fun j => sgZ j = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun j => sgZ j = -1).card) *
        ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (ncZ t - 1)) := by
  have hn : n = n' + 1 := by
    have h := sum_eq_sum_comp_add he hc hsurj fun _ => (1 : ℕ)
    simpa using h
  obtain rfl : sgZ = fun j => sg (e j) := funext hZ
  -- the signs
  have hp : (univ.filter fun i => sg i = 1).card =
      (univ.filter fun j => sg (e j) = 1).card + 1 := by
    rw [card_filter_eq_card_filter_comp_add he hc hsurj, if_pos hpos]
  have hm : (univ.filter fun i => sg i = -1).card =
      (univ.filter fun j => sg (e j) = -1).card := by
    rw [card_filter_eq_card_filter_comp_add he hc hsurj, if_neg (by rw [hpos]; decide), add_zero]
  have hpM : (univ.filter fun i => sgM i = 1).card =
      (univ.filter fun j => sg (e j) = 1).card := by
    rw [card_filter_eq_card_filter_comp_add he hc hsurj,
      if_neg (by rw [hMc, hpos]; decide), add_zero]
    exact congrArg card (filter_congr fun j _ => by rw [hM _ (hc j)])
  have hmM : (univ.filter fun i => sgM i = -1).card =
      (univ.filter fun j => sg (e j) = -1).card + 1 := by
    rw [card_filter_eq_card_filter_comp_add he hc hsurj, if_pos (by rw [hMc, hpos])]
    exact congrArg (· + 1) (congrArg card (filter_congr fun j _ => by rw [hM _ (hc j)]))
  -- the states
  have htrue : ∀ (b : Bool) (t : Fin n' → Bool),
      (univ.filter fun i => extendState e b t i = true).card =
        (univ.filter fun j => t j = true).card + if b = true then 1 else 0 := fun b t =>
    card_filter_extendState he hc hsurj b true t
  have hflip := update_extendState he hc hsurj
  have hX : ∀ t, nc (extendState e false t) = ncZ t := by
    intro t
    rw [hncZ _ (extendState_self hc false t)]
    exact congrArg ncZ (funext fun j => extendState_apply he false t j)
  have hP : ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun i => s i = true).card *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc s - 1) =
      ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (ncZ t - 1) +
        (x : R) * ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc (extendState e true t) - 1) := by
    rw [sum_eq_sum_extendState_add he hc hsurj, mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) (sum_congr rfl fun t _ => ?_)
    · rw [htrue, hX, if_neg Bool.false_ne_true, add_zero]
    · rw [htrue, if_pos rfl, pow_succ]
      ring
  have hMs : ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun i => s i = true).card *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (ncM s - 1) =
      ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc (extendState e true t) - 1) +
        (x : R) * ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (ncZ t - 1) := by
    rw [sum_eq_sum_extendState_add he hc hsurj, mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) (sum_congr rfl fun t _ => ?_)
    · rw [htrue, hncM, hflip, if_neg Bool.false_ne_true, add_zero, Bool.not_false]
    · rw [htrue, hncM, hflip, if_pos rfl, Bool.not_true, hX, pow_succ]
      ring
  have huv : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  rw [hP, hMs, hp, hm, hpM, hmM]
  generalize ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
    (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (ncZ t - 1) = X
  generalize ∑ t : Fin n' → Bool, (x : R) ^ (univ.filter fun j => t j = true).card *
    (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc (extendState e true t) - 1) = W
  subst hn
  generalize (x : R) = u at huv ⊢
  generalize ((x⁻¹ : Rˣ) : R) = v at huv ⊢
  linear_combination ((-1) ^ (n' + 1) * u ^ (univ.filter fun j => sg (e j) = 1).card *
    v ^ (2 * (univ.filter fun j => sg (e j) = -1).card) * X * (v - u * (u * v + 1))) * huv

end OneIndex

section Complement

variable {n : ℕ}

/-- Complementing a Boolean state, as a permutation of the states. -/
def compl (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  (Equiv.refl (Fin n)).arrowCongr Equiv.boolNot

/-- The complementary state, as a function. -/
theorem compl_eq (s : Fin n → Bool) : compl n s = fun c => !s c := rfl

/-- The crossings with a given value in the complementary state are those with the other value
in the state. -/
theorem filter_compl (s : Fin n → Bool) (b : Bool) :
    (univ.filter fun c => compl n s c = b) = univ.filter fun c => s c = !b := by
  ext c
  simp only [mem_filter, mem_univ, true_and]
  show (!s c) = b ↔ s c = !b
  generalize s c = v
  cases v <;> cases b <;> decide

/-- Every crossing has one of the two values in a state. -/
theorem card_false_add_card_true (s : Fin n → Bool) :
    (univ.filter fun c => s c = false).card + (univ.filter fun c => s c = true).card = n := by
  have h1 : (univ.filter fun c => s c = true) = univ.filter fun c => ¬ s c = false := by
    ext c
    simp
  rw [h1, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- If every sign is `1` or `-1`, the numbers of the two kinds of signs add up to the number of
crossings. -/
theorem card_pos_add_card_neg (sg : Fin n → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1) :
    (univ.filter fun c => sg c = 1).card + (univ.filter fun c => sg c = -1).card = n := by
  have h1 : (univ.filter fun c => sg c = -1) = univ.filter fun c => ¬ sg c = 1 := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    rcases hsg c with h | h <;> rw [h] <;> decide
  rw [h1, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- An identity between powers of a unit and of its inverse: the exponents on the two sides add
up to the same integer. -/
theorem unit_pow_mul_inv_pow {R : Type*} [CommRing R] (x : Rˣ) (m p f b : ℕ)
    (h : f + b = p + m) :
    (x : R) ^ m * ((x⁻¹ : Rˣ) : R) ^ (2 * p) * (x : R) ^ f =
      ((x⁻¹ : Rˣ) : R) ^ p * (x : R) ^ (2 * m) * ((x⁻¹ : Rˣ) : R) ^ b := by
  have key : (x ^ m * x⁻¹ ^ (2 * p) * x ^ f : Rˣ) = x⁻¹ ^ p * x ^ (2 * m) * x⁻¹ ^ b := by
    simp only [← zpow_natCast, inv_zpow', ← zpow_add]
    congr 1
    push_cast
    omega
  simpa using congrArg Units.val key

/-- **Jones sum of the complementary circle count with reversed signs.**  If the signs `sg` are
`1` or `-1`, `sg' c = -sg c` for every crossing and `nc' s = nc (!s)` for every state, then the
Jones state sum of `sg'`, `nc'` at a unit `x` is the Jones state sum of `sg`, `nc` at `x⁻¹`. -/
theorem sum_jones_compl {R : Type*} [CommRing R] (x : Rˣ) (sg sg' : Fin n → ℤ)
    (nc nc' : (Fin n → Bool) → ℕ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1) (hsg' : ∀ c, sg' c = -sg c)
    (h : ∀ s, nc' s = nc fun c => !s c) :
    (-1 : R) ^ n * (x : R) ^ (univ.filter fun c => sg' c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun c => sg' c = -1).card) *
        ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc' s - 1) =
      (-1) ^ n * ((x⁻¹ : Rˣ) : R) ^ (univ.filter fun c => sg c = 1).card *
        (((x⁻¹)⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun c => sg c = -1).card) *
        ∑ s : Fin n → Bool, ((x⁻¹ : Rˣ) : R) ^ (univ.filter fun c => s c = true).card *
          (-((x⁻¹ : Rˣ) : R) - (((x⁻¹)⁻¹ : Rˣ) : R)) ^ (nc s - 1) := by
  have key : ∀ (m p f b k : ℕ), f + b = p + m →
      (-1 : R) ^ n * (x : R) ^ m * ((x⁻¹ : Rˣ) : R) ^ (2 * p) *
          ((x : R) ^ f * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ k) =
        (-1) ^ n * ((x⁻¹ : Rˣ) : R) ^ p * (x : R) ^ (2 * m) *
          (((x⁻¹ : Rˣ) : R) ^ b * (-((x⁻¹ : Rˣ) : R) - (x : R)) ^ k) := by
    intro m p f b k hfb
    have e := unit_pow_mul_inv_pow x m p f b hfb
    have e2 : -(x : R) - ((x⁻¹ : Rˣ) : R) = -((x⁻¹ : Rˣ) : R) - (x : R) := by ring
    rw [e2]
    linear_combination (-1 : R) ^ n * (-((x⁻¹ : Rˣ) : R) - (x : R)) ^ k * e
  have hp : (univ.filter fun c => sg' c = 1) = univ.filter fun c => sg c = -1 := by
    ext c
    simp only [mem_filter, mem_univ, true_and, hsg' c]
    exact neg_eq_iff_eq_neg
  have hm : (univ.filter fun c => sg' c = -1) = univ.filter fun c => sg c = 1 := by
    ext c
    simp only [mem_filter, mem_univ, true_and, hsg' c]
    exact neg_inj
  rw [hp, hm, inv_inv, mul_sum, mul_sum]
  refine Fintype.sum_equiv (compl n) _ _ fun s => ?_
  rw [h, filter_compl s true, compl_eq]
  have hfb : (univ.filter fun c => s c = true).card + (univ.filter fun c => s c = false).card =
      (univ.filter fun c => sg c = 1).card + (univ.filter fun c => sg c = -1).card := by
    rw [add_comm, card_false_add_card_true, card_pos_add_card_neg sg hsg]
  exact key _ _ _ _ _ hfb

/-- **Jones sum with additional circles.**  If every state has `k` more circles for the circle
count `nc'` than for `nc`, the signs are the same and `nc` is positive on every state, the Jones
state sum of `nc'` at a unit `x` is `(-x - x⁻¹) ^ k` times the Jones state sum of `nc`. -/
theorem sum_jones_add_const {R : Type*} [CommRing R] (x : Rˣ) (sg sg' : Fin n → ℤ)
    (nc nc' : (Fin n → Bool) → ℕ) (k : ℕ) (hsg : ∀ c, sg' c = sg c) (h : ∀ s, nc' s = nc s + k)
    (hpos : ∀ s, 1 ≤ nc s) :
    (-1 : R) ^ n * (x : R) ^ (univ.filter fun c => sg' c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun c => sg' c = -1).card) *
        ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc' s - 1) =
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ k * ((-1) ^ n *
        (x : R) ^ (univ.filter fun c => sg c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (univ.filter fun c => sg c = -1).card) *
        ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc s - 1)) := by
  obtain rfl : sg' = sg := funext hsg
  have hsum : ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun c => s c = true).card *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc' s - 1) =
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ k *
        ∑ s : Fin n → Bool, (x : R) ^ (univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (nc s - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have e : nc' s - 1 = k + (nc s - 1) := by
      have := hpos s
      rw [h s]
      omega
    rw [e, pow_add]
    exact mul_left_comm _ _ _
  rw [hsum]
  exact mul_left_comm _ _ _

end Complement

end StateSum
