/-
The defect along a chain of slides and exchanges.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Arithmetic
import Mathlib.Order.Filter.Germ.Basic

/-!
# Chains of slides

A right configuration is given at each exceptional fibre by two integers, the multiples of `b i` of
its two lines. Sliding one line raises one of the two at every fibre, and at each fibre separately
the two may be exchanged. So every defect that changes under a slide by a sum over the fibres is
the sum of a potential, and modulo four the change from the trivial configuration to the lifts
`(u + m, -u)` of a connection is given by two floors at each fibre. The defect may depend on a
further parameter, and then all this holds eventually.

## Main results

* `Gauge.SeifertFlow.chain_eq`: a function invariant under slides and exchanges.
* `Gauge.SeifertFlow.chain_sub_modEq`: the change of the defect modulo four.
-/

open Finset

namespace Gauge.SeifertFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The change at one fibre when the line with the value `k * b` slides to `(k + 1) * b`, for the
lifts `(u + m) * b` and `-u * b`. -/
def slideStep (a b : ℤ) (u m : ℕ) (k : ℤ) : ℤ :=
  floorCeil a (((u : ℤ) + m) * b - (k + 1) * b) + floorCeil a (-((u : ℤ) * b) - (k + 1) * b) -
    2 * floorCeil a (((m : ℤ) - (k + 1)) * b)

/-- A function of pairs of integers that is invariant under raising the first entries everywhere
and under an exchange at one place takes the same value at `(u + m, -u)` as at zero. -/
theorem chain_eq {α : Type*} (G : (ι → ℤ × ℤ) → α)
    (hswap : ∀ k i, G (Function.update k i (k i).swap) = G k)
    (hslide : ∀ k, G (fun i => ((k i).1 + 1, (k i).2)) = G k) (u : ι → ℕ) (m : ℕ) :
    G (fun i => ((u i : ℤ) + m, -(u i : ℤ))) = G 0 := by
  -- moving one unit between the entries at one place
  have hmove : ∀ k i, G (Function.update k i ((k i).1 + 1, (k i).2 - 1)) = G k := by
    intro k i
    let up : (ι → ℤ × ℤ) → (ι → ℤ × ℤ) := fun l j => ((l j).1 + 1, (l j).2)
    set t := Function.update k i ((k i).1 + 1, (k i).2 - 1) with ht
    have e : up (Function.update t i (t i).swap) =
        Function.update (up k) i (up k i).swap := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [up, ht]
      · simp [up, ht, Function.update_of_ne hj]
    rw [← hswap t i, ← hslide, show (fun j => ((Function.update t i (t i).swap j).1 + 1,
      (Function.update t i (t i).swap j).2)) = Function.update (up k) i (up k i).swap from e,
      hswap, hslide]
  have hn : ∀ (k : ι → ℤ × ℤ) (i : ι) (n : ℕ),
      G (Function.update k i ((k i).1 + n, (k i).2 - n)) = G k := by
    intro k i n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hmove (Function.update k i ((k i).1 + n, (k i).2 - n)) i
      rw [Function.update_self, Function.update_idem, ih] at h
      rw [← h]
      push_cast
      ring_nf
  have hall : ∀ s : Finset ι,
      G (fun i => if i ∈ s then ((u i : ℤ) + m, -(u i : ℤ)) else ((m : ℤ), 0)) =
        G (fun _ => ((m : ℤ), 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [← ih]
      have h := hn (fun j => if j ∈ s then ((u j : ℤ) + m, -(u j : ℤ)) else ((m : ℤ), 0)) i (u i)
      rw [← h]
      congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hi, add_comm]
      · simp [hj]
  have hraise : ∀ n : ℕ, G (fun _ => ((n : ℤ), 0)) = G 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hslide fun _ => ((n : ℤ), 0)]; push_cast; rfl
  simpa using (hall univ).trans (hraise m)

/-- A potential of a function on the integers. -/
private theorem exists_potential (d : ℤ → ℤ) :
    ∃ P : ℤ → ℤ, P 0 = 0 ∧ ∀ k, P (k + 1) = P k + d k := by
  refine ⟨fun k => if 0 ≤ k then ∑ j ∈ range k.toNat, d j
    else -∑ j ∈ range (-k).toNat, d (-(j : ℤ) - 1), by simp, fun k => ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · simp only [hk, show 0 ≤ k + 1 by omega, if_true]
    rw [show (k + 1).toNat = k.toNat + 1 by omega, sum_range_succ,
      show ((k.toNat : ℤ)) = k by omega]
  · rcases eq_or_lt_of_le (show k + 1 ≤ 0 by omega) with h | h
    · obtain rfl : k = -1 := by omega
      simp
    · simp only [show ¬ 0 ≤ k + 1 by omega, show ¬ 0 ≤ k by omega, if_false]
      rw [show (-k).toNat = (-(k + 1)).toNat + 1 by omega, sum_range_succ,
        show (-((-(k + 1)).toNat : ℤ)) - 1 = k by omega]
      ring

/-- **The change of the defect modulo four.** Let `p` be a property that exchanges at each fibre
and slides do not change, true at zero, and let the functions `H k` for the `k` with `p k` be, near
the limit of `l`, invariant under exchanges and grow under a slide by twice the sum of the steps.
Then `p` holds at `(u + m, -u)` and, near the limit and modulo eight, `H` grows from zero to there
by twice a sum of floors. -/
theorem chain_sub_modEq (a b : ι → ℤ) (ha : ∀ i, 0 < a i) (hab : ∀ i, IsCoprime (a i) (b i))
    (u : ι → ℕ) (m : ℕ) (hv : ∀ i, ¬ a i ∣ (2 * u i + m : ℤ)) {X : Type*} (l : Filter X)
    (p : (ι → ℤ × ℤ) → Prop) (hp₀ : p 0)
    (hpswap : ∀ k i, p (Function.update k i (k i).swap) ↔ p k)
    (hpslide : ∀ k, p (fun i => ((k i).1 + 1, (k i).2)) ↔ p k) (H : (ι → ℤ × ℤ) → X → ℤ)
    (hswap : ∀ k i, p k → ∀ᶠ x in l, H (Function.update k i (k i).swap) x = H k x)
    (hslide : ∀ k, p k → ∀ᶠ x in l, H (fun i => ((k i).1 + 1, (k i).2)) x =
      H k x + 2 * ∑ i, slideStep (a i) (b i) (u i) m (k i).1) :
    p (fun i => ((u i : ℤ) + m, -(u i : ℤ))) ∧
      ∀ᶠ x in l, H (fun i => ((u i : ℤ) + m, -(u i : ℤ))) x - H 0 x ≡
        2 * ∑ i, (1 + 2 * m + 2 * ((2 * u i + m) * b i / a i + (2 * u i + m - 1) / a i))
          [ZMOD 8] := by
  classical
  choose P hP0 hP using fun i => exists_potential (slideStep (a i) (b i) (u i) m)
  set k₁ : ι → ℤ × ℤ := fun i => ((u i : ℤ) + m, -(u i : ℤ)) with hk₁
  let Q : (ι → ℤ × ℤ) → ℤ := fun k => 2 * ∑ i, (P i (k i).1 + P i (k i).2)
  let G : (ι → ℤ × ℤ) → Prop × Filter.Germ l ℤ := fun k =>
    (p k, ((fun x => if p k then H k x - Q k else 0 : X → ℤ) : Filter.Germ l ℤ))
  have hG : G k₁ = G 0 := chain_eq G (fun k i => by
    refine Prod.ext (propext (hpswap k i)) (Filter.Germ.coe_eq.mpr ?_)
    by_cases hk : p k
    · have e : ∀ j, P j (Function.update k i (k i).swap j).1 +
          P j (Function.update k i (k i).swap j).2 = P j (k j).1 + P j (k j).2 := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [add_comm]
        · simp [Function.update_of_ne hj]
      filter_upwards [hswap k i hk] with x hx
      simp only [if_pos ((hpswap k i).mpr hk), if_pos hk, Q, hx, e]
    · exact Filter.Eventually.of_forall fun x => by simp [hk, hpswap k i]) (fun k => by
    refine Prod.ext (propext (hpslide k)) (Filter.Germ.coe_eq.mpr ?_)
    by_cases hk : p k
    · filter_upwards [hslide k hk] with x hx
      simp only [if_pos ((hpslide k).mpr hk), if_pos hk, Q, hx, hP, sum_add_distrib]
      ring
    · exact Filter.Eventually.of_forall fun x => by simp [hk, hpslide k]) u m
  have hp₁ : p k₁ := (iff_of_eq (congrArg Prod.fst hG)).mpr hp₀
  refine ⟨hp₁, ?_⟩
  have hd : ∀ᶠ x in l, H k₁ x - H 0 x = 2 * ∑ i, (P i ((u i : ℤ) + m) + P i (-(u i : ℤ))) := by
    filter_upwards [Filter.Germ.coe_eq.mp (congrArg Prod.snd hG)] with x hx
    simp only [if_pos hp₁, if_pos hp₀, Q, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, hP0,
      add_zero, sum_const_zero, mul_zero, sub_zero] at hx ⊢
    simp only [hk₁] at hx ⊢
    linarith
  filter_upwards [hd] with x hx
  rw [hx]
  suffices hsum : ∑ i, (P i ((u i : ℤ) + m) + P i (-(u i : ℤ))) ≡
      ∑ i, (1 + 2 * m + 2 * ((2 * u i + m) * b i / a i + (2 * u i + m - 1) / a i)) [ZMOD 4] by
    simpa using hsum.mul_left' (c := 2)
  have key : ∀ (f g : ι → ℤ), (∀ i, f i ≡ g i [ZMOD 4]) → ∑ i, f i ≡ ∑ i, g i [ZMOD 4] := by
    intro f g h
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i).add ih
  refine key _ _ fun i => ?_
  refine Eq.trans ?_ (sum_floorCeil_sub_modEq (ha i) (hab i) (u i) m (hv i))
  congr 1
  have hup : ∀ n : ℕ, P i n =
      ∑ j ∈ Finset.Icc 1 n, slideStep (a i) (b i) (u i) m ((j : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp [hP0]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih]
      push_cast
      rw [hP, add_sub_cancel_right]
  have hdown : ∀ n : ℕ, P i (-(n : ℤ)) =
      -∑ j ∈ range n, slideStep (a i) (b i) (u i) m (-(j : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp [hP0]
    | succ n ih =>
      have h := hP i (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, ih] at h
      rw [sum_range_succ, show (-(n : ℤ)) - 1 = -((n : ℤ) + 1) by ring]
      push_cast
      linarith
  rw [show ((u i : ℤ) + m) = ((u i + m : ℕ) : ℤ) by push_cast; ring, hup, hdown, ← sub_eq_add_neg]
  congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;> simp only [slideStep] <;> push_cast <;> ring_nf

end Gauge.SeifertFlow
