/-
The weights of dotted cups and caps over colourings pair to the identity.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairing of dotted cups and caps

In the colouring model of `sl₂` foams a closed web whose circles form the set `ι` has the
colourings `ι → Bool`, and the dot on a circle takes the values `X` and `-X` at the two colours.
When the weights of a cup and of a cap multiply at every colouring to `∏ (± w)` with `w (2X) = 1`,
the cups with dots on a set `T` of circles are dual to the caps with dots on the complement, and
together they resolve the identity.  This is the computation behind the basis of the foams from
the trivial web to a closed web by cups with one or no dot on each circle.

## Main results

* `FoamCat.Sl2.sum_cupWeight_mul_dots`: duality.
* `FoamCat.Sl2.sum_dots_mul_cupWeight`: completeness.
* `FoamCat.Sl2.exists_cupWeight_eq_of_flips`: the weight does not depend, up to sign, on the
  identification of the colourings with `ι → Bool`.
-/

namespace FoamCat.Sl2

open Finset Function

variable {K : Type*} [CommRing K] {ι κ : Type*}

/-- The value of a dot at a colour: `X` at one of the two colours, `-X` at the other. -/
def dotValue (X : K) (b : Bool) : K :=
  if b = true then X else -X

/-- The value of dots on the circles of `T` at a colouring. -/
def dotsValue (X : K) (T : Finset ι) (s : ι → Bool) : K :=
  ∏ i ∈ T, dotValue X (s i)

/-- The product of the weights of a cup and a cap on every circle, at a colouring. -/
def cupWeight [Fintype ι] (w : K) (s : ι → Bool) : K :=
  ∏ i, dotValue w (s i)

/-- A dot on a circle that carries one already is the scalar `X²`; on another it is one more
dot. -/
theorem dotValue_mul_dotsValue [DecidableEq ι] (X : K) (T : Finset ι) (s : ι → Bool) (i : ι) :
    dotValue X (s i) * dotsValue X T s =
      if i ∈ T then X * X * dotsValue X (T.erase i) s else dotsValue X (insert i T) s := by
  unfold dotsValue
  split_ifs with h
  · rw [← Finset.mul_prod_erase T _ h, ← mul_assoc]
    congr 1
    cases s i <;> simp [dotValue]
  · rw [Finset.prod_insert h]

variable [Fintype ι] [DecidableEq ι] {X w : K}

/-- The cups with dots on `S` and the caps with dots on `T` pair to one exactly when `T` is the
complement of `S`, and to zero otherwise. -/
theorem sum_cupWeight_mul_dots (hw : w * (2 * X) = 1) (S T : Finset ι) :
    ∑ s, cupWeight w s * dotsValue X S s * dotsValue X T s = if T = Sᶜ then 1 else 0 := by
  let g : ι → Bool → K := fun i b =>
    dotValue w b * (if i ∈ S then dotValue X b else 1) * (if i ∈ T then dotValue X b else 1)
  have h : ∀ s, cupWeight w s * dotsValue X S s * dotsValue X T s = ∏ i, g i (s i) := by
    intro s
    simp only [g, prod_mul_distrib, cupWeight, dotsValue, prod_ite_mem, univ_inter]
  simp only [h, ← Fintype.prod_sum]
  split_ifs with hT
  · refine prod_eq_one fun i _ => ?_
    subst hT
    refine Eq.trans ?_ hw
    by_cases hi : i ∈ S <;> simp [g, hi, dotValue] <;> ring
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ T ↔ i ∉ S) := by
      by_contra hall
      push Not at hall
      exact hT (Finset.ext fun i => by simpa using hall i)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hS : i ∈ S <;> by_cases hT' : i ∈ T <;> simp [g, hS, hT', dotValue] at hi ⊢

/-- The dotted cups followed by the complementary caps resolve the identity of the colourings. -/
theorem sum_dots_mul_cupWeight (hw : w * (2 * X) = 1) (s s' : ι → Bool) :
    ∑ T, cupWeight w s * dotsValue X T s * dotsValue X Tᶜ s' = if s = s' then 1 else 0 := by
  have h : ∑ T, cupWeight w s * dotsValue X T s * dotsValue X Tᶜ s' =
      ∏ i, dotValue w (s i) * (dotValue X (s i) + dotValue X (s' i)) := by
    rw [prod_mul_distrib, Fintype.prod_add, mul_sum, cupWeight]
    simp [dotsValue, mul_assoc]
  rw [h]
  split_ifs with hs
  · refine prod_eq_one fun i _ => ?_
    subst hs
    rw [← hw]
    cases s i <;> simp [dotValue] <;> ring
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    refine prod_eq_zero (mem_univ i) ?_
    revert hi
    cases s i <;> cases s' i <;> simp [dotValue]

omit [DecidableEq ι] in
/-- Two identifications of the colourings of a web with the colourings of sets of circles in
which every circle of the second has, up to exchange of the two colours, the colour of one of the
first match the circles one to one, and give weights that agree up to one sign. -/
theorem exists_cupWeight_eq_of_flips [Fintype κ] {St : Type*} (φ : St ≃ (ι → Bool))
    (ψ : St ≃ (κ → Bool)) (h : ∀ j, ∃ i f, ∀ s, ψ s j = xor f (φ s i)) (w : K) :
    ∃ ε : ℤˣ, ∀ s, cupWeight w (ψ s) = ((ε : ℤ) : K) * cupWeight w (φ s) := by
  classical
  choose m f hm using h
  have hinj : Injective m := by
    intro j j' e
    by_contra hne
    let t : κ → Bool := update (fun j₀ => f j₀) j' (!f j')
    have h1 := hm j (ψ.symm t)
    have h2 := hm j' (ψ.symm t)
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [e] at h1
    simp only [t, update_self, update_of_ne hne] at h1 h2
    revert h1 h2
    cases f j <;> cases f j' <;> cases φ (ψ.symm t) (m j') <;> simp
  have hcard : Fintype.card κ = Fintype.card ι := by
    have := Fintype.card_congr (φ.symm.trans ψ)
    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ] at this
    exact (Nat.pow_right_injective (le_refl 2) this).symm
  have hbij : Bijective m := (Fintype.bijective_iff_injective_and_card m).2 ⟨hinj, hcard⟩
  refine ⟨∏ j, if f j = true then -1 else 1, fun s => ?_⟩
  rw [cupWeight, cupWeight, ← hbij.prod_comp fun i => dotValue w (φ s i), Units.coe_prod,
    Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [hm j s]
  cases f j <;> cases φ s (m j) <;> simp [dotValue]

variable {St : Type*} {φ : St ≃ (ι → Bool)} {u v : St → K} {ε : K}

/-- A cup and a cap whose values multiply to the weight: the dotted cups and the dotted caps are
dual up to the factor `ε`. -/
theorem sum_cup_mul_cap [Fintype St] (hw : w * (2 * X) = 1)
    (huv : ∀ s, u s * v s = ε * cupWeight w (φ s)) (S T : Finset ι) :
    ∑ s, u s * dotsValue X S (φ s) * (v s * dotsValue X T (φ s)) = if T = Sᶜ then ε else 0 := by
  calc ∑ s, u s * dotsValue X S (φ s) * (v s * dotsValue X T (φ s))
      = ε * ∑ s, cupWeight w (φ s) * dotsValue X S (φ s) * dotsValue X T (φ s) := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by rw [mul_mul_mul_comm, huv]; ring
    _ = _ := by
        rw [φ.sum_comp fun t => cupWeight w t * dotsValue X S t * dotsValue X T t,
          sum_cupWeight_mul_dots hw, mul_ite, mul_one, mul_zero]

/-- A cup and a cap whose values multiply to the weight: the dotted cups through the complementary
caps resolve the identity up to the factor `ε`. -/
theorem sum_cup_mul_cap_compl [DecidableEq St] (hw : w * (2 * X) = 1)
    (huv : ∀ s, u s * v s = ε * cupWeight w (φ s)) (s s' : St) :
    ∑ T, u s * dotsValue X T (φ s) * (v s' * dotsValue X Tᶜ (φ s')) = if s = s' then ε else 0 := by
  have h0 := sum_dots_mul_cupWeight hw (φ s) (φ s')
  simp only [φ.injective.eq_iff] at h0
  by_cases hs : s = s'
  · subst hs
    rw [if_pos rfl] at h0 ⊢
    rw [← mul_one ε, ← h0, mul_sum]
    exact sum_congr rfl fun T _ => by rw [mul_mul_mul_comm, huv]; ring
  · rw [if_neg hs] at h0 ⊢
    have h1 : ∑ T, dotsValue X T (φ s) * dotsValue X Tᶜ (φ s') = 0 := by
      have hmul : ∀ b : ι → Bool, cupWeight w b * cupWeight (2 * X) b = 1 := fun b => by
        rw [cupWeight, cupWeight, ← prod_mul_distrib]
        exact prod_eq_one fun i _ => by cases b i <;> simp [dotValue, hw]
      calc ∑ T, dotsValue X T (φ s) * dotsValue X Tᶜ (φ s')
          = cupWeight (2 * X) (φ s) *
              ∑ T, cupWeight w (φ s) * dotsValue X T (φ s) * dotsValue X Tᶜ (φ s') := by
            rw [mul_sum]
            refine sum_congr rfl fun T _ => ?_
            linear_combination
              -(dotsValue X T (φ s) * dotsValue X Tᶜ (φ s')) * hmul (φ s)
        _ = 0 := by rw [h0, mul_zero]
    calc ∑ T, u s * dotsValue X T (φ s) * (v s' * dotsValue X Tᶜ (φ s'))
        = u s * v s' * ∑ T, dotsValue X T (φ s) * dotsValue X Tᶜ (φ s') := by
          rw [mul_sum]
          exact sum_congr rfl fun T _ => by ring
      _ = 0 := by rw [h1, mul_zero]

end FoamCat.Sl2
