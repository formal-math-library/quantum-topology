/-
Kuperberg's contraction for a group algebra as a count of solutions of the relations of a code.
-/
import Canon.Lemmas.Kuperberg.GroupAlgebra

/-!
# Group algebras: the contraction counts solutions of relations

A code of a Heegaard diagram gives a group presentation: one generator for every lower circle,
and for every upper circle the word of the lower circles which it crosses, with the signs of
the crossings as exponents. For the group algebra of a finite group `G` the value of the code is
the number of assignments of elements of `G` to the generators which satisfy all relations,
that is, of homomorphisms of the presented group to `G`. Circles without crossings are allowed.

## Main results

* `Kuperberg.codeValue_groupAlgebra_eq_card_solutions`: the count.
-/

open WithConv Module

namespace Kuperberg

open IsValue (codeValue)

variable {k G : Type*} [CommSemiring k] [Group G] [DecidableEq G] [Fintype G]
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For the group algebra of a finite group, the value of a code in which the crossing `x` lies
on the lower circle `idx x` is the number of assignments `u` of group elements to the lower
circles for which every upper circle reads a product equal to `1`. -/
theorem codeValue_groupAlgebra_eq_card_solutions {m : ℕ} (lower : Fin m → List X)
    (upper : List (List X)) (ε : X → ℤˣ) (idx : X → Fin m)
    (hidx : ∀ i x, x ∈ lower i ↔ idx x = i) :
    codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G) (Hopf.coeffOne k G) (List.ofFn lower)
        upper ε =
      ((Finset.univ.filter fun u : Fin m → G =>
        ∀ c ∈ upper, (c.map fun x => u (idx x) ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) := by
  unfold codeValue contraction circleWeight
  let rel : (X → G) → k := fun a =>
    if ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1 then 1 else 0
  have hU : ∀ a : X → G, (upper.map ((fun c : (MonoidAlgebra k G →ₗ[k] k) × List X =>
        c.1 ((c.2.map fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
          ((MonoidAlgebra.basis G k) (a x))).prod)) ∘ fun c => (Hopf.coeffOne k G, c))).prod =
      rel a := by
    intro a
    simp only [rel]
    rw [← prod_map_ite (k := k)]
    refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply]
    rw [prod_signed_single, Hopf.coeffOne_single]
  have hL : ∀ a : X → G, ((List.ofFn lower).map ((fun c : MonoidAlgebra k G × List X =>
        ((c.2.map fun x => toConv ((MonoidAlgebra.basis G k).coord (a x))).prod) c.1) ∘
          fun c => (Hopf.groupSum k G, c))).prod =
      ∑ u : Fin m → G, if a = u ∘ idx then (1 : k) else 0 := by
    intro a
    rw [List.map_ofFn, List.prod_ofFn]
    calc ∏ i, ((lower i).map fun x => toConv ((MonoidAlgebra.basis G k).coord (a x))).prod
          (Hopf.groupSum k G)
        = ∏ i, ∑ v : G, if ∀ x ∈ lower i, a x = v then (1 : k) else 0 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          unfold Hopf.groupSum
          rw [map_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h := prod_coord_single (k := k) ((lower i).map a) v
          rw [List.map_map] at h
          simpa [Function.comp_def] using h
      _ = ∑ u : Fin m → G, ∏ i, if ∀ x ∈ lower i, a x = u i then (1 : k) else 0 :=
          Fintype.prod_sum fun i v => if ∀ x ∈ lower i, a x = v then (1 : k) else 0
      _ = ∑ u : Fin m → G, if a = u ∘ idx then (1 : k) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : a = u ∘ idx
          · rw [if_pos h]
            refine Finset.prod_eq_one fun i _ => if_pos fun x hx => ?_
            rw [h, Function.comp_apply, (hidx i x).1 hx]
          · rw [if_neg h]
            obtain ⟨x, hx⟩ := Function.ne_iff.1 h
            exact Finset.prod_eq_zero (Finset.mem_univ (idx x))
              (if_neg fun h' => hx (h' x ((hidx _ x).2 rfl)))
  simp only [List.map_map]
  refine (Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (hL a) (hU a)).trans ?_
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single_of_mem (u ∘ idx) (Finset.mem_univ _)]
  · simp [rel]
  · intro a _ ha
    simp [ha]

end Kuperberg
