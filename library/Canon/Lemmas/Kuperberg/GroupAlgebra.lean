/-
Kuperberg's rule for group algebras gives positive integers.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Kuperberg.CircleProduct
import Mathlib.LinearAlgebra.Trace

/-!
# The value of a code for a group algebra is a positive integer

For the group algebra of a finite group `G`, with the sum of the group on the lower circles and
the coefficient of the unit on the upper circles, the summand of Kuperberg's contraction at a
colouring of the crossings by group elements is a product of factors `0`, `1` and `|G|`, and the
summand at the trivial colouring is not zero. So the value of every code is a positive integer.

## Main results

* `Kuperberg.exists_nat_codeValue_groupAlgebra`: the value of a code for a group algebra is a
  positive integer.
* `Kuperberg.codeValue_groupAlgebra_eq_card`: the value of a code whose lower circles all have a
  crossing is a number of colourings of the crossings by group elements.
* `Kuperberg.codeValue_groupAlgebra_finRange_eq_card`: one lower and one upper circle crossing
  `p` times with signs `1` give the number of `g` with `g ^ p = 1`.
* `Kuperberg.trace_mulLeft_groupAlgebra`: the trace of left multiplication is `|G|` times the
  coefficient of the unit.
-/

open WithConv Module

namespace Kuperberg

open IsValue (codeValue)

variable {k G : Type*} [CommSemiring k] [Group G] [DecidableEq G] [Fintype G]
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For the group algebra of a finite group, with the sum of the group on the lower circles and
the coefficient of the unit on the upper circles, the value of every code is a positive
integer. -/
theorem exists_nat_codeValue_groupAlgebra (lower upper : List (List X)) (ε : X → ℤˣ) :
    ∃ n : ℕ, 0 < n ∧
      codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G) (Hopf.coeffOne k G) lower upper ε =
        (n : k) := by
  classical
  let wl : (X → G) → List X → ℕ := fun a c =>
    if c = [] then Fintype.card G else if ∀ x ∈ c, ∀ y ∈ c, a x = a y then 1 else 0
  let wu : (X → G) → List X → ℕ := fun a c =>
    if (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1 then 1 else 0
  let t : (X → G) → ℕ := fun a => (lower.map (wl a)).prod * (upper.map (wu a)).prod
  refine ⟨∑ a, t a, ?_, ?_⟩
  · have h1 : 0 < t fun _ => 1 := by
      refine Nat.mul_pos (List.prod_pos ?_) (List.prod_pos ?_)
      · intro n hn
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
        by_cases hc : c = []
        · simp [wl, hc, Fintype.card_pos]
        · simp [wl, hc]
      · intro n hn
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
        simp [wu]
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · unfold codeValue contraction circleWeight
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [List.map_map, List.map_map]
    have hL : (lower.map ((fun c : MonoidAlgebra k G × List X =>
          ((c.2.map fun x => toConv ((MonoidAlgebra.basis G k).coord (a x))).prod) c.1) ∘
            fun c => (Hopf.groupSum k G, c))) = lower.map fun c => ((wl a c : ℕ) : k) :=
      List.map_congr_left fun c _ => by
        simp only [Function.comp_apply]
        by_cases hc : c = []
        · subst hc
          simp [wl, Hopf.counit_groupSum]
        · rw [prod_coord_groupSum a c hc]
          by_cases hA : ∀ x ∈ c, ∀ y ∈ c, a x = a y <;> simp [wl, hc, hA]
    have hU : (upper.map ((fun c : (MonoidAlgebra k G →ₗ[k] k) × List X =>
          c.1 ((c.2.map fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
            ((MonoidAlgebra.basis G k) (a x))).prod)) ∘ fun c => (Hopf.coeffOne k G, c))) =
        upper.map fun c => ((wu a c : ℕ) : k) :=
      List.map_congr_left fun c _ => by
        simp only [Function.comp_apply]
        rw [prod_signed_single, Hopf.coeffOne_single]
        by_cases hB : (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1 <;> simp [wu, hB]
    rw [hL, hU]
    simp only [t, Nat.cast_mul, Nat.cast_list_prod, List.map_map, Function.comp_def]

/-- For the group algebra of a finite group, with the sum of the group on the lower circles and
the coefficient of the unit on the upper circles, the value of a code whose lower circles all
have a crossing is the number of colourings of the crossings by group elements that are constant
along every lower circle and have product `1`, of the elements or their inverses according to
the signs, along every upper circle. -/
theorem codeValue_groupAlgebra_eq_card (lower upper : List (List X))
    (ε : X → ℤˣ) (hl : ∀ c ∈ lower, c ≠ []) :
    codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G) (Hopf.coeffOne k G) lower upper ε =
      ((Finset.univ.filter fun a : X → G =>
          (∀ c ∈ lower, ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
            ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) := by
  unfold codeValue contraction circleWeight
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.map_map, List.map_map]
  have h1 : (lower.map ((fun c : MonoidAlgebra k G × List X =>
        ((c.2.map fun x => toConv ((MonoidAlgebra.basis G k).coord (a x))).prod) c.1) ∘
          fun c => (Hopf.groupSum k G, c))) =
      lower.map fun c => if ∀ x ∈ c, ∀ y ∈ c, a x = a y then (1 : k) else 0 :=
    List.map_congr_left fun c hc => prod_coord_groupSum a c (hl c hc)
  have h2 : (upper.map ((fun c : (MonoidAlgebra k G →ₗ[k] k) × List X =>
        c.1 ((c.2.map fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
          ((MonoidAlgebra.basis G k) (a x))).prod)) ∘ fun c => (Hopf.coeffOne k G, c))) =
      upper.map fun c =>
        if (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1 then (1 : k) else 0 :=
    List.map_congr_left fun c _ => by
      simp only [Function.comp_apply]
      rw [prod_signed_single, Hopf.coeffOne_single]
  rw [h1, h2, prod_map_ite, prod_map_ite]
  by_cases hA : ∀ c ∈ lower, ∀ x ∈ c, ∀ y ∈ c, a x = a y
  · by_cases hB : ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1
    · rw [if_pos hA, if_pos hB, if_pos ⟨hA, hB⟩]
      simp
    · rw [if_neg hB, if_neg (show ¬ (_ ∧ _) from fun h => hB h.2)]
      simp
  · rw [if_neg hA, if_neg (show ¬ (_ ∧ _) from fun h => hA h.1)]
    simp

/-- For the group algebra of a finite group, the code of one lower and one upper circle crossing
`p ≥ 1` times with all signs `1` has as value the number of group elements `g` with
`g ^ p = 1`. -/
theorem codeValue_groupAlgebra_finRange_eq_card (p : ℕ) (hp : p ≠ 0) :
    codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G) (Hopf.coeffOne k G)
        [List.finRange p] [List.finRange p] (fun _ : Fin p => 1) =
      ((Finset.univ.filter fun g : G => g ^ p = 1).card : k) := by
  have hp' : 0 < p := Nat.pos_of_ne_zero hp
  have hne : ∀ c ∈ [List.finRange p], c ≠ [] := by
    intro c hc
    rw [List.mem_singleton.1 hc]
    intro h
    have := congrArg List.length h
    simp at this
    exact hp this
  rw [codeValue_groupAlgebra_eq_card _ _ _ hne]
  congr 1
  have hprod : ∀ (a : Fin p → G) (g : G), (∀ x, a x = g) →
      ((List.finRange p).map fun x => a x ^ (((1 : ℤˣ) : ℤ))).prod = g ^ p := by
    intro a g ha
    have : ((List.finRange p).map fun x => a x ^ (((1 : ℤˣ) : ℤ))) = List.replicate p g := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      simp [ha x]
    rw [this, List.prod_replicate]
  refine Finset.card_nbij' (fun a => a ⟨0, hp'⟩) (fun g _ => g) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, List.mem_singleton,
      forall_eq, List.mem_finRange, forall_true_left] at ha ⊢
    rw [← hprod a (a ⟨0, hp'⟩) fun x => ha.1 x ⟨0, hp'⟩]
    exact ha.2
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, List.mem_singleton,
      forall_eq, List.mem_finRange, forall_true_left] at hg ⊢
    exact ⟨fun _ _ => trivial, (hprod (fun _ => g) g fun _ => rfl).trans hg⟩
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, List.mem_singleton,
      forall_eq, List.mem_finRange, forall_true_left] at ha
    funext x
    exact ha.1 ⟨0, hp'⟩ x
  · intro g _
    rfl

/-- The trace of left multiplication by an element of the group algebra of a finite group `G`
is `|G|` times its coefficient of the unit. -/
theorem trace_mulLeft_groupAlgebra (x : MonoidAlgebra k G) :
    LinearMap.trace k (MonoidAlgebra k G) (LinearMap.mulLeft k x) =
      (Fintype.card G : k) * Hopf.coeffOne k G x := by
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  have h : ∀ g : G, (MonoidAlgebra.basis G k).repr (x * MonoidAlgebra.single g 1) g =
      Hopf.coeffOne k G x := fun g => by
    change (x * MonoidAlgebra.single g 1).coeff g = x.coeff 1
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_inv_cancel, mul_one]
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Kuperberg
