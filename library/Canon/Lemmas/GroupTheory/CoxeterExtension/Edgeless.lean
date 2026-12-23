/-
Torsion in right-angled Coxeter groups of graphs without edges.
-/
import Canon.Lemmas.GroupTheory.RFRS.Coxeter
import Mathlib.GroupTheory.OrderOfElement

/-!
# Free products of groups of order two

The right-angled Coxeter group of a graph without edges acts on the lists without two equal
neighbours, so such a list is determined by its product. Hence an element of finite order is
conjugate to a generator or trivial, and the subgroup of elements of even length is torsion-free.

## Main results

* `CoxeterExtension.eq_one_of_pow_eq_one_of_bot`: no element of finite order has sign `1` except
  the identity.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace CoxeterExtension

variable {S : Type*} {H : Type*} [Group H]

/-- The lists without two equal neighbours. -/
abbrev Reduced (S : Type*) : Type _ := {l : List S // l.IsChain (· ≠ ·)}

open Classical in
/-- Multiplication by a generator on the lists without two equal neighbours. -/
def push (s : S) : Reduced S → Reduced S
  | ⟨[], _⟩ => ⟨[s], List.isChain_singleton _⟩
  | ⟨x :: l, h⟩ => if hs : s = x then ⟨l, h.tail⟩ else ⟨s :: x :: l, List.isChain_cons_cons.2 ⟨hs, h⟩⟩

/-- Multiplication by a generator is an involution. -/
theorem push_push (s : S) : ∀ l, push s (push s l) = l
  | ⟨[], _⟩ => by simp [push]
  | ⟨x :: l, h⟩ => by
    by_cases hs : s = x
    · subst hs
      match l with
      | [] => simp [push]
      | y :: l =>
        have := (List.isChain_cons_cons.1 h).1
        simp [push, this]
    · simp [push, hs]

/-- Multiplication by a generator as an involutive map. -/
theorem involutive_push (s : S) : Function.Involutive (push s) := push_push s

/-- The action of the group on the lists without two equal neighbours. -/
def pushHom : (⊥ : SimpleGraph S).coxeterMatrix.Group →* Equiv.Perm (Reduced S) :=
  (⊥ : SimpleGraph S).coxeterLift (fun s => (involutive_push s).toPerm)
    (fun s => Equiv.ext (push_push s)) fun _ _ h => h.elim

/-- The product of a list of generators. -/
abbrev word (l : List S) : (⊥ : SimpleGraph S).coxeterMatrix.Group :=
  (⊥ : SimpleGraph S).coxeterMatrix.toCoxeterSystem.wordProd l

/-- The product of a list with a first entry. -/
theorem word_cons (x : S) (l : List S) :
    word (x :: l) = (⊥ : SimpleGraph S).coxeterMatrix.toCoxeterSystem.simple x * word l :=
  CoxeterSystem.wordProd_cons _ _ _

/-- The product of two lists one after the other. -/
theorem word_append (l l' : List S) : word (l ++ l') = word l * word l' :=
  CoxeterSystem.wordProd_append _ _ _

/-- A list without two equal neighbours is read off from its product. -/
theorem pushHom_word : ∀ (l : List S) (h : l.IsChain (· ≠ ·)),
    pushHom (word l) ⟨[], List.isChain_nil⟩ = ⟨l, h⟩
  | [], h => by simp
  | x :: l, h => by
    rw [word_cons, map_mul, Equiv.Perm.mul_apply, pushHom_word l h.tail]
    rw [pushHom, SimpleGraph.coxeterLift_simple]
    match l with
    | [] => rfl
    | y :: l =>
      have := (List.isChain_cons_cons.1 h).1
      rw [Function.Involutive.coe_toPerm]
      simp [push, this]

/-- A non-empty list without two equal neighbours has a non-trivial product. -/
theorem word_ne_one {l : List S} (h : l.IsChain (· ≠ ·)) (hne : l ≠ []) : word l ≠ 1 :=
  fun he => hne <| by
    have := congrArg Subtype.val (pushHom_word l h)
    rwa [he, map_one, Equiv.Perm.one_apply, eq_comm] at this

/-- Every element is the product of a list without two equal neighbours. -/
theorem exists_reduced (w : (⊥ : SimpleGraph S).coxeterMatrix.Group) :
    ∃ l : List S, l.IsChain (· ≠ ·) ∧ word l = w := by
  set cs := (⊥ : SimpleGraph S).coxeterMatrix.toCoxeterSystem
  induction w using cs.simple_induction_left with
  | one => exact ⟨[], List.isChain_nil, by simp⟩
  | mul_simple_left w s ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    match l with
    | [] => exact ⟨[s], List.isChain_singleton _, by simp [cs]⟩
    | x :: l =>
      by_cases hs : s = x
      · refine ⟨l, hl.tail, ?_⟩
        rw [hs, word_cons, ← mul_assoc, CoxeterSystem.simple_mul_simple_self,
          one_mul]
      · exact ⟨s :: x :: l, List.isChain_cons_cons.2 ⟨hs, hl⟩, word_cons _ _⟩

/-- A cyclically reduced list has no power with product `1`. -/
theorem word_pow_ne_one {l : List S} (h : l.IsChain (· ≠ ·)) (hne : l ≠ [])
    (hends : l.getLast hne ≠ l.head hne) {n : ℕ} (hn : n ≠ 0) : word l ^ n ≠ 1 := by
  have key : ∀ m, (List.replicate m l).flatten.IsChain (· ≠ ·) ∧
      word (List.replicate m l).flatten = word l ^ m ∧
      (m ≠ 0 → (List.replicate m l).flatten.head? = l.head?) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons]
      refine ⟨List.isChain_append.2 ⟨h, ih.1, fun x hx y hy => ?_⟩, ?_, fun _ => ?_⟩
      · rcases m.eq_zero_or_pos with rfl | hm
        · simp at hy
        rw [ih.2.2 hm.ne', List.head?_eq_some_head hne, Option.mem_some] at hy
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some] at hx
        exact hx ▸ hy ▸ hends
      · rw [word_append, ih.2.1, pow_succ']
      · rw [List.head?_append_of_ne_nil _ hne]
  rw [← (key n).2.1]
  refine word_ne_one (key n).1 fun he => ?_
  have := (key n).2.2 hn
  rw [he, List.head?_eq_some_head hne] at this
  simp at this

/-- The sign of the number of generators in an element. -/
def signHom : (⊥ : SimpleGraph S).coxeterMatrix.Group →* ℤˣ :=
  (⊥ : SimpleGraph S).coxeterLift (fun _ => -1) (fun _ => by simp) fun _ _ _ => Commute.all _ _

/-- **Torsion in a free product of groups of order two.** An element of finite order with sign
`1` is trivial. -/
theorem eq_one_of_pow_eq_one_of_bot {w : (⊥ : SimpleGraph S).coxeterMatrix.Group} {n : ℕ}
    (hn : n ≠ 0) (hw : w ^ n = 1) (hs : signHom w = 1) : w = 1 := by
  obtain ⟨l, hl, rfl⟩ := exists_reduced w
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    match l with
    | [] => simp
    | [x] => simp [signHom] at hs
    | x :: y :: l =>
      by_cases hends : (x :: y :: l).getLast (by simp) = x
      swap
      · exact absurd hw (word_pow_ne_one hl (by simp) hends hn)
      obtain ⟨t, z, ht⟩ := List.eq_nil_or_concat (y :: l) |>.resolve_left (by simp)
      have hz : z = x := by
        rw [List.getLast_cons (by simp)] at hends
        simp only [ht] at hends
        simpa using hends
      subst hz
      have hsplit : z :: y :: l = z :: (t ++ [z]) := by rw [ht, List.concat_eq_append]
      rw [hsplit] at hl hw hs ⊢
      rw [word_cons, word_append, word_cons, show word ([] : List S) = 1 from
        CoxeterSystem.wordProd_nil _, mul_one] at hw hs ⊢
      set s := (⊥ : SimpleGraph S).coxeterMatrix.toCoxeterSystem.simple z with hsdef
      have hinv : s⁻¹ = s := CoxeterSystem.inv_simple _ _
      have hc : s * (word t * s) = s * word t * s⁻¹ := by rw [hinv, mul_assoc]
      rw [hc] at hw hs ⊢
      rw [conj_pow, conj_eq_one_iff] at hw
      rw [conj_eq_one_iff]
      refine ih t.length ?_ t hl.tail.left_of_append hw ?_ rfl
      · rw [← hlen, hsplit]; simp
      · rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul] at hs
        exact hs

end CoxeterExtension

end
