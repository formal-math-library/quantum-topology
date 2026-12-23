/-
Products of the factors of two lists in a merged order.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Data.List.Nodup

/-!
# Merged products

Two lists of factors are multiplied in an order that merges those of the lists. If crossing a
factor of the second list over one of the first exchanges the two, the crossings over the later
factors carry the merged product to the product of the first list followed by the second.

## Main definitions

* `FurtherTheory.FockRosly.merge p M N A B`: the product in the merged order.

## Main results

* `FurtherTheory.FockRosly.prod_mul_merge`: the crossings carry the merged product to the product of
  the two lists.
* `FurtherTheory.FockRosly.merge_comm`: the merged product is symmetric in the two lists.
-/

namespace FurtherTheory.FockRosly

variable {R α β : Type*} [Monoid R]

/-- An element that commutes with the factors of a product commutes with the product. -/
theorem commute_list_prod {x : R} {l : List R} (h : ∀ y ∈ l, Commute x y) : Commute x l.prod := by
  induction l with
  | nil => exact Commute.one_right x
  | cons y l ih =>
    rw [List.prod_cons]
    exact (h y (List.mem_cons_self ..)).mul_right (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- The product of the crossings of `b` over the elements of a list, the first acting first. -/
def pass (c : α → β → R) (b : β) (A : List α) : R :=
  (A.map fun a => c a b).reverse.prod

open Classical in
/-- The product of the factors `M a` and `N b` of two lists, in the order of their lists, where
`b` comes before `a` if `p b a`. -/
noncomputable def merge (p : β → α → Prop) (M : α → R) (N : β → R) : List α → List β → R
  | [], B => (B.map N).prod
  | a :: A, [] => ((a :: A).map M).prod
  | a :: A, b :: B =>
    if p b a then N b * merge p M N (a :: A) B else M a * merge p M N A (b :: B)

variable {M : α → R} {N : β → R} {c : α → β → R} {p : β → α → Prop}

theorem pass_cons (b : β) (a : α) (A : List α) : pass c b (a :: A) = pass c b A * c a b := by
  simp [pass]

theorem commute_pass {b : β} {x : R} {A : List α} (h : ∀ a ∈ A, Commute (c a b) x) :
    Commute (pass c b A) x :=
  (commute_list_prod fun y hy => by
    simp only [List.mem_reverse, List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact (h a ha).symm).symm

/-- Crossing over all elements of a list carries `b` past them. -/
theorem pass_mul {b : β} {A : List α} (hA : A.Nodup)
    (h : ∀ a ∈ A, c a b * (N b * M a) = M a * N b * c a b)
    (h' : ∀ a ∈ A, ∀ a' ∈ A, a' ≠ a → Commute (c a b) (M a')) :
    pass c b A * (N b * (A.map M).prod) = (A.map M).prod * N b * pass c b A := by
  induction A with
  | nil => simp [pass]
  | cons a A ih =>
    obtain ⟨ha, hA⟩ := List.nodup_cons.1 hA
    have i := ih hA (fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun x hx s hs => h' x (List.mem_cons_of_mem _ hx) s (List.mem_cons_of_mem _ hs)
    have h₁ : Commute (c a b) (A.map M).prod := commute_list_prod fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact h' a (List.mem_cons_self ..) s (List.mem_cons_of_mem _ hs) fun e => ha (e ▸ hs)
    have h₂ : Commute (pass c b A) (M a) := commute_pass fun x hx =>
      h' x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) fun e => ha (e ▸ hx)
    rw [pass_cons, List.map_cons, List.prod_cons]
    calc pass c b A * c a b * (N b * (M a * (A.map M).prod))
        = pass c b A * (c a b * (N b * M a)) * (A.map M).prod := by simp only [mul_assoc]
      _ = pass c b A * M a * N b * (c a b * (A.map M).prod) := by
          rw [h a (List.mem_cons_self ..)]; simp only [mul_assoc]
      _ = M a * (pass c b A * (N b * (A.map M).prod)) * c a b := by
          rw [h₁.eq, h₂.eq]; simp only [mul_assoc]
      _ = _ := by rw [i]; simp only [mul_assoc]

theorem merge_nil (A : List α) : merge p M N A [] = (A.map M).prod := by
  cases A <;> simp [merge]

/-- The elements that come before `b` are the first factors of the merged product. -/
theorem merge_append_cons {A A' : List α} {b : β} {B : List β} (hA : ∀ a ∈ A, ¬p b a)
    (hA' : ∀ a ∈ A', p b a) :
    merge p M N (A ++ A') (b :: B) = (A.map M).prod * (N b * merge p M N A' B) := by
  induction A with
  | nil => cases A' <;> simp_all [merge]
  | cons a A ih =>
    rw [List.cons_append, merge, if_neg (hA a (List.mem_cons_self ..)),
      ih fun x hx => hA x (List.mem_cons_of_mem _ hx), List.map_cons, List.prod_cons, mul_assoc]

theorem commute_map_prod {γ : Type*} {x : R} {f : γ → R} {l : List γ}
    (h : ∀ y ∈ l, Commute x (f y)) : Commute x (l.map f).prod :=
  commute_list_prod fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact h z hz

open Classical in
/-- The crossings of the elements of the second list over those of the first that come after
them turn the merged product into the product of the two lists. -/
theorem prod_mul_merge (h : ∀ a b, c a b * (N b * M a) = M a * N b * c a b)
    (hM : ∀ a b a', a' ≠ a → Commute (c a b) (M a'))
    (hN : ∀ a b b', b' ≠ b → Commute (c a b) (N b')) {U : β → Prop} {q : β → R} {B : List β}
    (hB : B.Nodup) {A : List α} (hA : A.Nodup)
    (pA : ∀ b ∈ B, A.filter (¬p b ·) ++ A.filter (p b ·) = A)
    (pB : B.Pairwise fun b b' => U b → ∀ a ∈ A, p b' a → p b a)
    (qU : ∀ b ∈ B, U b → q b = pass c b (A.filter (p b ·)))
    (qV : ∀ b ∈ B, ¬U b → (∀ a ∈ A, Commute (q b) (M a)) ∧ ∀ b', U b' → Commute (q b) (N b')) :
    (B.map q).prod * merge p M N A (B.filter U) =
      (A.map M).prod * ((B.filter U).map N).prod * (B.map q).prod := by
  induction B generalizing A with
  | nil => simp [merge_nil]
  | cons b B ih =>
    obtain ⟨hb, hB⟩ := List.nodup_cons.1 hB
    obtain ⟨pb, pB⟩ := List.pairwise_cons.1 pB
    obtain ⟨pb', pA⟩ := List.forall_mem_cons.1 pA
    obtain ⟨qb, qU⟩ := List.forall_mem_cons.1 qU
    obtain ⟨qb', qV⟩ := List.forall_mem_cons.1 qV
    by_cases hU : U b
    · rw [List.filter_cons_of_pos (by simpa using hU)]
      have e : ∀ x ∈ B, (A.filter (p b ·)).filter (p x ·) = A.filter (p x ·) := fun x hx => by
        rw [List.filter_filter]
        exact List.filter_congr fun a ha => by simpa using pb x hx hU a ha
      have ih := ih hB (hA.filter (p b ·)) (fun x hx => by
          conv_rhs => rw [← pA x hx]
          rw [List.filter_append, List.filter_filter, List.filter_filter, List.filter_filter,
            List.filter_filter]
          simp only [Bool.and_comm])
        (pB.imp fun h hx a ha => h hx a (List.mem_of_mem_filter ha))
        (fun x hx hx' => by rw [qU x hx hx', e x hx])
        fun x hx hx' => ⟨fun a ha => (qV x hx hx').1 a (List.mem_of_mem_filter ha), (qV x hx hx').2⟩
      have hc : ∀ x ∈ B, ∀ a ∈ A.filter (¬p b ·), Commute (q x) (M a) := fun x hx a ha => by
        have ha := List.mem_filter.1 ha
        by_cases hx' : U x
        · rw [qU x hx hx']
          refine commute_pass fun a' ha' => hM a' x a fun e => ?_
          have := (List.mem_filter.1 ha').2
          simp only [decide_eq_true_eq] at this ha
          exact ha.2 (pb x hx hU a ha.1 (e ▸ this))
        · exact (qV x hx hx').1 a ha.1
      have cA : Commute (B.map q).prod ((A.filter (¬p b ·)).map M).prod :=
        (commute_map_prod fun x hx => (commute_map_prod (hc x hx)).symm).symm
      have cb : Commute (B.map q).prod (N b) := (commute_map_prod fun x hx => by
        have hne : b ≠ x := fun e => hb (e ▸ hx)
        by_cases hx' : U x
        · rw [qU x hx hx']
          exact (commute_pass fun a _ => hN a x b hne).symm
        · exact ((qV x hx hx').2 b hU).symm).symm
      have qA : Commute (q b) ((A.filter (¬p b ·)).map M).prod := commute_map_prod fun a ha => by
        rw [qb hU]
        refine commute_pass fun a' ha' => hM a' b a fun e => ?_
        have h₁ := (List.mem_filter.1 ha).2
        have h₂ := (List.mem_filter.1 ha').2
        simp only [decide_eq_true_eq] at h₁ h₂
        exact h₁ (e ▸ h₂)
      have qB : Commute (q b) ((B.filter U).map N).prod := commute_map_prod fun x hx => by
        rw [qb hU]
        exact commute_pass fun a _ => hN a b x fun e => hb (e ▸ List.mem_of_mem_filter hx)
      have hp := pass_mul (c := c) (M := M) (N := N) (b := b) (hA.filter (p b ·))
        (fun a _ => h a b) fun a _ a' _ => hM a b a'
      have hs : (A.map M).prod =
          ((A.filter (¬p b ·)).map M).prod * ((A.filter (p b ·)).map M).prod := by
        rw [← List.prod_append, ← List.map_append, pb']
      conv_lhs => rw [← pb', merge_append_cons (fun a ha => by simpa using (List.mem_filter.1 ha).2)
        fun a ha => by simpa using (List.mem_filter.1 ha).2]
      rw [← qb hU] at hp
      generalize ((A.filter (¬p b ·)).map M).prod = A₁ at *
      generalize ((A.filter (p b ·)).map M).prod = A₂ at *
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      generalize (B.map q).prod = Q at *
      generalize merge p M N (A.filter (p b ·)) (B.filter U) = m at *
      generalize ((B.filter U).map N).prod = n at *
      calc q b * Q * (A₁ * (N b * m)) = q b * A₁ * (N b * (Q * m)) := by
            rw [mul_assoc, ← mul_assoc Q, cA.eq, mul_assoc A₁, ← mul_assoc Q, cb.eq]
            simp only [mul_assoc]
        _ = A₁ * (q b * (N b * A₂)) * n * Q := by rw [ih, qA.eq]; simp only [mul_assoc]
        _ = A₁ * A₂ * N b * (q b * n) * Q := by rw [hp]; simp only [mul_assoc]
        _ = _ := by rw [qB.eq, hs]; simp only [mul_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hU)]
      obtain ⟨h₁, h₂⟩ := qb' hU
      have h₁ : Commute (q b) (A.map M).prod := commute_map_prod h₁
      have h₂ : Commute (q b) ((B.filter U).map N).prod := commute_map_prod fun x hx =>
        h₂ x (by simpa using (List.mem_filter.1 hx).2)
      rw [List.map_cons, List.prod_cons, mul_assoc, ih hB hA pA pB qU qV, ← mul_assoc,
        (h₁.mul_right h₂).eq, mul_assoc]

/-- The merged product does not depend on which list is named first. -/
theorem merge_comm {p' : α → β → Prop} {A : List α} {B : List β}
    (h : ∀ a ∈ A, ∀ b ∈ B, (p' a b ↔ ¬p b a)) : merge p M N A B = merge p' N M B A := by
  induction A generalizing B with
  | nil => cases B <;> simp [merge]
  | cons a A ih =>
    induction B with
    | nil => simp [merge]
    | cons b B ihB =>
      have hb := h a (List.mem_cons_self ..) b (List.mem_cons_self ..)
      rw [merge, merge]
      by_cases hp : p b a
      · rw [if_pos hp, if_neg (by simpa [hb] using hp),
          ihB fun a ha b hb => h a ha b (List.mem_cons_of_mem _ hb)]
      · rw [if_neg hp, if_pos (hb.2 hp), ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb]

end FurtherTheory.FockRosly
