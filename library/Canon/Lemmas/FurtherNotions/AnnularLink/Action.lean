/-
Sets on which the annular Temperley–Lieb diagrams act, by generators and relations.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Common

/-!
# Annular actions

The elements of a graded set are continued outwards: a curve is added between neighbouring outer
points, neighbouring points are joined, and the outer circle is turned by one point.

## Main definitions

* `FurtherNotions.AnnularLink.AnnularAction A`: the three operations on a graded set and their
  relations.
* `FurtherNotions.AnnularLink.AnnularAction.dual`: the action on the maps out of the set.
* `FurtherNotions.AnnularLink.AnnularAction.Made`: the elements made from one element.

## Main results

* `FurtherNotions.AnnularLink.AnnularAction.Added.join`: joined points and the last new curve.
-/

universe u v

namespace FurtherNotions.AnnularLink

/-- The operations that continue annular diagrams outwards, on a set graded by the number of outer
points: a new curve between the points `i` and `i + 1`, these points joined, and the circle turned
by one point, with the relations that isotopies give. -/
structure AnnularAction (A : ℕ → Type u) where
  /-- A new curve that joins the outer points numbered `i` and `i + 1`. -/
  add {N : ℕ} (i : ℕ) (h : i ≤ N) : A N → A (N + 2)
  /-- The outer points numbered `i` and `i + 1` joined. -/
  join {N : ℕ} (i : ℕ) (h : i ≤ N) : A (N + 2) → A N
  /-- The outer circle turned by one point. -/
  turn {N : ℕ} : Equiv.Perm (A N)
  add_add {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) (x : A N) :
    add (j + 2) (by omega) (add i (by omega) x) = add i (by omega) (add j hj x)
  join_join {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) (x : A (N + 2 + 2)) :
    join i (by omega) (join (j + 2) (by omega) x) = join j hj (join i (by omega) x)
  join_add_of_le {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) (x : A (N + 2)) :
    join (j + 2) (by omega) (add i (by omega) x) = add i (by omega) (join j hj x)
  join_add_of_ge {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) (x : A (N + 2)) :
    join i (by omega) (add (j + 2) (by omega) x) = add j hj (join i (by omega) x)
  join_succ_add {N i : ℕ} (h : i + 1 ≤ N) (x : A N) : join (i + 1) h (add i (by omega) x) = x
  join_add_succ {N i : ℕ} (h : i + 1 ≤ N) (x : A N) : join i (by omega) (add (i + 1) h x) = x
  turn_add {N i : ℕ} (h : i + 1 ≤ N) (x : A N) :
    turn (add i (by omega) x) = add (i + 1) h (turn x)
  turn_join {N i : ℕ} (h : i + 1 ≤ N) (x : A (N + 2)) :
    turn (join i (by omega) x) = join (i + 1) h (turn x)
  turn_add_last {N : ℕ} (x : A N) : turn (add N le_rfl x) = turn.symm (add 0 (Nat.zero_le N) x)
  join_last_turn {N : ℕ} (x : A (N + 2)) :
    join N le_rfl (turn.symm x) = join 0 (Nat.zero_le N) (turn x)
  turn_zero (x : A 0) : turn x = x

namespace AnnularAction

variable {A : ℕ → Type u} {B : ℕ → Type v} (M : AnnularAction A)

/-- A new curve moves back when the outer circle turns back. -/
theorem symm_turn_add {N i : ℕ} (h : i + 1 ≤ N) (x : A N) :
    M.turn.symm (M.add (i + 1) h x) = M.add i (by omega) (M.turn.symm x) := by
  rw [Equiv.symm_apply_eq, turn_add, Equiv.apply_symm_apply]

/-- Joined points move back when the outer circle turns back. -/
theorem symm_turn_join {N i : ℕ} (h : i + 1 ≤ N) (x : A (N + 2)) :
    M.turn.symm (M.join (i + 1) h x) = M.join i (by omega) (M.turn.symm x) := by
  rw [Equiv.symm_apply_eq, turn_join, Equiv.apply_symm_apply]

/-- The maps out of a set with an annular action, on which it acts inside out. -/
def dual (C : Type v) : AnnularAction fun N => A N → C where
  add i h f := f ∘ M.join i h
  join i h f := f ∘ M.add i h
  turn := M.turn.arrowCongr (Equiv.refl C)
  add_add hij hj f := funext fun x => congrArg f (M.join_join hij hj x)
  join_join hij hj f := funext fun x => congrArg f (M.add_add hij hj x)
  join_add_of_le hij hj f := funext fun x => congrArg f (M.join_add_of_ge hij hj x)
  join_add_of_ge hij hj f := funext fun x => congrArg f (M.join_add_of_le hij hj x)
  join_succ_add h f := funext fun x => congrArg f (M.join_add_succ h x)
  join_add_succ h f := funext fun x => congrArg f (M.join_succ_add h x)
  turn_add h f := funext fun x => congrArg f (M.symm_turn_join h x).symm
  turn_join h f := funext fun x => congrArg f (M.symm_turn_add h x).symm
  turn_add_last f := funext fun x => congrArg f (M.join_last_turn x)
  join_last_turn f := funext fun x => congrArg f (M.turn_add_last x)
  turn_zero f := funext fun x => congrArg f ((Equiv.symm_apply_eq _).2 (M.turn_zero x).symm)

/-- Two sets with annular actions, acted on together. -/
def prod (M' : AnnularAction B) : AnnularAction fun N => A N × B N where
  add i h := Prod.map (M.add i h) (M'.add i h)
  join i h := Prod.map (M.join i h) (M'.join i h)
  turn := M.turn.prodCongr M'.turn
  add_add hij hj _ := Prod.ext (M.add_add hij hj _) (M'.add_add hij hj _)
  join_join hij hj _ := Prod.ext (M.join_join hij hj _) (M'.join_join hij hj _)
  join_add_of_le hij hj _ := Prod.ext (M.join_add_of_le hij hj _) (M'.join_add_of_le hij hj _)
  join_add_of_ge hij hj _ := Prod.ext (M.join_add_of_ge hij hj _) (M'.join_add_of_ge hij hj _)
  join_succ_add h _ := Prod.ext (M.join_succ_add h _) (M'.join_succ_add h _)
  join_add_succ h _ := Prod.ext (M.join_add_succ h _) (M'.join_add_succ h _)
  turn_add h _ := Prod.ext (M.turn_add h _) (M'.turn_add h _)
  turn_join h _ := Prod.ext (M.turn_join h _) (M'.turn_join h _)
  turn_add_last _ := Prod.ext (M.turn_add_last _) (M'.turn_add_last _)
  join_last_turn _ := Prod.ext (M.join_last_turn _) (M'.join_last_turn _)
  turn_zero _ := Prod.ext (M.turn_zero _) (M'.turn_zero _)

/-- An operation that commutes with turning by one point commutes with every turn. -/
theorem _root_.FurtherNotions.AnnularLink.apply_zpow {α : Type u} {β : Type v} {σ : Equiv.Perm α}
    {τ : Equiv.Perm β} {f : α → β} (h : ∀ x, f (σ x) = τ (f x)) (c : ℤ) (x : α) :
    f ((σ ^ c) x) = (τ ^ c) (f x) := by
  have h' : ∀ x, f (σ⁻¹ x) = τ⁻¹ (f x) := fun x => by
    rw [Equiv.Perm.eq_inv_iff_eq, ← h]
    exact congrArg f (σ.apply_symm_apply x)
  induction c using Int.induction_on generalizing x with
  | zero => rfl
  | succ c ih => rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, ih, h]; rfl
  | pred c ih => rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, ih, h']; rfl

/-- Turning maps is turning their arguments back. -/
theorem dual_turn_zpow {C : Type v} {N : ℕ} (c : ℤ) (f : A N → C) :
    ((M.dual C).turn ^ c) f = f ∘ (M.turn ^ (-c)) := by
  induction c using Int.induction_on generalizing f with
  | zero => rfl
  | succ c ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, neg_add_rev, zpow_add, zpow_neg_one]
    rfl
  | pred c ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, neg_sub, sub_neg_eq_add, zpow_one_add, neg_neg]
    rfl

/-! ### Elements made from one element -/

variable {n : ℕ} (x₀ : A n)

/-- The elements made from `x₀` with `k` new curves and joined pairs of points, the outer circle
being turned in between. -/
inductive Made : ℕ → ∀ {N : ℕ}, A N → Prop
  | start (c : ℤ) : Made 0 ((M.turn ^ c) x₀)
  | add (c : ℤ) {k N i : ℕ} (h : i ≤ N) {x : A N} (hx : Made k x) :
    Made (k + 1) ((M.turn ^ c) (M.add i h x))
  | join (c : ℤ) {k N i : ℕ} (h : i ≤ N) {x : A (N + 2)} (hx : Made k x) :
    Made (k + 1) ((M.turn ^ c) (M.join i h x))

variable {M x₀} {k N : ℕ}

/-- A made element may be turned. -/
theorem Made.turn {x : A N} (hx : Made M x₀ k x) (c : ℤ) : Made M x₀ k ((M.turn ^ c) x) := by
  cases hx with
  | start a => rw [← Equiv.Perm.mul_apply, ← zpow_add]; exact .start _
  | add a h hx => rw [← Equiv.Perm.mul_apply, ← zpow_add]; exact .add _ h hx
  | join a h hx => rw [← Equiv.Perm.mul_apply, ← zpow_add]; exact .join _ h hx

/-- A made element may be turned back by one point. -/
theorem Made.turn_symm {x : A N} (hx : Made M x₀ k x) : Made M x₀ k (M.turn.symm x) := by
  have := hx.turn (-1)
  rwa [zpow_neg_one] at this

/-- A new curve on a made element. -/
theorem Made.add' {x : A N} (hx : Made M x₀ k x) {i : ℕ} (h : i ≤ N) :
    Made M x₀ (k + 1) (M.add i h x) :=
  .add 0 h hx

/-- Joined points of a made element. -/
theorem Made.join' {x : A (N + 2)} (hx : Made M x₀ k x) {i : ℕ} (h : i ≤ N) :
    Made M x₀ (k + 1) (M.join i h x) :=
  .join 0 h hx

variable (M x₀ k) in
/-- The elements whose last operation is a new curve, between neighbours of one period or across
the cut between the periods. -/
inductive Added : ∀ {N : ℕ}, A N → Prop
  | add {N i : ℕ} (h : i ≤ N) {x : A N} (hx : Made M x₀ k x) : Added (M.add i h x)
  | wrap {N : ℕ} {x : A N} (hx : Made M x₀ k x) : Added (M.turn (M.add N le_rfl x))

/-- A new curve stays the last one when the outer circle turns. -/
theorem Added.turn {x : A N} (hx : Added M x₀ k x) (c : ℤ) : Added M x₀ k ((M.turn ^ c) x) := by
  have h₁ : ∀ {N : ℕ} {x : A N}, Added M x₀ k x → Added M x₀ k (M.turn x) := by
    intro N x h
    cases h with
    | @add N i hi y hy =>
      rcases hi.eq_or_lt with rfl | h'
      · exact .wrap hy
      · rw [M.turn_add h']
        exact .add _ (hy.turn 1)
    | wrap hy =>
      rw [M.turn_add_last, Equiv.apply_symm_apply]
      exact .add _ hy
  have h₂ : ∀ {N : ℕ} {x : A N}, Added M x₀ k x → Added M x₀ k (M.turn.symm x) := by
    intro N x h
    cases h with
    | @add N i hi y hy =>
      rcases i with _ | i
      · rw [← M.turn_add_last]
        exact .wrap hy
      · rw [M.symm_turn_add hi]
        exact .add _ hy.turn_symm
    | wrap hy =>
      rw [Equiv.symm_apply_apply]
      exact .add _ hy
  induction c using Int.induction_on with
  | zero => exact hx
  | succ c ih =>
    rw [add_comm, zpow_one_add]
    exact h₁ ih
  | pred c ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
    exact h₂ ih

variable (M) in
/-- A circle around the hole, drawn around an element without outer points. -/
def loop (x : A 0) : A 0 :=
  M.join 0 le_rfl (M.turn (M.add 0 le_rfl x))

variable (M x₀ k) in
/-- The elements whose last operations draw a circle around the hole. -/
inductive Looped : ∀ {N : ℕ}, A N → Prop
  | loop {x : A 0} (hx : Made M x₀ k x) : Looped (M.loop x)

/-- Joined points next to a new curve or away from it: the curve is pulled straight, or the
operations are exchanged, unless the two ends of the curve are joined. -/
theorem Made.join_add {x : A N} (hx : Made M x₀ k x) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hij : i ≠ j) :
    Made M x₀ k (M.join i hi (M.add j hj x)) ∨ Added M x₀ (k + 1) (M.join i hi (M.add j hj x)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rcases (show j = i + 1 ∨ i + 2 ≤ j by omega) with rfl | h'
    · exact Or.inl (by rwa [M.join_add_succ])
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
      rw [M.join_add_of_ge (by omega) (by omega)]
      exact Or.inr (.add _ (hx.join' _))
  · rcases (show i = j + 1 ∨ j + 2 ≤ i by omega) with rfl | h'
    · exact Or.inl (by rwa [M.join_succ_add])
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
      rw [M.join_add_of_le (by omega) (by omega)]
      exact Or.inr (.add _ (hx.join' _))

/-- Joined points and the last new curve of an element: the new curve becomes a circle or is pulled
straight, or the operations are exchanged, or a circle around the hole arises. -/
theorem Added.join {x : A (N + 2)} (hx : Added M x₀ k x) {i : ℕ} (h : i ≤ N) :
    (∃ y, x = M.add i h y) ∨ Made M x₀ k (M.join i h x) ∨ Added M x₀ (k + 1) (M.join i h x) ∨
      Looped M x₀ k (M.join i h x) := by
  cases hx with
  | @add N j hj y hy =>
    by_cases hij : i = j
    · subst hij
      exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ((hy.join_add h hj hij).imp_right Or.inl)
  | @wrap N y hy =>
    right
    rcases N with _ | m
    · obtain rfl : i = 0 := by omega
      exact Or.inr (Or.inr (.loop hy))
    · rcases i with _ | i
      · left
        rw [← M.join_last_turn, M.symm_turn_add le_rfl, M.join_succ_add]
        exact hy.turn_symm
      · rw [← M.turn_join h]
        rcases hy.join_add (i := i) (by omega) le_rfl (by omega) with h' | h'
        · exact Or.inl (h'.turn 1)
        · exact Or.inr (Or.inl (h'.turn 1))

/-- Without outer points there is nothing to turn. -/
theorem turn_zpow_zero (c : ℤ) (x : A 0) : (M.turn ^ c) x = x :=
  (apply_zpow (τ := 1) (f := id) M.turn_zero c x).trans (by rw [one_zpow]; rfl)

/-- A circle around the hole is drawn only where there are no outer points. -/
theorem Looped.eq_zero {x : A N} (hx : Looped M x₀ k x) : N = 0 := by
  cases hx
  rfl

/-- A circle around the hole stays the last one when the outer circle turns. -/
theorem Looped.turn {x : A N} (hx : Looped M x₀ k x) (c : ℤ) : Looped M x₀ k ((M.turn ^ c) x) := by
  cases hx with
  | loop hy =>
    rw [turn_zpow_zero]
    exact .loop hy

variable (M x₀) in
/-- The elements made from `x₀` without new curves. -/
inductive Joined : ∀ {N : ℕ}, A N → Prop
  | start : Joined x₀
  | turn (c : ℤ) {N : ℕ} {x : A N} (hx : Joined x) : Joined ((M.turn ^ c) x)
  | join {N i : ℕ} (h : i ≤ N) {x : A (N + 2)} (hx : Joined x) : Joined (M.join i h x)

/-- Joining points lowers their number. -/
theorem Joined.eq_or_le {x : A N} (hx : Joined M x₀ x) :
    (∃ c : ℤ, (⟨N, x⟩ : Σ N, A N) = ⟨n, (M.turn ^ c) x₀⟩) ∨ N + 2 ≤ n := by
  induction hx with
  | start => exact Or.inl ⟨0, rfl⟩
  | turn c _ ih =>
    refine ih.imp_left ?_
    rintro ⟨c', h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    refine ⟨c + c', ?_⟩
    rw [eq_of_heq h, ← Equiv.Perm.mul_apply, ← zpow_add]
  | join h _ ih =>
    right
    rcases ih with ⟨c', h⟩ | h
    · exact (Sigma.mk.inj_iff.1 h).1.le
    · omega

/-- Maps that respect the operations keep the way in which an element is made. -/
theorem Made.map {M' : AnnularAction B} {f : ∀ N, A N → B N}
    (hadd : ∀ {N i} (h : i ≤ N) (x : A N), f _ (M.add i h x) = M'.add i h (f _ x))
    (hjoin : ∀ {N i} (h : i ≤ N) (x : A (N + 2)), f _ (M.join i h x) = M'.join i h (f _ x))
    (hturn : ∀ {N} (x : A N), f _ (M.turn x) = M'.turn (f _ x)) {x : A N} (hx : Made M x₀ k x) :
    Made M' (f n x₀) k (f N x) := by
  induction hx with
  | start c =>
    rw [apply_zpow hturn]
    exact .start c
  | add c h _ ih =>
    rw [apply_zpow hturn, hadd]
    exact .add c h ih
  | join c h _ ih =>
    rw [apply_zpow hturn, hjoin]
    exact .join c h ih

/-- Elements are made in several stages. -/
theorem Made.trans {m l : ℕ} {y : A m} {x : A N} (hy : Made M x₀ k y) (hx : Made M y l x) :
    Made M x₀ (k + l) x := by
  induction hx with
  | start c => exact hy.turn c
  | add c h _ ih => exact .add c h ih
  | join c h _ ih => exact .join c h ih

end AnnularAction

end FurtherNotions.AnnularLink
