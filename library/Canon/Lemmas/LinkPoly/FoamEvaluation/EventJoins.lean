/-
Events joined without crossings and the sign of the permutation they give.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventGauge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Joined events

The events of two levels are read as one list: those of the upper level, then those of the lower
one backwards with ups and downs exchanged.  The references by number are then those of the one
list, and arcs between the levels that do not cross join neighbours, innermost first.  The
permutation by which they send the downs to the ups has the sign of the gauge of the list and the
number of pairs whose down comes first.

* `GlFoam.turnEvents`: a list backwards with ups and downs exchanged; it has the same gauge.
* `GlFoam.IsEventJoin`: lists that are joined in this way, with the number of pairs down first.
* `GlFoam.IsEventJoin.insert`, `GlFoam.IsEventJoin.flatMap`: such lists nest.
* `GlFoam.IsEventJoin.exists_perm`: the permutation and its sign.
* `GlFoam.even_circles_numbered`: its circles with references by number.
-/

namespace GlFoam

variable {α : Type*}

/-- The events backwards, ups and downs exchanged. -/
def turnEvents (L : List (Bool × α)) : List (Bool × α) :=
  (L.map fun x => (!x.1, x.2)).reverse

/-- Turning a list puts its turned head last. -/
theorem turnEvents_cons (x : Bool × α) (L : List (Bool × α)) :
    turnEvents (x :: L) = turnEvents L ++ [(!x.1, x.2)] := by
  simp [turnEvents]

/-- Turning a concatenation turns the parts and exchanges them. -/
theorem turnEvents_append (A B : List (Bool × α)) :
    turnEvents (A ++ B) = turnEvents B ++ turnEvents A := by
  simp [turnEvents]

/-- The ups of the turned list are the downs backwards, and the other way round. -/
theorem eventPoints_turnEvents (up : Bool) (L : List (Bool × α)) :
    eventPoints up (turnEvents L) = (eventPoints (!up) L).reverse := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨b, p⟩ := x
    rw [turnEvents_cons, eventPoints_append, ih]
    cases b <;> cases up <;> simp [eventPoints]

/-- Turning negates the excess of ups. -/
theorem eventExcess_turnEvents (L : List (Bool × α)) :
    eventExcess (turnEvents L) = -eventExcess L := by
  simp only [eventExcess, eventPoints_turnEvents, List.length_reverse, Bool.not_true,
    Bool.not_false]
  ring

/-- The gauge from another start. -/
theorem eventGauge_shift (c : ℤ) (L : List (Bool × α)) :
    eventGauge c L = eventGauge 0 L + c * (eventPoints true L).length := by
  induction L generalizing c with
  | nil => simp [eventGauge, eventPoints]
  | cons y L ih =>
    obtain ⟨b, q⟩ := y
    cases b <;> simp only [eventGauge, eventPoints, if_true, if_false, Bool.false_eq_true,
        List.length_cons, zero_add, zero_sub]
    · rw [ih (c - 1), ih (-1)]
      ring
    · rw [ih (c + 1), ih 1]
      push_cast
      ring

/-- Twice the gauge of the turned list, from any start. -/
theorem two_mul_eventGauge_turnEvents (L : List (Bool × α)) :
    ∀ e : ℤ, 2 * eventGauge e (turnEvents L) =
      2 * eventGauge 0 L + 2 * e * (eventPoints false L).length -
        2 * (eventPoints false L).length * eventExcess L +
        eventExcess L * (1 - eventExcess L) := by
  induction L with
  | nil => intro e; simp [turnEvents, eventGauge, eventPoints, eventExcess]
  | cons x L ih =>
    intro e
    obtain ⟨b, p⟩ := x
    rw [turnEvents_cons, eventGauge_append, mul_add, ih, eventExcess_turnEvents]
    cases b <;> simp only [eventGauge, eventPoints, eventExcess, Bool.not_true, Bool.not_false,
        if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, List.length_cons, zero_add,
        zero_sub]
    · rw [eventGauge_shift (-1) L]
      push_cast
      ring
    · rw [eventGauge_shift 1 L]
      push_cast
      ring

/-- A balanced list has the gauge of the turned one. -/
theorem eventGauge_turnEvents {L : List (Bool × α)} (h : eventExcess L = 0) :
    eventGauge 0 (turnEvents L) = eventGauge 0 L := by
  have := two_mul_eventGauge_turnEvents L 0
  rw [h] at this
  linarith

/-- Lists built up by inserting pairs of neighbours that `J` joins, an up and a down, with the
number of pairs in which the down comes first. -/
inductive IsEventJoin (J : α → α → Prop) : List (Bool × α) → ℤ → Prop
  | nil : IsEventJoin J [] 0
  | pair {A B : List (Bool × α)} {e : ℤ} (b : Bool) (x y : α) :
      IsEventJoin J (A ++ B) e → J x y →
        IsEventJoin J (A ++ (b, x) :: (!b, y) :: B) (e + if b then 0 else 1)

namespace IsEventJoin

variable {J : α → α → Prop} {L : List (Bool × α)} {e : ℤ}

/-- Joined events balance. -/
theorem eventExcess_eq_zero (h : IsEventJoin J L e) : eventExcess L = 0 := by
  induction h with
  | nil => rfl
  | @pair A B e b x y _ _ ih =>
    rw [eventExcess_append] at ih
    rw [eventExcess_append, ← ih]
    cases b <;> simp [eventExcess, eventPoints]

/-- A joined list may be put anywhere into another one. -/
theorem insert {A B : List (Bool × α)} {f : ℤ} (h : IsEventJoin J L e)
    (h' : IsEventJoin J (A ++ B) f) : IsEventJoin J (A ++ L ++ B) (f + e) := by
  induction h with
  | nil => simpa using h'
  | @pair P Q e b x y _ hxy ih =>
    have := IsEventJoin.pair (A := A ++ P) (B := Q ++ B) b x y (by simpa using ih) hxy
    simpa [add_assoc] using this

/-- Two levels joined segment by segment are joined. -/
theorem flatMap {ι : Type*} {f g : ι → List (Bool × α)} {c : ι → ℤ} :
    ∀ {l : List ι}, (∀ r ∈ l, IsEventJoin J (f r ++ turnEvents (g r)) (c r)) →
      IsEventJoin J (l.flatMap f ++ turnEvents (l.flatMap g)) (l.map c).sum
  | [], _ => by simpa [turnEvents] using IsEventJoin.nil
  | r :: l, h => by
    have := (flatMap (l := l) fun s hs => h s (List.mem_cons_of_mem r hs)).insert
      (h r List.mem_cons_self)
    simpa [turnEvents_append] using this

/-- Events that continue from the one level to the other, one joined to the next. -/
theorem through (hJ : ∀ ⦃x y⦄, J x y → J y x) :
    ∀ {l l' : List (Bool × α)}, List.Forall₂ (fun x y => x.1 = y.1 ∧ J x.2 y.2) l l' →
      IsEventJoin J (l ++ turnEvents l') ((eventPoints false l).length : ℤ)
  | [], [], .nil => by simpa [turnEvents, eventPoints] using IsEventJoin.nil
  | (b, x) :: l, (b', y) :: l', .cons ⟨hb, hxy⟩ h => by
    obtain rfl : b = b' := hb
    have h2 : IsEventJoin J ([(b, x)] ++ [(!b, y)]) (0 + if b then 0 else 1) :=
      IsEventJoin.pair (A := []) (B := []) b x y (by simpa using IsEventJoin.nil) hxy
    have := (through hJ h).insert h2
    cases b <;> simpa [turnEvents_cons, eventPoints, add_comm] using this

/-- **The sign of joined events.**  The joins send the downs to the ups by a permutation of the
sign of the gauge and the pairs with the down first. -/
theorem exists_perm (hJ : ∀ ⦃x y⦄, J x y → J y x) (h : IsEventJoin J L e) :
    ∀ n (hu : (eventPoints true L).length = n) (hd : (eventPoints false L).length = n),
      ∃ π : Equiv.Perm (Fin n),
        (∀ k : Fin n, J ((eventPoints false L)[(k : ℕ)]'(hd ▸ k.isLt))
          ((eventPoints true L)[((π k) : ℕ)]'(hu ▸ (π k).isLt))) ∧
        Equiv.Perm.sign π = (eventGauge 0 L + e).negOnePow := by
  induction h with
  | nil =>
    rintro n rfl -
    exact ⟨1, fun k => k.elim0, by simp [eventGauge]⟩
  | @pair A B e b x y hAB hxy ih =>
    intro n hu hd
    have hbal := hAB.eventExcess_eq_zero
    have hsplit : ∀ up, (eventPoints up (A ++ (b, x) :: (!b, y) :: B)) =
        eventPoints up A ++ (if b = up then x else y) :: eventPoints up B := fun up => by
      cases b <;> cases up <;> simp [eventPoints_append, eventPoints]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
      rw [hsplit, List.length_append, List.length_cons] at hu
      omega⟩
    have hu' : (eventPoints true (A ++ B)).length = n := by
      rw [hsplit] at hu
      simp only [eventPoints_append, List.length_append, List.length_cons] at hu ⊢
      omega
    have hd' : (eventPoints false (A ++ B)).length = n := by
      rw [hsplit] at hd
      simp only [eventPoints_append, List.length_append, List.length_cons] at hd ⊢
      omega
    obtain ⟨π, hπ, hsign⟩ := ih n hu' hd'
    have hp : (eventPoints true A).length < n + 1 := by
      simp only [eventPoints_append, List.length_append] at hu'
      omega
    have hq : (eventPoints false A).length < n + 1 := by
      simp only [eventPoints_append, List.length_append] at hd'
      omega
    obtain ⟨p, hp'⟩ : ∃ p : Fin (n + 1), (p : ℕ) = (eventPoints true A).length := ⟨⟨_, hp⟩, rfl⟩
    obtain ⟨q, hq'⟩ : ∃ q : Fin (n + 1), (q : ℕ) = (eventPoints false A).length := ⟨⟨_, hq⟩, rfl⟩
    let τ : Equiv.Perm (Fin (n + 1)) :=
      p.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, π) * q.cycleRange
    have hτq : τ q = p := by
      simp [τ, Fin.cycleRange_self, Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]
    have hτ : ∀ a, τ (q.succAbove a) = p.succAbove (π a) := fun a => by
      simp [τ, Fin.cycleRange_succAbove, Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]
    obtain ⟨hat, hoff⟩ := getElem_append_cons_succAbove (eventPoints true A) (eventPoints true B)
      (if b = true then x else y) (by simpa [eventPoints_append] using hu') p hp'
    obtain ⟨hat', hoff'⟩ := getElem_append_cons_succAbove (eventPoints false A)
      (eventPoints false B) (if b = false then x else y)
      (by simpa [eventPoints_append] using hd') q hq'
    refine ⟨τ, fun k => ?_, ?_⟩
    · simp only [hsplit]
      obtain rfl | hk := eq_or_ne k q
      · simp only [hτq, hat, hat']
        cases b
        · simpa using hxy
        · simpa using hJ hxy
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
        simp only [hτ, hoff, hoff']
        simpa only [eventPoints_append] using hπ a
    · have hs : Equiv.Perm.sign τ = ((p : ℤ) + q).negOnePow * Equiv.Perm.sign π := by
        simp only [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Fin.sign_cycleRange,
          Equiv.Perm.decomposeFin.symm_sign, if_true, one_mul, Int.negOnePow_add]
        rw [Int.negOnePow_def, Int.negOnePow_def, zpow_natCast, zpow_natCast]
        rw [mul_right_comm]
      rw [hs, hsign, ← Int.negOnePow_add, Int.negOnePow_eq_iff, eventGauge_insert, eventExcess,
        ← hp', ← hq']
      refine ⟨(q : ℤ), ?_⟩
      cases b <;> push_cast <;> ring

end IsEventJoin

/-- Downs led to the ups by `π`, and references from the ups back by number: the circles and the
numbers have the parity of the sign of `π`. -/
theorem even_circles_numbered {V K : Type*} [Fintype K] [DecidableEq K] {u d : K → V}
    (hu : Function.Injective u) (hd : Function.Injective d) (hud : ∀ a b, u a ≠ d b)
    (π : Equiv.Perm K) :
    Even (arcCircleCount (Sum.elim d u) (Sum.elim (u ∘ π) d) + Fintype.card K) ↔
      Equiv.Perm.sign π = 1 := by
  rw [← even_card_cycles_add_card_iff π]
  rw [arcCircleCount_eq_card_cycles (Sum.elim d u) (Sum.elim (u ∘ π) d) (Sum.elim π id) π Sum.inr]
  · rintro (a | a) (a' | a') h <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
    · exact absurd h (hud _ _)
    · rw [Sum.elim_inl, Sum.elim_inr, id, hu h]
    · rw [Sum.elim_inr, Sum.elim_inl, id, hd h]
      exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    · exact absurd h (hud _ _).symm
  · rintro (a | a)
    · exact .rel _ _ rfl
    · exact .refl _
  · exact fun _ => rfl
  · exact fun b => (Relation.EqvGen.rel (Sum.inr b) (Sum.inl b) rfl).trans _ _ _ (.rel _ _ rfl)

end GlFoam
