/-
The strands inside a marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Glue
import Canon.Lemmas.LinkPoly.KauffmanStacking

/-!
# The strands inside a marked code

The strands inside the circle of a marked code are arcs, each running from a marked crossing at
which it enters to one at which it leaves, and closed curves.  The arcs pair the entering marked
crossings with the leaving ones.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.IsStrandFun`: functions constant along the strands inside.
* `LinkPoly.Mutation.MarkedCode.OnArc`: the darts on strands through marked crossings.
* `LinkPoly.Mutation.MarkedCode.exitPoint`, `LinkPoly.Mutation.MarkedCode.toExit`: the marked
  crossing at which the arc through a dart leaves, and the number of passages up to there.

## Main statements

* `LinkPoly.Mutation.MarkedCode.exitPoint_bijOn`: the arcs pair the two kinds of marked
  crossings.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (arrival out_arrival arrival_opp arrival_eq_or arrival_of_out_eq_false
  componentOf_eq_iff_sameCycle_arrival)

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-- A function on the darts that is constant along the strands inside. -/
structure IsStrandFun {α : Type*} (f : T.code.Dart → α) : Prop where
  /-- The two ends of an arc inside have one value. -/
  edge : ∀ d, T.region d = some true → f (T.code.edge d) = f d
  /-- The two darts of a passage inside have one value. -/
  opp : ∀ d, T.OnSide true d.1 → f (T.code.opp d) = f d

/-- A dart on a strand through a marked crossing other than the circle. -/
def OnArc (d : T.code.Dart) : Prop :=
  ∃ p, T.code.componentOf d = T.code.componentOf (T.mark p, 0)

instance (d : T.code.Dart) : Decidable (T.OnArc d) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The arriving dart of a marked crossing at which a strand leaves the disc. -/
def IsExit (x : T.code.Dart) : Prop :=
  ∃ q, T.dir q = false ∧ x = (T.mark q, 0)

instance (x : T.code.Dart) : Decidable (T.IsExit x) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The darts at which a passage inside can arrive. -/
def IsEntry (x : T.code.Dart) : Prop :=
  T.ori.out x = false ∧ (T.region x = some true ∨ ∃ p, x = (T.mark p, 2))

variable {T}

/-- A dart inside is at an inside crossing or is the inward dart of a marked one. -/
theorem eq_mark_or_onSide {d : T.code.Dart} (h : T.region d = some true) :
    T.OnSide true d.1 ∨ ∃ p, d = (T.mark p, 0) := by
  by_cases hm : T.IsMarked d.1
  · obtain ⟨p, hp⟩ := hm
    obtain ⟨c, i⟩ := d
    obtain rfl : T.mark p = c := hp
    rw [T.region_mark] at h
    split_ifs at h with h1 h2
    · exact Or.inr ⟨p, by rw [h1]⟩
    · simp at h
  · rw [T.region_of_not_isMarked hm] at h
    exact Or.inl ⟨hm, Option.some.inj h⟩

/-- The opposite dart at an inside crossing is inside. -/
theorem region_opp {d : T.code.Dart} (h : T.OnSide true d.1) :
    T.region (T.code.opp d) = some true := by
  have hd : (T.code.opp d).1 = d.1 := rfl
  rw [T.region_of_not_isMarked (by rw [hd]; exact h.1), hd, h.2]

/-- The passage through an inside dart arrives at an entry. -/
theorem isEntry_arrival {d : T.code.Dart} (h : T.region d = some true) :
    T.IsEntry (arrival T.ori d) := by
  refine ⟨out_arrival T.ori d, ?_⟩
  rcases arrival_eq_or T.ori d with e | e <;> rw [e]
  · exact Or.inl h
  · rcases eq_mark_or_onSide h with hs | ⟨p, rfl⟩
    · exact Or.inl (region_opp hs)
    · exact Or.inr ⟨p, rfl⟩

/-- After an entry that is no exit the strand stays inside. -/
theorem region_opp_of_isEntry {x : T.code.Dart} (hx : T.IsEntry x) (hne : ¬ T.IsExit x) :
    T.region (T.code.opp x) = some true := by
  rcases hx.2 with h | ⟨p, rfl⟩
  · rcases eq_mark_or_onSide h with hs | ⟨p, rfl⟩
    · exact region_opp hs
    · exact absurd ⟨p, hx.1, rfl⟩ hne
  · show T.region (T.mark p, 2 + 2) = some true
    rw [T.region_mark]
    rfl

/-- The next passage of a strand inside. -/
theorem region_nextPass {x : T.code.Dart} (hx : T.IsEntry x) (hne : ¬ T.IsExit x) :
    T.region (nextPass T.code x) = some true := by
  rw [nextPass_apply, T.region_edge]
  exact region_opp_of_isEntry hx hne

/-- The passages after an entry, up to the exit. -/
theorem isEntry_iterate {x : T.code.Dart} (hx : T.IsEntry x) :
    ∀ n, (∀ k < n, ¬ T.IsExit ((nextPass T.code)^[k] x)) →
      T.IsEntry ((nextPass T.code)^[n] x) ∧
        (0 < n → T.region ((nextPass T.code)^[n] x) = some true) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨hx, fun h => absurd h (lt_irrefl 0)⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, -⟩ := ih fun k hk => hn k (Nat.lt_succ_of_lt hk)
    have h2 := region_nextPass h1 (hn n n.lt_succ_self)
    rw [Function.iterate_succ_apply']
    exact ⟨⟨(out_nextPass T.ori _).trans h1.1, Or.inl h2⟩, fun _ => h2⟩

/-- An arc reaches its exit. -/
theorem exists_exit {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d) :
    ∃ n, T.IsExit ((nextPass T.code)^[n] (arrival T.ori d)) := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨p, hp⟩ := ha
  obtain ⟨k, hk⟩ := ((componentOf_eq_iff_sameCycle_arrival T.ori _ _).1 hp).exists_nat_pow_eq
  have hper := pow_orderOf_eq_one (nextPass T.code)
  have hn : 0 < k + orderOf (nextPass T.code) :=
    Nat.add_pos_right _ (orderOf_pos (nextPass T.code))
  have hin := (isEntry_iterate (isEntry_arrival hd) _ fun k _ => hno k).2 hn
  have he : (nextPass T.code)^[k + orderOf (nextPass T.code)] (arrival T.ori d) =
      arrival T.ori (T.mark p, 0) := by
    rw [← Equiv.Perm.coe_pow, pow_add, hper, mul_one, hk]
  rw [he] at hin
  rcases hdir : T.dir p with _ | _
  · refine hno k ⟨p, hdir, ?_⟩
    rw [← Equiv.Perm.coe_pow, hk, arrival_of_out_eq_false]
    exact hdir
  · have e : arrival T.ori (T.mark p, 0) = (T.mark p, 2) := if_pos hdir
    rw [e, T.region_mark] at hin
    exact absurd hin (by decide)

variable (T) in
open Classical in
/-- The number of passages from an arriving dart up to the first exit, and zero if none comes. -/
noncomputable def stepsToExit (x : T.code.Dart) : ℕ :=
  if h : ∃ n, T.IsExit ((nextPass T.code)^[n] x) then Nat.find h else 0

variable (T) in
/-- The number of passages from a dart up to the exit of its arc, and zero off the arcs. -/
noncomputable def toExit (d : T.code.Dart) : ℕ :=
  T.stepsToExit (arrival T.ori d)

/-- The exit is reached after `toExit` passages, not earlier. -/
theorem toExit_spec {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d) :
    T.IsExit ((nextPass T.code)^[T.toExit d] (arrival T.ori d)) ∧
      ∀ k < T.toExit d, ¬ T.IsExit ((nextPass T.code)^[k] (arrival T.ori d)) := by
  have h := exists_exit hd ha
  rw [toExit, stepsToExit, dif_pos h]
  exact ⟨Nat.find_spec h, fun k hk => Nat.find_min h hk⟩

variable (T) in
/-- The marked crossing of the first exit after an arriving dart, and `0` if none comes. -/
noncomputable def exitAfter (x : T.code.Dart) : ZMod N :=
  if h : T.IsExit ((nextPass T.code)^[T.stepsToExit x] x) then h.choose else 0

variable (T) in
/-- The marked crossing at which the arc through a dart leaves, and `0` off the arcs. -/
noncomputable def exitPoint (d : T.code.Dart) : ZMod N :=
  T.exitAfter (arrival T.ori d)

/-- The exit of an arc is at its exit point. -/
theorem exitPoint_spec {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d) :
    T.dir (T.exitPoint d) = false ∧
      (nextPass T.code)^[T.toExit d] (arrival T.ori d) = (T.mark (T.exitPoint d), 0) := by
  have h : T.IsExit ((nextPass T.code)^[T.stepsToExit (arrival T.ori d)] (arrival T.ori d)) :=
    (toExit_spec hd ha).1
  rw [exitPoint, exitAfter, dif_pos h]
  exact h.choose_spec

/-- The numbers and the exit point are determined by the first exit. -/
theorem toExit_eq {d : T.code.Dart} {n : ℕ} {q : ZMod N} (hq : T.dir q = false)
    (hn : (nextPass T.code)^[n] (arrival T.ori d) = (T.mark q, 0))
    (hmin : ∀ k < n, ¬ T.IsExit ((nextPass T.code)^[k] (arrival T.ori d))) :
    T.toExit d = n ∧ T.exitPoint d = q := by
  have h : ∃ k, T.IsExit ((nextPass T.code)^[k] (arrival T.ori d)) := ⟨n, q, hq, hn⟩
  have e : T.toExit d = n := by
    rw [toExit, stepsToExit, dif_pos h, Nat.find_eq_iff]
    exact ⟨⟨q, hq, hn⟩, hmin⟩
  refine ⟨e, ?_⟩
  have he : T.IsExit ((nextPass T.code)^[T.stepsToExit (arrival T.ori d)] (arrival T.ori d)) := by
    rw [show T.stepsToExit (arrival T.ori d) = n from e]; exact ⟨q, hq, hn⟩
  rw [exitPoint, exitAfter, dif_pos he]
  have := he.choose_spec.2
  conv_lhs at this => rw [show T.stepsToExit (arrival T.ori d) = n from e, hn]
  rw [Prod.mk.injEq] at this
  exact (T.mark_injective this.1).symm

/-- At an exit. -/
theorem toExit_mark {q : ZMod N} (hq : T.dir q = false) :
    T.toExit (T.mark q, 0) = 0 ∧ T.exitPoint (T.mark q, 0) = q :=
  toExit_eq hq (arrival_of_out_eq_false T.ori hq) fun k hk => absurd hk k.not_lt_zero

/-- The strand steps from an inside dart at which it leaves. -/
theorem arrival_edge {d : T.code.Dart} (hout : T.ori.out d = true) :
    arrival T.ori (T.code.edge d) = nextPass T.code (arrival T.ori d) := by
  have h : arrival T.ori d = T.code.opp d := if_pos hout
  rw [h, nextPass_apply, T.code.opp_opp, arrival_of_out_eq_false]
  rw [T.ori.out_edge, hout]
  rfl

/-- Along an arc the exit point is constant and the number of passages left goes down by one. -/
theorem toExit_edge {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d)
    (hout : T.ori.out d = true) :
    T.toExit d = T.toExit (T.code.edge d) + 1 ∧ T.exitPoint (T.code.edge d) = T.exitPoint d := by
  obtain ⟨-, hmin⟩ := toExit_spec hd ha
  obtain ⟨hdir, hn⟩ := exitPoint_spec hd ha
  have h0 : T.toExit d ≠ 0 := by
    intro e
    rw [e, Function.iterate_zero_apply] at hn
    have hout' : T.ori.out (T.mark (T.exitPoint d), 0) = false := hdir
    rcases arrival_eq_or T.ori d with e' | e'
    · rw [e'] at hn
      rw [hn, hout'] at hout
      cases hout
    · rw [e'] at hn
      have hd' : d = (T.mark (T.exitPoint d), 2) :=
        ((T.code.opp_opp d).symm.trans (congrArg T.code.opp hn)).trans
          (Prod.ext rfl (zero_add _))
      rw [hd', T.region_mark] at hd
      exact absurd hd (by decide)
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hn'] at hn hmin ⊢
  rw [Function.iterate_succ_apply, ← arrival_edge hout] at hn
  obtain ⟨e1, e2⟩ := toExit_eq hdir hn fun k hk => by
    have := hmin (k + 1) (by omega)
    rwa [Function.iterate_succ_apply, ← arrival_edge hout] at this
  exact ⟨by rw [e1], e2⟩

/-- The exit point is constant along the arcs. -/
theorem exitPoint_edge {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d) :
    T.exitPoint (T.code.edge d) = T.exitPoint d := by
  cases hout : T.ori.out d
  · have ha' : T.OnArc (T.code.edge d) := by
      obtain ⟨p, hp⟩ := ha
      exact ⟨p, (T.code.componentOf_edge d).trans hp⟩
    have h := (toExit_edge (d := T.code.edge d) (by rw [T.region_edge, hd]) ha'
      (by rw [T.ori.out_edge, hout]; rfl)).2
    rw [T.code.edge_edge] at h
    exact h.symm
  · exact (toExit_edge hd ha hout).2

/-- The two darts of a passage have one exit point and one number of passages left. -/
theorem toExit_opp (d : T.code.Dart) :
    T.toExit (T.code.opp d) = T.toExit d ∧ T.exitPoint (T.code.opp d) = T.exitPoint d := by
  simp only [toExit, exitPoint, arrival_opp, and_self]

/-- The marked crossings lie on arcs. -/
theorem onArc_mark (p : ZMod N) : T.OnArc (T.mark p, 0) :=
  ⟨p, rfl⟩

/-- The region of the inward dart of a marked crossing. -/
theorem region_mark_zero (p : ZMod N) : T.region (T.mark p, 0) = some true := by
  rw [T.region_mark]
  rfl

/-- Different entering arcs leave at different points. -/
theorem exitPoint_injOn {p p' : ZMod N} (hp : T.dir p = true) (hp' : T.dir p' = true)
    (h : T.exitPoint (T.mark p, 0) = T.exitPoint (T.mark p', 0)) : p = p' := by
  have hx : ∀ {p : ZMod N}, T.dir p = true → arrival T.ori (T.mark p, 0) = (T.mark p, 2) :=
    fun hp => if_pos hp
  obtain ⟨-, hn⟩ := exitPoint_spec (region_mark_zero (T := T) p) (onArc_mark p)
  obtain ⟨-, hn'⟩ := exitPoint_spec (region_mark_zero (T := T) p') (onArc_mark p')
  rw [h] at hn
  have key : ∀ {p p' : ZMod N} {n m : ℕ}, T.dir p = true → T.dir p' = true → n ≤ m →
      (nextPass T.code)^[n] (T.mark p, 2) = (nextPass T.code)^[m] (T.mark p', 2) →
      (∀ k < m, ¬ T.IsExit ((nextPass T.code)^[k] (T.mark p', 2))) → p = p' := by
    intro p p' n m hp hp' hnm e hmin
    have e' : (T.mark p, (2 : ZMod 4)) = (nextPass T.code)^[m - n] (T.mark p', 2) := by
      refine (nextPass T.code).injective.iterate n ?_
      rw [e, ← Function.iterate_add_apply, Nat.add_sub_cancel' hnm]
    rcases Nat.eq_zero_or_pos (m - n) with h0 | h0
    · rw [h0, Function.iterate_zero_apply, Prod.mk.injEq] at e'
      exact T.mark_injective e'.1
    · have hent : T.IsEntry (T.mark p', 2) := by
        refine ⟨?_, Or.inr ⟨p', rfl⟩⟩
        rw [T.out_mark]
        simp +decide [hp']
      have := (isEntry_iterate hent (m - n) fun k hk => hmin k (by omega)).2 h0
      rw [← e', T.region_mark] at this
      exact absurd this (by decide)
  have hmin := (toExit_spec (region_mark_zero (T := T) p) (onArc_mark p)).2
  have hmin' := (toExit_spec (region_mark_zero (T := T) p') (onArc_mark p')).2
  rw [hx hp] at hn hmin
  rw [hx hp'] at hn' hmin'
  rcases le_total (T.toExit (T.mark p, 0)) (T.toExit (T.mark p', 0)) with hle | hle
  · exact key hp hp' hle (hn.trans hn'.symm) hmin'
  · exact (key hp' hp hle (hn'.trans hn.symm) hmin).symm

/-- As many arcs enter as leave. -/
theorem card_entering_eq_card_leaving :
    (Finset.univ.filter fun p => T.dir p = true).card =
      (Finset.univ.filter fun p => T.dir p = false).card := by
  have h := T.sum_mark_eq_zero true (fun d => if T.ori.out d then (1 : ℤ) else -1)
    (fun d _ => by rw [T.ori.out_edge]; cases T.ori.out d <;> rfl) fun c _ => by
      have h2 : T.ori.out (c, 2) = !T.ori.out (c, 0) := T.ori.out_opp (c, 0)
      have h3 : T.ori.out (c, 3) = !T.ori.out (c, 1) := T.ori.out_opp (c, 1)
      rw [show ∑ i : ZMod 4, (if T.ori.out (c, i) then (1 : ℤ) else -1) =
        (if T.ori.out (c, 0) then (1 : ℤ) else -1) + (if T.ori.out (c, 1) then (1 : ℤ) else -1) +
        (if T.ori.out (c, 2) then (1 : ℤ) else -1) + (if T.ori.out (c, 3) then (1 : ℤ) else -1)
        from Fin.sum_univ_four fun i : ZMod 4 => if T.ori.out (c, i) then (1 : ℤ) else -1, h2, h3]
      cases T.ori.out (c, 0) <;> cases T.ori.out (c, 1) <;> rfl
  simp only [if_true] at h
  rw [Finset.sum_ite] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h
  simp only [Bool.not_eq_true] at h
  have : ((Finset.univ.filter fun p => T.dir p = true).card : ℤ) =
      (Finset.univ.filter fun p => T.dir p = false).card := by
    change ((Finset.univ.filter fun p => T.ori.out (T.mark p, 0) = true).card : ℤ) =
      (Finset.univ.filter fun p => T.ori.out (T.mark p, 0) = false).card
    linarith
  exact_mod_cast this

/-- **The arcs pair the entering marked crossings with the leaving ones.** -/
theorem exitPoint_bijOn : Set.BijOn (fun p => T.exitPoint (T.mark p, 0))
    {p | T.dir p = true} {q | T.dir q = false} := by
  have hmaps : Set.MapsTo (fun p => T.exitPoint (T.mark p, 0)) {p | T.dir p = true}
      {q | T.dir q = false} := fun p _ => (exitPoint_spec (region_mark_zero (T := T) p)
          (onArc_mark p)).1
  have hinj : Set.InjOn (fun p => T.exitPoint (T.mark p, 0)) {p | T.dir p = true} :=
    fun _ hp _ hp' h => exitPoint_injOn hp hp' h
  refine ⟨hmaps, hinj, fun q hq => ?_⟩
  obtain ⟨p, hp, e⟩ := Finset.surjOn_of_injOn_of_card_le
    (s := Finset.univ.filter fun p => T.dir p = true)
    (t := Finset.univ.filter fun q => T.dir q = false) (fun p => T.exitPoint (T.mark p, 0))
    (fun p hp => by simpa using hmaps (by simpa using hp))
    (fun p hp p' hp' h => exitPoint_injOn (by simpa using hp) (by simpa using hp') h)
    card_entering_eq_card_leaving.ge (a := q) (by simpa using hq)
  exact ⟨p, by simpa using hp, e⟩

end MarkedCode

end Mutation

end LinkPoly
