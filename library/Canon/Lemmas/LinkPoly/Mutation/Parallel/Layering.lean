/-
Layerings of the strands inside a marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Strands
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Value

/-!
# Layerings of the strands inside a marked code

A layering gives a rank to every strand inside, different ranks to different arcs, such that at
every crossing inside the strand of lower rank is on top; crossings of strands of equal rank are
free.  The type of a layering is the pairing of the marked crossings by the arcs together with
the order of the pairs of arcs whose ends are interlaced on the circle.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.IsLayering`: layerings.
* `LinkPoly.Mutation.SameType`: equal types of ranks at the marked crossings.
* `LinkPoly.Mutation.MarkedCode.rankOf`: the ranks given by numbers at the exits.
* `LinkPoly.Mutation.MarkedCode.Proportional`: insides that act as proportional functionals.

## Main statements

* `LinkPoly.Mutation.MarkedCode.IsStrandFun.apply_exitPoint`: a strand function takes at an exit
  the value of the arc.
* `LinkPoly.Mutation.MarkedCode.IsLayering.smoothAt`: a smoothing between strands of equal rank
  keeps a layering.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (arrival arrival_eq_or arrival_of_out_eq_false)

variable {N : ℕ}

/-- A point strictly between two others in the order `0, …, N - 1`. -/
def Between (p q x : ZMod N) : Prop :=
  min p.val q.val < x.val ∧ x.val < max p.val q.val

instance (p q x : ZMod N) : Decidable (Between p q x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Two chords of the circle are interlaced: exactly one end of the second lies between the ends
of the first. -/
def Interlaced (p q p' q' : ZMod N) : Prop :=
  ¬ (Between p q p' ↔ Between p q q')

instance (p q p' q' : ZMod N) : Decidable (Interlaced p q p' q') :=
  inferInstanceAs (Decidable (¬ _))

/-- The same pairs of points, with the same order on interlaced pairs. -/
structure SameType (κ κ' : ZMod N → ℕ) : Prop where
  /-- The same points are paired. -/
  pair : ∀ p q, κ p = κ q ↔ κ' p = κ' q
  /-- Interlaced pairs have the same order. -/
  order : ∀ p q p' q', κ p = κ q → κ p' = κ q' → Interlaced p q p' q' →
    (κ p < κ p' ↔ κ' p < κ' p')

namespace MarkedCode

variable [NeZero N] {T : MarkedCode N} {α : Type*} {f : T.code.Dart → α}

/-- A strand function takes at the exit the value of the arc, from a dart at which the strand
leaves. -/
theorem IsStrandFun.apply_exitPoint_of_out (hf : T.IsStrandFun f) :
    ∀ n d, T.toExit d = n → T.region d = some true → T.OnArc d → T.ori.out d = true →
      f (T.mark (T.exitPoint d), 0) = f d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn hd ha hout
    obtain ⟨e1, e2⟩ := toExit_edge hd ha hout
    have hd' : T.region (T.code.edge d) = some true := by rw [T.region_edge, hd]
    have hout' : T.ori.out (T.code.edge d) = false := by rw [T.ori.out_edge, hout]; rfl
    have ha' : T.OnArc (T.code.edge d) := by
      obtain ⟨p, hp⟩ := ha
      exact ⟨p, (T.code.componentOf_edge d).trans hp⟩
    rw [← e2, ← hf.edge d hd]
    rcases eq_mark_or_onSide hd' with hs | ⟨q, hq⟩
    · have ho : T.toExit (T.code.opp (T.code.edge d)) < n := by
        rw [(toExit_opp _).1]; omega
      have := ih _ ho (T.code.opp (T.code.edge d)) rfl (region_opp hs)
        (by obtain ⟨p, hp⟩ := ha'; exact ⟨p, (T.code.componentOf_opp _).trans hp⟩)
        (by rw [T.ori.out_opp, hout']; rfl)
      rwa [(toExit_opp _).2, hf.opp _ hs] at this
    · rw [hq] at hout' ⊢
      rw [(toExit_mark (show T.dir q = false from hout')).2]

/-- **A strand function takes at the exit the value of the arc.** -/
theorem IsStrandFun.apply_exitPoint (hf : T.IsStrandFun f) {d : T.code.Dart}
    (hd : T.region d = some true) (ha : T.OnArc d) : f (T.mark (T.exitPoint d), 0) = f d := by
  cases hout : T.ori.out d
  · rcases eq_mark_or_onSide hd with hs | ⟨q, rfl⟩
    · have := hf.apply_exitPoint_of_out _ (T.code.opp d) rfl (region_opp hs)
        (by obtain ⟨p, hp⟩ := ha; exact ⟨p, (T.code.componentOf_opp _).trans hp⟩)
        (by rw [T.ori.out_opp, hout]; rfl)
      rwa [(toExit_opp _).2, hf.opp _ hs] at this
    · rw [(toExit_mark (show T.dir q = false from hout)).2]
  · exact hf.apply_exitPoint_of_out _ d rfl hd ha hout

variable (T)

/-- A rank for every strand inside, different for different arcs, such that the strand of lower
rank is on top at every crossing inside. -/
structure IsLayering (r : T.code.Dart → ℕ) : Prop extends T.IsStrandFun r where
  /-- The rank of the over strand is at most the rank of the under strand. -/
  le_of_over : ∀ d, T.OnSide true d.1 → T.code.isOver d = true → r d ≤ r (T.code.rot d)
  /-- Different arcs have different ranks. -/
  injOn : ∀ p p', T.dir p = true → T.dir p' = true → r (T.mark p, 0) = r (T.mark p', 0) → p = p'

/-- The ranks at the marked crossings. -/
def markRank (r : T.code.Dart → ℕ) (p : ZMod N) : ℕ :=
  r (T.mark p, 0)

/-- The ranks given by numbers `κ` at the exits, and `top` on the closed strands. -/
noncomputable def rankOf (κ : ZMod N → ℕ) (top : ℕ) (d : T.code.Dart) : ℕ :=
  if T.OnArc d then κ (T.exitPoint d) else top

variable {T}

/-- The arcs through a dart and through the next along the strand are the same. -/
theorem onArc_edge (d : T.code.Dart) : T.OnArc (T.code.edge d) ↔ T.OnArc d :=
  exists_congr fun _ => by rw [T.code.componentOf_edge]

/-- The arcs through the two darts of a passage are the same. -/
theorem onArc_opp (d : T.code.Dart) : T.OnArc (T.code.opp d) ↔ T.OnArc d :=
  exists_congr fun _ => by rw [T.code.componentOf_opp]

/-- The ranks given at the exits are constant along the strands. -/
theorem isStrandFun_rankOf (κ : ZMod N → ℕ) (top : ℕ) : T.IsStrandFun (T.rankOf κ top) where
  edge d hd := by
    unfold rankOf
    by_cases ha : T.OnArc d
    · rw [if_pos ha, if_pos ((onArc_edge d).2 ha), exitPoint_edge hd ha]
    · rw [if_neg ha, if_neg (fun h => ha ((onArc_edge d).1 h))]
  opp d _ := by
    unfold rankOf
    rw [(toExit_opp d).2]
    exact if_congr (onArc_opp d) rfl rfl

/-- In a layering an entering and a leaving point have one rank exactly if an arc joins them. -/
theorem IsLayering.markRank_eq_iff {r : T.code.Dart → ℕ} (hr : T.IsLayering r) {p q : ZMod N}
    (hp : T.dir p = true) (hq : T.dir q = false) :
    T.markRank r p = T.markRank r q ↔ T.exitPoint (T.mark p, 0) = q := by
  constructor
  · intro e
    obtain ⟨p', hp', rfl⟩ := exitPoint_bijOn.surjOn hq
    simp only [markRank, hr.toIsStrandFun.apply_exitPoint (region_mark_zero p')
        (onArc_mark p')] at e
    rw [hr.injOn p p' hp hp' e]
  · rintro rfl
    exact (hr.toIsStrandFun.apply_exitPoint (region_mark_zero p) (onArc_mark p)).symm

/-- Different leaving points have different ranks. -/
theorem IsLayering.injOn_leaving {r : T.code.Dart → ℕ} (hr : T.IsLayering r) {q q' : ZMod N}
    (hq : T.dir q = false) (hq' : T.dir q' = false) (e : T.markRank r q = T.markRank r q') :
    q = q' := by
  obtain ⟨p, hp, rfl⟩ := exitPoint_bijOn.surjOn hq
  rw [← (hr.markRank_eq_iff hp hq).2 rfl] at e
  exact (hr.markRank_eq_iff hp hq').1 e

/-- A strand function on the darts of a smoothing. -/
theorem IsStrandFun.smoothAt (hf : T.IsStrandFun f) {c : T.code.Crossing} (hc : T.OnSide true c)
    (hsame : ∀ i, f (c, i) = f (c, 0)) :
    (T.smoothAt c hc.1).IsStrandFun (f ∘ T.code.resolveDart c (T.code.orientedState T.ori c)) where
  edge x hx := by
    rw [T.region_smoothAt hc.1] at hx
    show f (T.code.resolveDart c _ ((T.smoothAt c hc.1).code.edge x)) =
      f (T.code.resolveDart c _ x)
    rw [T.code.resolveDart_edge]
    generalize T.code.resolveDart c (T.code.orientedState T.ori c) x = d at hx ⊢
    generalize T.code.orientedState T.ori c = b
    have hin : ∀ y : T.code.Dart, y.1 = c → T.region y = some true := fun y hy =>
      T.region_of_onSide (d := y) (by rw [hy]; exact hc)
    have hval : ∀ y : T.code.Dart, y.1 = c → f y = f (c, 0) := fun y hy => by
      rw [← hsame y.2, ← hy]
    have hs : ∀ y : T.code.Dart, y.1 = c → (T.code.smooth (fun _ => b) y).1 = c := fun y hy =>
      (T.code.smooth_fst _ y).trans hy
    unfold PD.resolveEdge
    split_ifs with h0 h1 h2
    · rw [hval _ (hs _ h0), hval _ h0]
    · exact hf.edge d hx
    · rw [hf.edge _ (hin _ (hs _ (not_not.1 h1))), hval _ (hs _ (not_not.1 h1)),
        ← hval _ (not_not.1 h1), hf.edge d hx]
    · rw [hf.edge _ (hin _ (hs _ (not_not.1 h2))), hval _ (hs _ (not_not.1 h2)),
        ← hval _ (not_not.1 h1), hf.edge d hx]
  opp x hx := hf.opp (T.code.resolveDart c _ x) ((T.onSide_smoothAt_iff hc.1 true x.1).1 hx)

/-- The marked crossings after a smoothing. -/
theorem resolveDart_mark_smoothAt {c : T.code.Crossing} (hc : ¬ T.IsMarked c) (p : ZMod N)
    (i : ZMod 4) :
    T.code.resolveDart c (T.code.orientedState T.ori c) ((T.smoothAt c hc).mark p, i) =
      (T.mark p, i) :=
  Prod.ext (PD.skip_unskip c (T.mark p) fun e => hc ⟨p, e⟩) rfl

/-- **A smoothing between strands of equal rank keeps a layering.** -/
theorem IsLayering.smoothAt {r : T.code.Dart → ℕ} (hr : T.IsLayering r) {c : T.code.Crossing}
    (hc : T.OnSide true c) (hsame : ∀ i, r (c, i) = r (c, 0)) :
    (T.smoothAt c hc.1).IsLayering (r ∘ T.code.resolveDart c (T.code.orientedState T.ori c)) ∧
      (T.smoothAt c hc.1).markRank (r ∘ T.code.resolveDart c (T.code.orientedState T.ori c)) =
        T.markRank r := by
  refine ⟨⟨hr.toIsStrandFun.smoothAt hc hsame, fun x hx ho => ?_, fun p p' hp hp' e => ?_⟩,
    funext fun p => congrArg r (resolveDart_mark_smoothAt hc.1 p 0)⟩
  · exact hr.le_of_over (T.code.resolveDart c _ x) ((T.onSide_smoothAt_iff hc.1 true x.1).1 hx) ho
  · simp only [Function.comp_apply, PD.resolveDart, PD.skip_unskip] at e
    rw [T.dir_smoothAt] at hp hp'
    exact hr.injOn p p' hp hp' e

/-- At a crossing of a layering every dart has the rank of the dart `0` or of the dart `1`. -/
theorem IsStrandFun.crossing_values (hf : T.IsStrandFun f) {c : T.code.Crossing}
    (hc : T.OnSide true c) : f (c, 2) = f (c, 0) ∧ f (c, 3) = f (c, 1) :=
  ⟨hf.opp (c, 0) hc, hf.opp (c, 1) hc⟩

/-! ### Proportional functionals -/

section Proportional

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- Two insides act as proportional functionals on the outsides. -/
def Proportional (a : Rˣ) (z δ : R) (T T' : MarkedCode N) : Prop :=
  ∀ U W, value a z δ T U * value a z δ T' W = value a z δ T W * value a z δ T' U

/-- Proportionality is symmetric. -/
theorem Proportional.symm {T' : MarkedCode N} (h : Proportional a z δ T T') :
    Proportional a z δ T' T := fun U W => by
  linear_combination -h U W

/-- **Changing over strands along proportional smoothings.**  If every smoothing met on the way
is proportional to `T'`, a change of the over strands inside keeps proportionality to `T'`. -/
theorem Proportional.of_setOver (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {T' : MarkedCode N}
    {o o' : T.code.Crossing → Bool}
    (hsm : ∀ (o'' : T.code.Crossing → Bool) c (hc : T.OnSide true c), o c ≠ o' c →
      (∀ x, o'' x = o x ∨ o'' x = o' x) →
      Proportional a z δ ((T.setOver true o'').smoothAt c hc.1) T')
    (h : Proportional a z δ (T.setOver true o') T') :
    Proportional a z δ (T.setOver true o) T' := by
  classical
  induction hn : (Finset.univ.filter fun c => T.OnSide true c ∧ o c ≠ o' c).card
    generalizing o with
  | zero =>
    have : T.setOver true o = T.setOver true o' := by
      refine T.withOver_congr (funext fun d => ?_) _ _ _ _
      unfold overOf
      split_ifs with hd
      · congr 1
        by_contra hne
        exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hn) d.1 (by simp [hd, hne])
      · rfl
    rwa [this]
  | succ n ih =>
    obtain ⟨c, hcm⟩ := Finset.card_pos.1 (by omega : 0 <
      (Finset.univ.filter fun c => T.OnSide true c ∧ o c ≠ o' c).card)
    have hc := (Finset.mem_filter.1 hcm).2
    have hn' : (Finset.univ.filter fun x => T.OnSide true x ∧
        Function.update o c (!o c) x ≠ o' x).card = n := by
      have : (Finset.univ.filter fun x => T.OnSide true x ∧
          Function.update o c (!o c) x ≠ o' x) =
          (Finset.univ.filter fun c => T.OnSide true c ∧ o c ≠ o' c).erase c := by
        ext x
        by_cases hx : x = c
        · subst hx
          simp [hc.2, Bool.eq_not_iff]
        · simp [hx]
      rw [this, Finset.card_erase_of_mem hcm, hn]
      rfl
    have hle : ∀ x, Function.update o c (!o c) x = o x ∨ Function.update o c (!o c) x = o' x := by
      intro x
      by_cases hx : x = c
      · subst hx
        rw [Function.update_self]
        rcases hb : o x <;> rcases hb' : o' x <;> simp_all
      · exact Or.inl (Function.update_of_ne hx _ _)
    have h1 := ih (o := Function.update o c (!o c)) (fun o'' x hx hne hall => hsm o'' x hx
      (by
        by_cases hxc : x = c
        · exact hxc ▸ hc.2
        · rwa [Function.update_of_ne hxc] at hne)
      fun y => (hall y).elim (fun e => (hle y).imp e.trans e.trans) Or.inr) hn'
    have h2 := hsm o c hc.1 hc.2 fun x => Or.inl rfl
    intro U W
    rw [value_setOver_update_left hδ U o hc.1, value_setOver_update_left hδ W o hc.1]
    linear_combination coeffSwitch a ((T.setOver true o).code.sign (T.setOver true o).ori c) *
      h1 U W + coeffSmooth a z ((T.setOver true o).code.sign (T.setOver true o).ori c) * h2 U W

end Proportional

end MarkedCode

end Mutation

end LinkPoly
