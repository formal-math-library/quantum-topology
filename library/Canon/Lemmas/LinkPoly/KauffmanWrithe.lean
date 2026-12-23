/-
The signs of the self-crossings of a layered diagram under a crossing change and a smoothing.
-/
import Canon.Lemmas.LinkPoly.KauffmanStacking

/-!
# The sum of the signs of the self-crossings under a crossing change and a smoothing

The construction of Kauffman's invariant of regular isotopy in
`Canon.Lemmas.LinkPoly.KauffmanDescent` gives the value `a ^ w * d ^ (c - 1)` to a diagram that
agrees with the target of a stacking, where `w = LinkPoly.KauffmanDescent.selfWrithe D` is the sum
of the signs of the crossings at which a component meets itself.  For a planar diagram that agrees
with the target of a stacking, `w` is the writhe for any orientation
(`LinkPoly.KauffmanDescent.writhe_eq_selfWrithe_of_standard`).  This file follows `w` through a
crossing change and through the two smoothings of a crossing of a component with itself.

## Main statements

* `LinkPoly.KauffmanDescent.selfWrithe_switch`: changing a crossing of a component with itself
  changes the sum by twice the sign of the crossing.
* `LinkPoly.KauffmanDescent.exists_flow_of_componentOf_eq`: at a crossing of a component with
  itself the arcs can be directed so that the strands leave the crossing along one of its strands
  and arrive along the other: one of the two parts of the component is run backwards.
* `LinkPoly.KauffmanDescent.exists_orientation_resolve`: such directions orient both smoothings
  of the crossing at once.
* `LinkPoly.KauffmanDescent.selfWrithe_resolve`: at a crossing of a component with itself at
  which both smoothings inherit the stacking, each smoothing lowers the sum by the sign of the
  crossing.  For the smoothing that respects an orientation this is a statement on writhes; the
  other smoothing has the same writhe for the directions above.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram PD Descent

variable {D : PD}

/-- **(W3)** Changing a crossing of a component with itself changes the sum of the signs of such
crossings by twice the sign of the crossing. -/
theorem selfWrithe_switch {c : D.Crossing}
    (hc : D.componentOf (c, 0) = D.componentOf (c, 1)) (o : D.Orientation) :
    selfWrithe (switch D c) = selfWrithe D - 2 * D.sign o c := by
  rw [selfWrithe_eq D o, selfWrithe_eq (switch D c) (o.crossingChange c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase (f := fun c => if D.componentOf (c, 0) = D.componentOf (c, 1) then
      D.sign o c else 0) _ (Finset.mem_univ c)]
  have e1 : (switch D c).sign (o.crossingChange c) c = -D.sign o c :=
    D.sign_crossingChange_self o c
  have e2 : ∀ c' ∈ Finset.univ.erase c,
      (if (switch D c).componentOf (c', 0) = (switch D c).componentOf (c', 1) then
        (switch D c).sign (o.crossingChange c) c' else 0) =
      if D.componentOf (c', 0) = D.componentOf (c', 1) then D.sign o c' else 0 := by
    intro c' hc'
    have e3 : (switch D c).sign (o.crossingChange c) c' = D.sign o c' :=
      D.sign_crossingChange_of_ne o (Finset.ne_of_mem_erase hc')
    rw [e3]
    rfl
  have hc' : (switch D c).componentOf (c, 0) = (switch D c).componentOf (c, 1) := hc
  rw [Finset.sum_congr rfl e2, if_pos hc', if_pos hc, e1]
  ring

/-- **The two parts of a component at a crossing with itself.**  At a crossing `c` of a component
with itself, the arcs of the diagram can be directed so that every arc is directed from one end
to the other, the directions agree across every crossing other than `c`, and at `c` the strands
leave along the darts `0` and `2` and arrive along the darts `1` and `3`: one of the two parts
into which `c` cuts the component is run backwards. -/
theorem exists_flow_of_componentOf_eq {c : D.Crossing}
    (hc : D.componentOf (c, 0) = D.componentOf (c, 1)) :
    ∃ g : D.Dart → Bool, (∀ d, g (D.edge d) = !g d) ∧
      (∀ d, d.1 ≠ c → g (D.opp d) = !g d) ∧
      ∀ i : ZMod 4, g (c, i) = decide (i = 0 ∨ i = 2) := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  have hp : arrival o (c, 0) = (c, 0) ∨ arrival o (c, 0) = (c, 2) := arrival_eq_or o (c, 0)
  have hq : arrival o (c, 1) = (c, 1) ∨ arrival o (c, 1) = (c, 3) := arrival_eq_or o (c, 1)
  have hpo : o.out (arrival o (c, 0)) = false := out_arrival o (c, 0)
  have hqo : o.out (arrival o (c, 1)) = false := out_arrival o (c, 1)
  have hcyc : (nextPass D).SameCycle (arrival o (c, 1)) (arrival o (c, 0)) :=
    ((componentOf_eq_iff_sameCycle_arrival o (c, 0) (c, 1)).1 hc).symm
  generalize arrival o (c, 0) = p at hp hpo hcyc
  generalize arrival o (c, 1) = q at hq hqo hcyc
  have hp1 : p.1 = c := by
    rcases hp with h | h <;> rw [h]
  have hq1 : q.1 = c := by
    rcases hq with h | h <;> rw [h]
  have hpq : p ≠ q := by
    have key : ∀ i j : ZMod 4, (i = 0 ∨ i = 2) → (j = 1 ∨ j = 3) → i ≠ j := by decide
    intro h
    refine key p.2 q.2 ?_ ?_ (congrArg Prod.snd h)
    · rcases hp with h | h <;> rw [h] <;> simp
    · rcases hq with h | h <;> rw [h] <;> simp
  -- the darts at `c` at which a strand arrives are `p` and `q`
  have harr : ∀ d : D.Dart, d.1 = c → o.out d = false → d = p ∨ d = q := by
    rintro ⟨c', i⟩ rfl hd
    have o2 : o.out (c', 2) = !o.out (c', 0) := o.out_opp (c', 0)
    have o3 : o.out (c', 3) = !o.out (c', 1) := o.out_opp (c', 1)
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    · left
      rcases hp with h | h
      · exact h.symm
      · rw [h] at hpo
        rw [o2, hd] at hpo
        exact absurd hpo (by simp)
    · right
      rcases hq with h | h
      · exact h.symm
      · rw [h] at hqo
        rw [o3, hd] at hqo
        exact absurd hqo (by simp)
    · left
      rcases hp with h | h
      · rw [h] at hpo
        rw [o2, hpo] at hd
        exact absurd hd (by simp)
      · exact h.symm
    · right
      rcases hq with h | h
      · rw [h] at hqo
        rw [o3, hqo] at hd
        exact absurd hd (by simp)
      · exact h.symm
  have hout : ∀ j : ℕ, o.out ((nextPass D ^ j) q) = false := fun j => by
    have := out_zpow_nextPass o (j : ℤ) q
    rwa [zpow_natCast, hqo] at this
  -- the first return of the strand from `q` to the crossing `c`
  have hex : ∃ k, 1 ≤ k ∧ ((nextPass D ^ k) q).1 = c := by
    obtain ⟨i, -, hi⟩ := hcyc.exists_pow_eq'
    refine ⟨i, ?_, by rw [hi]; exact hp1⟩
    by_contra h0
    obtain rfl : i = 0 := by omega
    rw [pow_zero, Equiv.Perm.one_apply] at hi
    exact hpq hi.symm
  obtain ⟨k, ⟨hk1, hkc⟩, hmin'⟩ : ∃ k, (1 ≤ k ∧ ((nextPass D ^ k) q).1 = c) ∧
      ∀ j, j < k → ¬ (1 ≤ j ∧ ((nextPass D ^ j) q).1 = c) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hmin : ∀ j, 1 ≤ j → j < k → ((nextPass D ^ j) q).1 ≠ c := fun j hj hjk h =>
    hmin' j hjk ⟨hj, h⟩
  have hkp : (nextPass D ^ k) q = p := by
    rcases harr _ hkc (hout k) with h | h
    · exact h
    · exfalso
      obtain ⟨i, -, hi⟩ := hcyc.exists_pow_eq'
      have hmod : ∀ m : ℕ, (nextPass D ^ (k * m)) q = q := by
        intro m
        induction m with
        | zero => rw [Nat.mul_zero, pow_zero, Equiv.Perm.one_apply]
        | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h, ih]
      have hi' : (nextPass D ^ (i % k)) q = p := by
        rw [← hi]
        conv_rhs => rw [← Nat.mod_add_div i k, pow_add, Equiv.Perm.mul_apply, hmod]
      by_cases h0 : i % k = 0
      · rw [h0, pow_zero, Equiv.Perm.one_apply] at hi'
        exact hpq hi'.symm
      · exact hmin (i % k) (by omega) (Nat.mod_lt _ (by omega)) (by rw [hi']; exact hp1)
  -- the arcs of the part of the component that is run from `q` to `p`
  let V : D.Dart → Prop := fun x => ∃ j, 1 ≤ j ∧ j ≤ k ∧ (nextPass D ^ j) q = x
  have hVp : V p := ⟨k, hk1, le_rfl, hkp⟩
  have hVq : ¬ V q := by
    rintro ⟨j, hj1, hjk, hj⟩
    rcases lt_or_eq_of_le hjk with h | rfl
    · exact hmin j hj1 h (by rw [hj]; exact hq1)
    · exact hpq (hkp.symm.trans hj)
  have hVshift : ∀ x : D.Dart, x.1 ≠ c → (V x ↔ V (nextPass D x)) := by
    intro x hx
    constructor
    · rintro ⟨j, hj1, hjk, rfl⟩
      have hjk' : j ≠ k := fun e => hx (by rw [e]; exact hkc)
      exact ⟨j + 1, by omega, by omega, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨j, hj1, hjk, hj⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ', Equiv.Perm.mul_apply] at hj
      have hj' := (nextPass D).injective hj
      refine ⟨j, ?_, by omega, hj'⟩
      by_contra h0
      obtain rfl : j = 0 := by omega
      rw [pow_zero, Equiv.Perm.one_apply] at hj'
      exact hx (by rw [← hj']; exact hq1)
  have hVνq : V (nextPass D q) := ⟨1, le_rfl, hk1, by rw [pow_one]⟩
  have hVνp : ¬ V (nextPass D p) := by
    rintro ⟨j, hj1, hjk, hj⟩
    rw [← hkp, ← Equiv.Perm.mul_apply, ← pow_succ'] at hj
    obtain ⟨m, hm⟩ : ∃ m, k + 1 = j + m := ⟨k + 1 - j, by omega⟩
    rw [hm, pow_add, Equiv.Perm.mul_apply] at hj
    have hj' := (nextPass D ^ j).injective hj
    exact hVq ⟨m, by omega, by omega, hj'.symm⟩
  -- the directions: those of `o`, reversed on the arcs of this part
  let a : D.Dart → D.Dart := fun d => if o.out d = true then D.edge d else d
  refine ⟨fun d => o.out d != decide (V (a d)), fun d => ?_, fun d hd => ?_, ?_⟩
  · have ha : a (D.edge d) = a d := by
      show (if o.out (D.edge d) = true then D.edge (D.edge d) else D.edge d) =
        if o.out d = true then D.edge d else d
      rw [o.out_edge, D.edge_edge]
      cases o.out d <;> simp
    show (o.out (D.edge d) != decide (V (a (D.edge d)))) = !(o.out d != decide (V (a d)))
    rw [ha, o.out_edge]
    cases o.out d <;> cases decide (V (a d)) <;> rfl
  · have ha : V (a (D.opp d)) ↔ V (a d) := by
      show V (if o.out (D.opp d) = true then D.edge (D.opp d) else D.opp d) ↔
        V (if o.out d = true then D.edge d else d)
      rw [o.out_opp]
      cases hd' : o.out d
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        exact (hVshift d hd).symm
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        have := hVshift (D.opp d) hd
        rwa [nextPass_opp] at this
    show (o.out (D.opp d) != decide (V (a (D.opp d)))) = !(o.out d != decide (V (a d)))
    rw [decide_eq_decide.2 ha, o.out_opp]
    cases o.out d <;> cases decide (V (a d)) <;> rfl
  · have gp : (o.out p != decide (V (a p))) = true := by
      have : a p = p := by show (if o.out p = true then D.edge p else p) = p; rw [hpo]; simp
      rw [this, hpo, decide_eq_true hVp]; rfl
    have gq : (o.out q != decide (V (a q))) = false := by
      have : a q = q := by show (if o.out q = true then D.edge q else q) = q; rw [hqo]; simp
      rw [this, hqo, decide_eq_false hVq]; rfl
    have gp' : (o.out (D.opp p) != decide (V (a (D.opp p)))) = true := by
      have ho : o.out (D.opp p) = true := by rw [o.out_opp, hpo]; rfl
      have : a (D.opp p) = nextPass D p := by
        show (if o.out (D.opp p) = true then D.edge (D.opp p) else D.opp p) = _
        rw [ho]; rfl
      rw [this, ho, decide_eq_false hVνp]; rfl
    have gq' : (o.out (D.opp q) != decide (V (a (D.opp q)))) = false := by
      have ho : o.out (D.opp q) = true := by rw [o.out_opp, hqo]; rfl
      have : a (D.opp q) = nextPass D q := by
        show (if o.out (D.opp q) = true then D.edge (D.opp q) else D.opp q) = _
        rw [ho]; rfl
      rw [this, ho, decide_eq_true hVνq]; rfl
    have e02 : D.opp (c, 0) = (c, 2) := rfl
    have e20 : D.opp (c, 2) = (c, 0) := rfl
    have e13 : D.opp (c, 1) = (c, 3) := rfl
    have e31 : D.opp (c, 3) = (c, 1) := rfl
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    intro i
    rcases key i with rfl | rfl | rfl | rfl
    · rcases hp with h | h
      · rw [h] at gp; exact gp
      · rw [h, e20] at gp'; exact gp'
    · rcases hq with h | h
      · rw [h] at gq; exact gq
      · rw [h, e31] at gq'; exact gq'
    · rcases hp with h | h
      · rw [h, e02] at gp'; exact gp'
      · rw [h] at gp; exact gp
    · rcases hq with h | h
      · rw [h, e13] at gq'; exact gq'
      · rw [h] at gq; exact gq

/-- Directions that change along every arc and along the arcs of the smoothing of `c` change
along every arc of the smoothed diagram. -/
theorem apply_resolveEdge_eq_not {g : D.Dart → Bool} {c : D.Crossing} {b : Bool}
    (hedge : ∀ d, g (D.edge d) = !g d)
    (hsm : ∀ d, d.1 = c → g (D.smooth (fun _ => b) d) = !g d) (d : D.Dart) :
    g (D.resolveEdge c b d) = !g d := by
  unfold resolveEdge
  split_ifs with h1 h2 h3
  · exact hsm d h1
  · exact hedge d
  · rw [hedge, hsm _ (not_not.mp h2), hedge, Bool.not_not]
  · rw [hedge, hsm _ (not_not.mp h3), hedge, hsm _ (not_not.mp h2), hedge, Bool.not_not,
      Bool.not_not]

/-- Both smoothings of a crossing of a component with itself carry orientations that agree at
all darts: the directions in which one of the two parts of the component is run backwards. -/
theorem exists_orientation_resolve {c : D.Crossing}
    (hc : D.componentOf (c, 0) = D.componentOf (c, 1)) :
    ∃ g : D.Dart → Bool, ∀ b : Bool, ∃ o' : (D.resolve c b).Orientation,
      ∀ x, o'.out x = g (D.resolveDart c b x) := by
  obtain ⟨g, hedge, hopp, hc'⟩ := exists_flow_of_componentOf_eq hc
  refine ⟨g, fun b => ?_⟩
  have hsm : ∀ d : D.Dart, d.1 = c → g (D.smooth (fun _ => b) d) = !g d := by
    rintro ⟨c', i⟩ rfl
    have key : ∀ i : ZMod 4, decide (i + 1 = 0 ∨ i + 1 = 2) = !decide (i = 0 ∨ i = 2) ∧
        decide (i - 1 = 0 ∨ i - 1 = 2) = !decide (i = 0 ∨ i = 2) := by decide
    unfold smooth
    split_ifs
    · rw [hc', hc', (key i).1]
    · rw [hc', hc', (key i).2]
  exact ⟨⟨fun x => g (D.resolveDart c b x),
      fun x => by
        rw [D.resolveDart_edge c b x]
        exact apply_resolveEdge_eq_not hedge hsm _,
      fun x => hopp (D.resolveDart c b x) (skip_ne c x.1),
      fun _ => false⟩, fun _ => rfl⟩

/-- The two smoothings of a crossing of a component with itself have the same sum of signs of
self-crossings, when both are planar diagrams that agree with the target of a stacking. -/
theorem selfWrithe_resolve_eq {c : D.Crossing}
    (hc : D.componentOf (c, 0) = D.componentOf (c, 1)) (hD : D.IsPlanar)
    {h₀ : (D.resolve c false).Dart → ℕ} (hh₀ : IsStacking (D.resolve c false) h₀)
    (hstd₀ : ∀ x, (D.resolve c false).oddOver x = target (D.resolve c false) h₀ x)
    {h₁ : (D.resolve c true).Dart → ℕ} (hh₁ : IsStacking (D.resolve c true) h₁)
    (hstd₁ : ∀ x, (D.resolve c true).oddOver x = target (D.resolve c true) h₁ x) :
    selfWrithe (D.resolve c false) = selfWrithe (D.resolve c true) := by
  obtain ⟨g, hg⟩ := exists_orientation_resolve hc
  obtain ⟨o₀, ho₀⟩ := hg false
  obtain ⟨o₁, ho₁⟩ := hg true
  rw [← writhe_eq_selfWrithe_of_standard (hD.resolve c false) hh₀ hstd₀ o₀,
    ← writhe_eq_selfWrithe_of_standard (hD.resolve c true) hh₁ hstd₁ o₁]
  unfold PD.writhe
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold PD.sign
  rw [ho₀, ho₀, ho₁, ho₁]
  rfl

/-- Smoothing a crossing in the way that respects an orientation lowers the sum of the signs of
the self-crossings by the sign of the crossing, when the diagram and the smoothing are planar
diagrams that agree with the targets of stackings. -/
theorem selfWrithe_resolve_of_isInduced {h : D.Dart → ℕ} (hD : D.IsPlanar)
    (hh : IsStacking D h) (hstd : ∀ c, D.oddOver c = target D h c) (o : D.Orientation)
    (c : D.Crossing) (b : Bool) (o' : (D.resolve c b).Orientation) (ho' : o.IsInduced c b o')
    {h' : (D.resolve c b).Dart → ℕ} (hh' : IsStacking (D.resolve c b) h')
    (hstd' : ∀ x, (D.resolve c b).oddOver x = target (D.resolve c b) h' x) :
    selfWrithe (D.resolve c b) = selfWrithe D - D.sign o c := by
  rw [← writhe_eq_selfWrithe_of_standard hD hh hstd o, ← D.writhe_resolve o c b o' ho',
    writhe_eq_selfWrithe_of_standard (hD.resolve c b) hh' hstd' o']

/-- **(W4)** Smoothing a crossing of a component with itself, in either way, lowers the sum of the
signs of the self-crossings by the sign of the crossing, when the diagram is planar and it and its
two smoothings agree with the targets of stackings. -/
theorem selfWrithe_resolve_of_isStacking {h : D.Dart → ℕ} (hD : D.IsPlanar)
    (hh : IsStacking D h) (hstd : ∀ c, D.oddOver c = target D h c) (o : D.Orientation)
    {c : D.Crossing} (hc : D.componentOf (c, 0) = D.componentOf (c, 1))
    {h₀ : (D.resolve c false).Dart → ℕ} (hh₀ : IsStacking (D.resolve c false) h₀)
    (hstd₀ : ∀ x, (D.resolve c false).oddOver x = target (D.resolve c false) h₀ x)
    {h₁ : (D.resolve c true).Dart → ℕ} (hh₁ : IsStacking (D.resolve c true) h₁)
    (hstd₁ : ∀ x, (D.resolve c true).oddOver x = target (D.resolve c true) h₁ x) (b : Bool) :
    selfWrithe (D.resolve c b) = selfWrithe D - D.sign o c := by
  have heq := selfWrithe_resolve_eq hc hD hh₀ hstd₀ hh₁ hstd₁
  obtain ⟨o', ho'⟩ := D.exists_isInduced o c
  generalize D.orientedState o c = b₀ at o' ho'
  cases b₀
  · have main := selfWrithe_resolve_of_isInduced hD hh hstd o c false o' ho' hh₀ hstd₀
    cases b
    · exact main
    · rw [← heq]
      exact main
  · have main := selfWrithe_resolve_of_isInduced hD hh hstd o c true o' ho' hh₁ hstd₁
    cases b
    · rw [heq]
      exact main
    · exact main

/-- **(W4)** Let `D` be a planar diagram that agrees with the target of a stacking `h`, and `c` a
crossing of a component with itself such that both smoothings of `c` inherit the stacking `h`
(this is the case when the two passages through `c` are neighbours in height).  Then each of the
two smoothings lowers the sum of the signs of the self-crossings by the sign of `c`. -/
theorem selfWrithe_resolve {h : D.Dart → ℕ} (hD : D.IsPlanar) (hh : IsStacking D h)
    (hstd : ∀ c, D.oddOver c = target D h c) {c : D.Crossing}
    (hc : D.componentOf (c, 0) = D.componentOf (c, 1))
    (hres : ∀ b, IsStacking (D.resolve c b) (h ∘ D.resolveDart c b)) (o : D.Orientation)
    (b : Bool) :
    selfWrithe (D.resolve c b) = selfWrithe D - D.sign o c :=
  selfWrithe_resolve_of_isStacking hD hh hstd o hc (hres false) (fun x => hstd (skip c x))
    (hres true) (fun x => hstd (skip c x)) b

end KauffmanDescent

end LinkPoly
