/-
The state sum of the Conway polynomial on a descending diagram.
-/
import Canon.Lemmas.LinkPoly.ConwayStateSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.KauffmanStacking

/-!
# The state sum of the Conway polynomial on a descending diagram

The state sum `LinkPoly.conway.stateSum` runs over the sets `S` of crossings of an oriented
diagram whose smoothing is one closed curve, ascending from a starting arc: the walk along the
smoothed curve meets every crossing of `S` for the first time on the overcrossing strand.

Here the sum is computed for a diagram without bad crossings for a marking
(`LinkPoly.Descent.IsMarking`, `LinkPoly.Descent.badSet`), the walk starting on the arc that
arrives at the first passage of the component that is last in time.  Such a diagram is
descending: at every crossing the earlier passage is the upper one.  The walk starts on the last
component and follows it in the order of time.  When it meets a crossing of `S` for the first
time it is on the upper, hence earlier, strand, so that the other strand of the crossing belongs
to the same component and the walk jumps forward along it; it can never come back to the part
it has jumped over.  So no set other than the empty one is ascending, and the empty set is
ascending exactly when the diagram has one component.

## Main statements

* `LinkPoly.conway.isAscending_iff_of_badSet_eq_empty`: the ascending sets of such a diagram.
* `LinkPoly.conway.stateSum_of_badSet_eq_empty`: its state sum is `1` if it has one component
  and `0` otherwise.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace ConwayAnchor

open _root_.Diagram Descent _root_.LinkPoly.conway

/-- The dart at which the other strand arrives at the crossing of the dart `p`: one of the two
neighbours of `p` around the crossing. -/
def partner {D : PD} (o : D.Orientation) (p : D.Dart) : D.Dart :=
  if o.out (p.1, p.2 + 1) then (p.1, p.2 - 1) else (p.1, p.2 + 1)

/-- The other strand arrives at the partner. -/
theorem out_partner {D : PD} (o : D.Orientation) (p : D.Dart) : o.out (partner o p) = false := by
  unfold partner
  split_ifs with h
  · have e := o.out_opp (p.1, p.2 + 1)
    rw [h] at e
    have key : ∀ i : ZMod 4, i + 1 + 2 = i - 1 := by decide
    have e2 : D.opp (p.1, p.2 + 1) = (p.1, p.2 - 1) := congrArg (Prod.mk p.1) (key p.2)
    rw [e2] at e
    simpa using e
  · simpa using h

/-- The partner lies at the same crossing. -/
theorem partner_fst {D : PD} (o : D.Orientation) (p : D.Dart) : (partner o p).1 = p.1 := by
  unfold partner
  split_ifs <;> rfl

/-- The partner is another dart. -/
theorem partner_ne {D : PD} (o : D.Orientation) (p : D.Dart) : partner o p ≠ p := by
  have key : ∀ i : ZMod 4, i - 1 ≠ i ∧ i + 1 ≠ i := by decide
  unfold partner
  split_ifs
  · exact fun h => (key p.2).1 (congrArg Prod.snd h)
  · exact fun h => (key p.2).2 (congrArg Prod.snd h)

/-- The partner lies on the other strand. -/
theorem isOver_partner {D : PD} (o : D.Orientation) (p : D.Dart) :
    D.isOver (partner o p) = !D.isOver p := by
  unfold partner
  split_ifs
  · exact D.isOver_sub_one p.1 p.2
  · exact D.isOver_rot p.1 p.2

/-- A dart at which a strand arrives at the crossing of `p`, where a strand arrives at `p`, is
`p` or its partner. -/
theorem eq_or_eq_partner {D : PD} (o : D.Orientation) {p q : D.Dart} (hp : o.out p = false)
    (hq : o.out q = false) (h : q.1 = p.1) : q = p ∨ q = partner o p := by
  obtain ⟨c, i⟩ := p
  obtain ⟨c', j⟩ := q
  have hc : c = c' := h.symm
  subst hc
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i - 1 := by decide
  have h2 : o.out (c, i + 2) = true := by
    have e := o.out_opp (c, i)
    rw [hp] at e
    exact e
  rcases key i j with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · right
    unfold partner
    rw [if_neg (by simp [hq])]
  · rw [h2] at hq
    exact absurd hq (by simp)
  · right
    have h3 : o.out (c, i + 1) = true := by
      have e := o.out_opp (c, i - 1)
      rw [hq] at e
      have key2 : ∀ i : ZMod 4, i - 1 + 2 = i + 1 := by decide
      have e2 : D.opp (c, i - 1) = (c, i + 1) := congrArg (Prod.mk c) (key2 i)
      rw [e2] at e
      exact e
    unfold partner
    rw [if_pos h3]

/-- The partner of the partner is the dart itself. -/
theorem partner_partner {D : PD} (o : D.Orientation) {p : D.Dart} (hp : o.out p = false) :
    partner o (partner o p) = p := by
  rcases eq_or_eq_partner o (out_partner o p) hp (partner_fst o p).symm with h | h
  · exact absurd h.symm (partner_ne o p)
  · exact h.symm

/-- One step of the walk leads to the dart opposite to the dart at which the strand that the
walk follows next arrives. -/
theorem step_eq_opp {D : PD} (o : D.Orientation) (S : Finset D.Crossing) (d : D.Dart) :
    step D o S d = D.opp (if (D.edge d).1 ∈ S then partner o (D.edge d) else D.edge d) := by
  have key : ∀ i : ZMod 4, i + 1 = i - 1 + 2 ∧ i - 1 = i + 1 + 2 := by decide
  unfold step partner PD.opp
  split_ifs with h1 h2
  · exact Prod.ext rfl (key (D.edge d).2).1
  · exact Prod.ext rfl (key (D.edge d).2).2
  · rfl

/-- One step of the walk, read at the darts at which the strands arrive: the walk crosses the
crossing along its strand, or along the other strand if the crossing is smoothed. -/
theorem edge_step {D : PD} (o : D.Orientation) (S : Finset D.Crossing) (d : D.Dart) :
    D.edge (step D o S d) =
      nextPass D (if (D.edge d).1 ∈ S then partner o (D.edge d) else D.edge d) := by
  rw [step_eq_opp, nextPass_apply]

/-- The walk leaves every crossing at a dart at which a strand leaves. -/
theorem out_iterate_step {D : PD} (o : D.Orientation) (S : Finset D.Crossing) {b : D.Dart}
    (hb : o.out b = true) (k : ℕ) : o.out ((step D o S)^[k] b) = true := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_eq_opp, o.out_opp]
    split_ifs
    · rw [out_partner]; rfl
    · rw [o.out_edge, ih]; rfl

/-- The walk arrives at every crossing at a dart at which a strand arrives. -/
theorem out_edge_iterate_step {D : PD} (o : D.Orientation) (S : Finset D.Crossing) {b : D.Dart}
    (hb : o.out b = true) (k : ℕ) : o.out (D.edge ((step D o S)^[k] b)) = false := by
  rw [o.out_edge, out_iterate_step o S hb k]; rfl

/-- In a marking, the passage after a passage of the component whose first passage is `p₀` is
later, or it is `p₀`. -/
theorem lt_nextPass_or_eq {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {p₀ p : X.1.Dart} (hp₀ : X.2.out p₀ = false)
    (hfirst : ∀ j, (nextPass X.1).SameCycle p₀ j → t p₀ ≤ t j) (hp : X.2.out p = false)
    (hc : (nextPass X.1).SameCycle p₀ p) :
    t p < t (nextPass X.1 p) ∨ nextPass X.1 p = p₀ := by
  rcases ht.step p hp with h | h
  · exact Or.inl h
  · right
    have h1 := (h p₀ hc.symm).1
    have h2 := hfirst (nextPass X.1 p) (Equiv.Perm.sameCycle_apply_right.2 hc)
    exact ht.injective _ _ ((out_nextPass X.2 p).trans hp) hp₀ (le_antisymm h1 h2)

/-- **The walk on a descending diagram.**  Let the diagram have no bad crossing for a marking,
let `p₀` be the first passage of the component that is last in time, and let `a 0 = p₀`,
`a 1`, ... be passages such that each is the passage after the previous one, or after the
partner of the previous one when this lies at a crossing of the set `S`.  If the walk does not
return to `p₀` before the step `N`, and meets the crossings of `S` for the first time on the
overcrossing strand, then up to the step `N` it stays on the last component and the times
increase. -/
theorem walk_lt {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    (hbad : badSet X t = ∅) {p₀ : X.1.Dart} (hp₀ : X.2.out p₀ = false)
    (hfirst : ∀ j, (nextPass X.1).SameCycle p₀ j → t p₀ ≤ t j)
    (hlast : ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle p₀ j → t j < t p₀)
    {S : Finset X.1.Crossing} {N : ℕ} {a : ℕ → X.1.Dart} (hout : ∀ k, X.2.out (a k) = false)
    (hsucc : ∀ k, a (k + 1) =
      nextPass X.1 (if (a k).1 ∈ S then partner X.2 (a k) else a k))
    (hret : ∀ k, 0 < k → k < N → a k ≠ p₀)
    (hrule : ∀ k, k < N → (a k).1 ∈ S → X.1.isOver (a k) = false →
      ∃ j < k, (a j).1 = (a k).1) (ha0 : a 0 = p₀) :
    ∀ k, k < N → (nextPass X.1).SameCycle p₀ (a k) ∧ ∀ j < k, t (a j) < t (a k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨ha0 ▸ Equiv.Perm.SameCycle.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hc, hlt⟩ := ih (by omega)
    have key : (nextPass X.1).SameCycle p₀ (a (k + 1)) ∧ t (a k) < t (a (k + 1)) := by
      by_cases hS : (a k).1 ∈ S
      · have e0 : a (k + 1) = nextPass X.1 (partner X.2 (a k)) := by rw [hsucc k, if_pos hS]
        by_cases hv : ∃ j < k, (a j).1 = (a k).1
        · exfalso
          obtain ⟨j, hj, hjc⟩ := hv
          rcases eq_or_eq_partner X.2 (hout k) (hout j) hjc with e | e
          · have h := hlt j hj
            rw [e] at h
            exact lt_irrefl _ h
          · have e1 : a (j + 1) = nextPass X.1 (a k) := by
              rw [hsucc j, if_pos (hjc ▸ hS), e, partner_partner X.2 (hout k)]
            rcases lt_nextPass_or_eq ht hp₀ hfirst (hout k) hc with h | h
            · rw [← e1] at h
              rcases Nat.lt_or_ge (j + 1) k with h' | h'
              · exact lt_asymm h (hlt (j + 1) h')
              · have e2 : j + 1 = k := by omega
                rw [e2] at h
                exact lt_irrefl _ h
            · exact hret (j + 1) (by omega) (by omega) (e1.trans h)
        · have hover : X.1.isOver (a k) = true := by
            by_contra hne
            exact hv (hrule k (by omega) hS (by simpa using hne))
          have hnb : ¬ IsBad X t (a k).1 := fun hb' => by
            have h := mem_badSet.2 hb'
            rw [hbad] at h
            exact absurd h (Finset.notMem_empty _)
          have hpq : partner X.2 (a k) = ((a k).1, (partner X.2 (a k)).2) :=
            Prod.ext (partner_fst _ _) rfl
          have hq_lt : t (a k) < t (partner X.2 (a k)) := by
            by_contra hle
            have hne : t (partner X.2 (a k)) ≠ t (a k) := fun h =>
              partner_ne X.2 (a k) (ht.injective _ _ (out_partner _ _) (hout k) h)
            refine hnb ⟨(a k).2, (partner X.2 (a k)).2, hout k, ?_, hover, ?_, ?_⟩
            · rw [← hpq]; exact out_partner _ _
            · rw [← hpq, isOver_partner, hover]; rfl
            · rw [← hpq]
              exact lt_of_le_of_ne (not_lt.mp hle) hne
          have hqc : (nextPass X.1).SameCycle p₀ (partner X.2 (a k)) := by
            by_contra hnc
            have h1 := hlast _ (out_partner X.2 (a k)) hnc
            have h2 := hfirst (a k) hc
            omega
          rw [e0]
          rcases lt_nextPass_or_eq ht hp₀ hfirst (out_partner X.2 (a k)) hqc with h | h
          · exact ⟨Equiv.Perm.sameCycle_apply_right.2 hqc, hq_lt.trans h⟩
          · exact absurd (e0.trans h) (hret (k + 1) (by omega) hk)
      · have e0 : a (k + 1) = nextPass X.1 (a k) := by rw [hsucc k, if_neg hS]
        rw [e0]
        rcases lt_nextPass_or_eq ht hp₀ hfirst (hout k) hc with h | h
        · exact ⟨Equiv.Perm.sameCycle_apply_right.2 hc, h⟩
        · exact absurd (e0.trans h) (hret (k + 1) (by omega) hk)
    refine ⟨key.1, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j k with h' | h'
    · exact (hlt j h').trans key.2
    · have e2 : j = k := by omega
      rw [e2]
      exact key.2

/-- Strands arrive at half of the darts: two at every crossing. -/
theorem card_filter_out_eq_false {D : PD} (o : D.Orientation) :
    (Finset.univ.filter fun d : D.Dart => o.out d = false).card = 2 * D.numCrossings := by
  have h1 : (Finset.univ.filter fun d : D.Dart => o.out d = false).card =
      (Finset.univ.filter fun d : D.Dart => ¬ o.out d = false).card := by
    refine Finset.card_bij (fun d _ => D.opp d) (fun d hd => ?_) (fun d _ d' _ h => ?_)
      (fun d hd => ⟨D.opp d, ?_, D.opp_opp d⟩)
    · rw [Finset.mem_filter] at hd ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [o.out_opp, hd.2]
      simp
    · have e := congrArg D.opp h
      rwa [D.opp_opp, D.opp_opp] at e
    · rw [Finset.mem_filter] at hd ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [o.out_opp]
      cases h : o.out d
      · exact absurd h hd.2
      · rfl
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Dart))
    (fun d : D.Dart => o.out d = false)
  have h3 : (Finset.univ : Finset D.Dart).card = D.numCrossings * 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

/-- A sequence of `2 n` different darts at which strands arrive, `n` the number of crossings,
runs through all these darts. -/
theorem exists_eq_of_injOn {D : PD} (o : D.Orientation) {a : ℕ → D.Dart}
    (hout : ∀ k, o.out (a k) = false)
    (hinj : ∀ i j, i < 2 * D.numCrossings → j < 2 * D.numCrossings → a i = a j → i = j)
    {p : D.Dart} (hp : o.out p = false) : ∃ k < 2 * D.numCrossings, a k = p := by
  have hsub : (Finset.range (2 * D.numCrossings)).image a ⊆
      Finset.univ.filter fun d : D.Dart => o.out d = false := by
    intro d hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hout k⟩
  have hcard : ((Finset.range (2 * D.numCrossings)).image a).card = 2 * D.numCrossings := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard, card_filter_out_eq_false])
  have hmem : p ∈ (Finset.range (2 * D.numCrossings)).image a := by
    rw [heq]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hmem
  exact ⟨k, Finset.mem_range.1 hk, rfl⟩

/-- The darts at which the walk arrives, one after the other. -/
theorem edge_iterate_step_succ {D : PD} (o : D.Orientation) (S : Finset D.Crossing) (b : D.Dart)
    (k : ℕ) : D.edge ((step D o S)^[k + 1] b) =
      nextPass D (if (D.edge ((step D o S)^[k] b)).1 ∈ S then
        partner o (D.edge ((step D o S)^[k] b)) else D.edge ((step D o S)^[k] b)) := by
  rw [Function.iterate_succ_apply', edge_step]

/-- **The walk on a descending diagram runs through the last component in the order of time.**
If a set `S` of crossings is ascending from the arc that arrives at the first passage of the
component that is last in time, in a diagram without bad crossings, the walk stays on this
component, the times increase along it, and it arrives once at every dart at which a strand
arrives. -/
theorem walk_of_isAscending {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) (hbad : badSet X t = ∅) {b : X.1.Dart} (hb : X.2.out b = true)
    (hfirst : ∀ j, (nextPass X.1).SameCycle (X.1.edge b) j → t (X.1.edge b) ≤ t j)
    (hlast : ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle (X.1.edge b) j →
      t j < t (X.1.edge b))
    {S : Finset X.1.Crossing} (hS : IsAscending X.1 X.2 S b) :
    (∀ k, k < 2 * X.1.numCrossings →
      (nextPass X.1).SameCycle (X.1.edge b) (X.1.edge ((step X.1 X.2 S)^[k] b)) ∧
        ∀ j < k, t (X.1.edge ((step X.1 X.2 S)^[j] b)) <
          t (X.1.edge ((step X.1 X.2 S)^[k] b))) ∧
      ∀ p, X.2.out p = false →
        ∃ k < 2 * X.1.numCrossings, X.1.edge ((step X.1 X.2 S)^[k] b) = p := by
  have hp₀ : X.2.out (X.1.edge b) = false := by rw [X.2.out_edge, hb]; rfl
  have hA := walk_lt ht hbad hp₀ hfirst hlast (S := S) (N := 2 * X.1.numCrossings)
    (a := fun k => X.1.edge ((step X.1 X.2 S)^[k] b))
    (fun k => out_edge_iterate_step X.2 S hb k) (fun k => edge_iterate_step_succ X.2 S b k)
    (fun k hk hk' h => (hS.2 k hk').1 hk ((Function.Involutive.injective X.1.edge_edge) h))
    (fun k hk h1 h2 => (hS.2 k hk).2 h1 h2) rfl
  refine ⟨hA, fun p hp => ?_⟩
  refine exists_eq_of_injOn X.2 (fun k => out_edge_iterate_step X.2 S hb k)
    (fun i j hi hj h => ?_) hp
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · have := (hA j hj).2 i h'
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact h'
  · have := (hA i hi).2 j h'
    rw [h] at this
    exact absurd this (lt_irrefl _)

/-- The arrival dart of a dart lies at the same crossing. -/
theorem arrival_fst {D : PD} (o : D.Orientation) (d : D.Dart) :
    (KauffmanDescent.arrival o d).1 = d.1 := by
  unfold KauffmanDescent.arrival
  split_ifs <;> rfl

/-- Without smoothed crossings the walk arrives at the passages of a strand one after the
other. -/
theorem edge_iterate_step_empty {D : PD} (o : D.Orientation) (b : D.Dart) (k : ℕ) :
    D.edge ((step D o ∅)^[k] b) = (nextPass D)^[k] (D.edge b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [edge_iterate_step_succ, if_neg (Finset.notMem_empty _), ih,
      Function.iterate_succ_apply']

end ConwayAnchor

namespace conway

open _root_.LinkPoly.conway
open _root_.Diagram Descent ConwayAnchor

/-- **No smoothing of a descending diagram is ascending.**  In a diagram without bad crossings
for a marking, a set of crossings that is ascending from the arc arriving at the first passage
of the component that is last in time is empty. -/
theorem IsAscending.eq_empty_of_badSet_eq_empty {X : Σ D : PD, D.Orientation}
    {t : X.1.Dart → ℕ} (ht : IsMarking X t) (hbad : badSet X t = ∅) {b : X.1.Dart}
    (hb : X.2.out b = true)
    (hfirst : ∀ j, (nextPass X.1).SameCycle (X.1.edge b) j → t (X.1.edge b) ≤ t j)
    (hlast : ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle (X.1.edge b) j →
      t j < t (X.1.edge b))
    {S : Finset X.1.Crossing} (hS : IsAscending X.1 X.2 S b) : S = ∅ := by
  have hp₀ : X.2.out (X.1.edge b) = false := by rw [X.2.out_edge, hb]; rfl
  obtain ⟨hA, hsurj⟩ := ConwayAnchor.walk_of_isAscending ht hbad hb hfirst hlast hS
  have hout := fun k => out_edge_iterate_step X.2 S hb k
  have key : ∀ j j', j < j' → j' < 2 * X.1.numCrossings →
      (X.1.edge ((step X.1 X.2 S)^[j] b)).1 ∈ S →
      X.1.edge ((step X.1 X.2 S)^[j'] b) = partner X.2 (X.1.edge ((step X.1 X.2 S)^[j] b)) →
      False := by
    intro j j' hjj' hj' hjS hpart
    have e1 : X.1.edge ((step X.1 X.2 S)^[j + 1] b) =
        nextPass X.1 (X.1.edge ((step X.1 X.2 S)^[j'] b)) := by
      rw [edge_iterate_step_succ, if_pos hjS, hpart]
    rcases lt_nextPass_or_eq ht hp₀ hfirst (hout j') (hA j' hj').1 with h | h
    · rw [← e1] at h
      rcases Nat.lt_or_ge (j + 1) j' with h' | h'
      · exact lt_asymm h ((hA j' hj').2 (j + 1) h')
      · have e2 : j + 1 = j' := by omega
        rw [e2] at h
        exact lt_irrefl _ h
    · exact (hS.2 (j + 1) (by omega)).1 (by omega)
        ((Function.Involutive.injective X.1.edge_edge) (e1.trans h))
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hp := KauffmanDescent.out_arrival X.2 (x, 0)
  have hpx : (KauffmanDescent.arrival X.2 (x, 0)).1 = x := arrival_fst X.2 (x, 0)
  obtain ⟨j, hj, ej⟩ := hsurj _ hp
  obtain ⟨j', hj', ej'⟩ := hsurj _ (out_partner X.2 (KauffmanDescent.arrival X.2 (x, 0)))
  rcases Nat.lt_trichotomy j j' with h' | h' | h'
  · exact key j j' h' hj' (by rw [ej, hpx]; exact hx) (by rw [ej', ej])
  · rw [h', ej'] at ej
    exact partner_ne X.2 _ ej
  · exact key j' j h' hj (by rw [ej', partner_fst, hpx]; exact hx)
      (by rw [ej, ej', partner_partner X.2 hp])

/-- **A descending diagram with an ascending smoothing is a diagram of a knot.**  In a diagram
without components free of crossings and without bad crossings for a marking, if some set of
crossings is ascending from the arc arriving at the first passage of the component that is last
in time, the diagram has one component. -/
theorem IsAscending.numComponents_eq_one_of_badSet_eq_empty {X : Σ D : PD, D.Orientation}
    {t : X.1.Dart → ℕ} (ht : IsMarking X t) (hbad : badSet X t = ∅) {b : X.1.Dart}
    (hb : X.2.out b = true)
    (hfirst : ∀ j, (nextPass X.1).SameCycle (X.1.edge b) j → t (X.1.edge b) ≤ t j)
    (hlast : ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle (X.1.edge b) j →
      t j < t (X.1.edge b))
    (hl : X.1.loops = 0) {S : Finset X.1.Crossing} (hS : IsAscending X.1 X.2 S b) :
    X.1.numComponentsB = 1 := by
  have hp₀ : X.2.out (X.1.edge b) = false := by rw [X.2.out_edge, hb]; rfl
  obtain ⟨hA, hsurj⟩ := ConwayAnchor.walk_of_isAscending ht hbad hb hfirst hlast hS
  rw [← X.1.card_component, Fintype.card_eq_one_iff]
  refine ⟨X.1.componentOf (X.1.edge b), fun y => ?_⟩
  rcases X.1.exists_eq_componentOf_or_loopComponent y with ⟨d, rfl⟩ | ⟨k, -⟩
  · rw [KauffmanDescent.componentOf_eq_iff_sameCycle_arrival X.2,
      KauffmanDescent.arrival_of_out_eq_false X.2 hp₀]
    obtain ⟨k, hk, ek⟩ := hsurj _ (KauffmanDescent.out_arrival X.2 d)
    rw [← ek]
    exact (hA k hk).1.symm
  · rw [hl] at k
    exact k.elim0

/-- **The walk along a diagram of a knot.**  In a diagram with one component, and this not free
of crossings, the empty set of crossings is ascending from every arc. -/
theorem isAscending_empty_of_numComponents_eq_one {D : PD} (o : D.Orientation) {b : D.Dart}
    (hb : o.out b = true) (h1 : D.numComponentsB = 1) : IsAscending D o ∅ b := by
  have hp₀ : o.out (D.edge b) = false := by rw [o.out_edge, hb]; rfl
  have hcyc : ∀ p, o.out p = false → (nextPass D).SameCycle (D.edge b) p := by
    intro p hp
    have hcard := D.card_component
    rw [h1, Fintype.card_eq_one_iff] at hcard
    obtain ⟨y, hy⟩ := hcard
    have e : D.componentOf (D.edge b) = D.componentOf p := (hy _).trans (hy _).symm
    rw [KauffmanDescent.componentOf_eq_iff_sameCycle_arrival o,
      KauffmanDescent.arrival_of_out_eq_false o hp₀,
      KauffmanDescent.arrival_of_out_eq_false o hp] at e
    exact e
  have hout : ∀ i, o.out ((nextPass D)^[i] (D.edge b)) = false := by
    intro i
    induction i with
    | zero => exact hp₀
    | succ i ih => rw [Function.iterate_succ_apply', out_nextPass, ih]
  have himg : (Finset.range (Function.minimalPeriod (nextPass D) (D.edge b))).image
      (fun i => (nextPass D)^[i] (D.edge b)) =
        Finset.univ.filter fun d : D.Dart => o.out d = false := by
    ext p
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨Finset.mem_univ _, hout i⟩
    · rintro ⟨-, hp⟩
      obtain ⟨i, hi⟩ := (hcyc p hp).exists_nat_pow_eq
      have hpos : 0 < Function.minimalPeriod (nextPass D) (D.edge b) := by
        refine Function.minimalPeriod_pos_of_mem_periodicPts
          (Function.mk_mem_periodicPts (orderOf_pos (nextPass D)) ?_)
        show (nextPass D)^[orderOf (nextPass D)] (D.edge b) = D.edge b
        rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
      refine ⟨i % Function.minimalPeriod (nextPass D) (D.edge b),
        Finset.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
      show (nextPass D)^[i % Function.minimalPeriod (nextPass D) (D.edge b)] (D.edge b) = p
      rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]
  have hm : Function.minimalPeriod (nextPass D) (D.edge b) = 2 * D.numCrossings := by
    have h := congrArg Finset.card himg
    rw [card_filter_out_eq_false, Finset.card_image_of_injOn, Finset.card_range] at h
    · exact h
    · intro i hi j hj hij
      exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi)
        (Finset.mem_range.1 hj) hij
  refine ⟨(Function.Involutive.injective D.edge_edge) ?_,
    fun k hk => ⟨fun hk0 h => ?_, fun h => ?_⟩⟩
  · rw [edge_iterate_step_empty, ← hm, Function.iterate_minimalPeriod]
  · have e := congrArg D.edge h
    rw [edge_iterate_step_empty] at e
    have hle := Function.IsPeriodicPt.minimalPeriod_le hk0 e
    omega
  · exact absurd h (Finset.notMem_empty _)

/-- **The smoothings of a descending diagram that are ascending.**  In a diagram without
components free of crossings and without bad crossings for a marking, a set of crossings is
ascending from the arc arriving at the first passage of the component that is last in time
exactly when it is empty and the diagram has one component. -/
theorem isAscending_iff_of_badSet_eq_empty {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) (hbad : badSet X t = ∅) {b : X.1.Dart} (hb : X.2.out b = true)
    (hfirst : ∀ j, (nextPass X.1).SameCycle (X.1.edge b) j → t (X.1.edge b) ≤ t j)
    (hlast : ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle (X.1.edge b) j →
      t j < t (X.1.edge b))
    (hl : X.1.loops = 0) (S : Finset X.1.Crossing) :
    IsAscending X.1 X.2 S b ↔ S = ∅ ∧ X.1.numComponentsB = 1 := by
  constructor
  · intro hS
    exact ⟨hS.eq_empty_of_badSet_eq_empty ht hbad hb hfirst hlast,
      hS.numComponents_eq_one_of_badSet_eq_empty ht hbad hb hfirst hlast hl⟩
  · rintro ⟨rfl, h1⟩
    exact isAscending_empty_of_numComponents_eq_one X.2 hb h1

/-- **The state sum of a descending diagram** relative to the first arc of its last component:
in a diagram without components free of crossings and without bad crossings for a marking, the
state sum relative to the arc arriving at the first passage of the component that is last in
time is `1` if the diagram has one component and `0` otherwise. -/
theorem stateSum_of_badSet_eq_empty {R : Type*} [CommRing R] (z : R)
    (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (ht : IsMarking X t)
    (hbad : badSet X t = ∅) (b : X.1.Dart) (hb : X.2.out b = true)
    (hfirst : ∀ j, (nextPass X.1).SameCycle (X.1.edge b) j → t (X.1.edge b) ≤ t j)
    (hlast : ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle (X.1.edge b) j →
      t j < t (X.1.edge b))
    (hl : X.1.loops = 0) :
    stateSum z X b = if X.1.numComponentsB = 1 then 1 else 0 := by
  have hiff := isAscending_iff_of_badSet_eq_empty ht hbad hb hfirst hlast hl
  unfold stateSum
  rw [Finset.sum_eq_single (∅ : Finset X.1.Crossing)]
  · by_cases h1 : X.1.numComponentsB = 1
    · rw [if_pos ((hiff ∅).2 ⟨rfl, h1⟩), if_pos h1]
      simp
    · rw [if_neg (fun h => h1 ((hiff ∅).1 h).2), if_neg h1]
  · intro S _ hS
    rw [if_neg (fun h => hS ((hiff S).1 h).1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

end conway

end FurtherProofs.RationalSurgery.LinkPoly
