/-
Longitudes in the Wirtinger presentation: walks along a component, change of the base point.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Published3.Knot.SurgeryGroup
import Canon.Published3.Knot.WirtingerLabelling
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Longitudes of a link diagram

* `Published3.Wirtinger.passages_singleton`: the passages on the way once around a component.
* `Published3.Wirtinger.framedLongitude_inl`: a longitude is the word of these passages times a
  power of the meridian.
* `Published3.Wirtinger.commute_meridian_framedLongitude`: a longitude commutes with its meridian.
* `Published3.Wirtinger.exists_semiconjBy`: another base point gives a conjugate pair of a meridian
  and a longitude.
* `Published3.Wirtinger.map_framedLongitude`: the linking numbers of a longitude.
* `Published3.Wirtinger.exists_surgeryHom`: homomorphisms from the group after surgery.
-/

open Diagram

namespace Published3.Wirtinger

variable {D : PD}

/-! ### The way around a component -/

/-- The next passage along a component: from the dart at which the strand arrives at a crossing to
the dart at which it arrives at the next one. -/
def nextPassage (D : PD) (a : D.Dart) : D.Dart := D.edge (D.opp a)

/-- Different passages are followed by different ones. -/
theorem nextPassage_injective (D : PD) : Function.Injective (nextPassage D) := fun a b h => by
  have h1 := congrArg D.edge h
  simp only [nextPassage, D.edge_edge] at h1
  rw [← D.opp_opp a, h1, D.opp_opp]

/-- A list without repetitions is not changed when repetitions are erased. -/
theorem eraseDups_eq_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) :
    l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have h1 : (l.filter fun b => !b == a) = l := List.filter_eq_self.2 fun b hb => by
      have : b ≠ a := fun e => h.1 (e ▸ hb)
      simpa using this
    rw [List.eraseDups_cons, h1, ih h.2]

/-- The first points of an orbit, up to the period, are different. -/
theorem nodup_iterate_minimalPeriod {α : Type*} (f : α → α) (x : α) :
    (List.iterate f x (Function.minimalPeriod f x)).Nodup := by
  rw [← List.range_map_iterate]
  exact Cycle.nodup_coe_iff.1 (Function.nodup_periodicOrbit (f := f) (x := x))

/-- When the repetitions in an orbit are erased, the first points up to the period remain. -/
theorem eraseDups_iterate {α : Type*} [BEq α] [LawfulBEq α] {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) {n : ℕ} (hn : Function.minimalPeriod f x ≤ n) :
    (List.iterate f x n).eraseDups = List.iterate f x (Function.minimalPeriod f x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (List.iterate f (f^[Function.minimalPeriod f x] x) m).removeAll
      (List.iterate f x (Function.minimalPeriod f x)) = [] := by
    rw [List.removeAll, List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨k, -, rfl⟩ := List.mem_iterate.1 hy
    have h2 : f^[k] (f^[Function.minimalPeriod f x] x) ∈
        List.iterate f x (Function.minimalPeriod f x) := by
      rw [Function.iterate_minimalPeriod, List.mem_iterate]
      exact ⟨k % Function.minimalPeriod f x,
        Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hx),
        (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x)).symm⟩
    simpa using h2
  rw [List.iterate_add, List.eraseDups_append, h1, List.eraseDups_nil, List.append_nil,
    eraseDups_eq_of_nodup (nodup_iterate_minimalPeriod f x)]

/-- The passages on the way once around a component. -/
theorem passages_singleton (D : PD) (d : D.Dart) : passages D [d] = List.iterate (nextPassage D)
    (D.edge d) (Function.minimalPeriod (nextPassage D) (D.edge d)) := by
  rw [passages, List.flatMap_singleton]
  exact eraseDups_iterate ((nextPassage_injective D).mem_periodicPts _)
    Function.minimalPeriod_le_card

/-- The way along a component keeps its direction. -/
theorem out_nextPassage (o : D.Orientation) (a : D.Dart) : o.out (nextPassage D a) = o.out a := by
  rw [nextPassage, o.out_edge, o.out_opp, Bool.not_not]

/-! ### The word of the passages under arcs -/

/-- The generators of the arcs under which a strand passes, multiplied in order, each to the power
of the sign of the crossing.  The passages are given by a list. -/
def underWord (o : D.Orientation) (l : List D.Dart) : LinkGroup D o :=
  ((l.filter fun a => !D.isOver a).map fun a => meridian o (arcOf (D.rot a)) ^ D.sign o a.1).prod

variable (o : D.Orientation)

/-- The word of two lists of passages, one after the other. -/
theorem underWord_append (l l' : List D.Dart) :
    underWord o (l ++ l') = underWord o l * underWord o l' := by
  simp only [underWord, List.filter_append, List.map_append, List.prod_append]

/-- The meridian after a passage is conjugate to the one before it. -/
theorem meridian_mul_underWord_singleton {a : D.Dart} (ha : o.out a = false) :
    meridian o (arcOf a) * underWord o [a] =
      underWord o [a] * meridian o (arcOf (nextPassage D a)) := by
  have h1 : arcOf (nextPassage D a) = arcOf (D.opp a) := congrArg Sum.inl (Quotient.sound
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))
  rw [h1]
  cases h : D.isOver a
  · have h2 : meridian o (arcOf a) * meridian o (arcOf (D.rot a)) ^ D.sign o a.1 =
        meridian o (arcOf (D.rot a)) ^ D.sign o a.1 * meridian o (arcOf (D.opp a)) :=
      (homEquiv (LinkGroup D o) o (MonoidHom.id _)).2 a h ha
    simpa [underWord, h] using h2
  · have h2 : arcOf (D.opp a) = arcOf a := congrArg Sum.inl (Quotient.sound
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩))))
    simp [underWord, h, h2]

/-- Along a piece of a component the meridian is conjugated by the word of the passages. -/
theorem meridian_mul_underWord {a : D.Dart} (ha : o.out a = false) (k : ℕ) :
    meridian o (arcOf a) * underWord o (List.iterate (nextPassage D) a k) =
      underWord o (List.iterate (nextPassage D) a k) *
        meridian o (arcOf ((nextPassage D)^[k] a)) := by
  induction k generalizing a with
  | zero => simp [underWord]
  | succ k ih =>
    have h : List.iterate (nextPassage D) a (k + 1) =
      [a] ++ List.iterate (nextPassage D) (nextPassage D a) k := rfl
    rw [h, underWord_append, ← mul_assoc, meridian_mul_underWord_singleton o ha, mul_assoc,
      ih (by rw [out_nextPassage, ha]), ← mul_assoc, Function.iterate_succ_apply]

/-- The word of the passages once around a component, from the passage `a` on. -/
noncomputable def aroundWord (a : D.Dart) : LinkGroup D o :=
  underWord o (List.iterate (nextPassage D) a (Function.minimalPeriod (nextPassage D) a))

/-- The word once around a component commutes with the meridian where it begins. -/
theorem meridian_mul_aroundWord {a : D.Dart} (ha : o.out a = false) :
    meridian o (arcOf a) * aroundWord o a = aroundWord o a * meridian o (arcOf a) := by
  have h := meridian_mul_underWord o ha (Function.minimalPeriod (nextPassage D) a)
  rwa [Function.iterate_minimalPeriod] at h

/-- When the way around a component begins one passage later, the word is conjugated. -/
theorem underWord_mul_aroundWord (a : D.Dart) :
    underWord o [a] * aroundWord o (nextPassage D a) = aroundWord o a * underWord o [a] := by
  obtain ⟨k, hk⟩ : ∃ k, Function.minimalPeriod (nextPassage D) a = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Function.minimalPeriod_pos_of_mem_periodicPts
      ((nextPassage_injective D).mem_periodicPts a)).ne'
  have h1 : Function.minimalPeriod (nextPassage D) (nextPassage D a) = k + 1 := by
    rw [Function.minimalPeriod_apply ((nextPassage_injective D).mem_periodicPts a), hk]
  have h2 : List.iterate (nextPassage D) a (k + 1) =
      [a] ++ List.iterate (nextPassage D) (nextPassage D a) k := rfl
  have h3 : List.iterate (nextPassage D) (nextPassage D a) (k + 1) =
      List.iterate (nextPassage D) (nextPassage D a) k ++ [a] := by
    have h4 : (nextPassage D)^[k] (nextPassage D a) = a := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hk, Function.iterate_minimalPeriod]
    rw [List.iterate_add, h4]
    rfl
  rw [aroundWord, aroundWord, h1, hk, h2, h3, underWord_append, underWord_append, mul_assoc]

/-! ### Longitudes -/

/-- The dart at which the strand arrives that runs along the edge at the dart `d`. -/
def arrival (d : D.Dart) : D.Dart := if o.out d then D.edge d else d

/-- At the arrival dart the strand arrives. -/
theorem out_arrival (d : D.Dart) : o.out (arrival o d) = false := by
  unfold arrival
  split_ifs with h
  · rw [o.out_edge, h]
    rfl
  · simpa using h

/-- The two ends of an edge lie on one arc. -/
theorem arcOf_arrival (d : D.Dart) : arcOf (arrival o d) = arcOf d := by
  unfold arrival
  split_ifs
  · exact congrArg Sum.inl (Quotient.sound
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))
  · rfl

/-- The two ends of an edge have the same arrival dart. -/
theorem arrival_edge (d : D.Dart) : arrival o (D.edge d) = arrival o d := by
  unfold arrival
  rw [o.out_edge, D.edge_edge]
  cases o.out d <;> rfl

/-- The longitude with framing `n` is the word once around the component times a power of the
meridian. -/
theorem framedLongitude_inl (n : ℤ) (d : D.Dart) : framedLongitude o n (Sum.inl d) =
    aroundWord o (arrival o d) *
      meridian o (arcOf d) ^ (n - D.linking o (D.componentOf d) (D.componentOf d)) := by
  have h : D.edge (if o.out d then d else D.edge d) = arrival o d := by
    unfold arrival
    split_ifs
    · rfl
    · exact D.edge_edge d
  show ((((passages D [if o.out d then d else D.edge d]).filter fun a => !D.isOver a).map
    fun a => meridian o (arcOf (D.rot a)) ^ D.sign o a.1).prod * _) = _
  rw [passages_singleton, h]
  rfl

/-- Each longitude commutes with the meridian where it begins. -/
theorem commute_meridian_framedLongitude (n : ℤ) (x : D.Dart ⊕ Fin D.loops) :
    Commute (meridian o (Sum.elim arcOf loopArc x)) (framedLongitude o n x) := by
  rcases x with d | k
  · rw [framedLongitude_inl]
    refine Commute.mul_right ?_ ((Commute.refl _).zpow_right _)
    have h := meridian_mul_aroundWord o (out_arrival o d)
    rwa [arcOf_arrival] at h
  · exact (Commute.refl _).zpow_right n

/-- Two places on one component have conjugate pairs of a meridian and a longitude. -/
theorem exists_semiconjBy {x y : D.Dart ⊕ Fin D.loops}
    (h : Sum.elim D.componentOf D.loopComponent x = Sum.elim D.componentOf D.loopComponent y) :
    ∃ u : LinkGroup D o, SemiconjBy u (meridian o (Sum.elim arcOf loopArc x))
        (meridian o (Sum.elim arcOf loopArc y)) ∧
      ∀ n, SemiconjBy u (framedLongitude o n x) (framedLongitude o n y) := by
  rcases x with d | k <;> rcases y with e | l
  · have h' : Relation.EqvGen (fun d d' => d' = D.edge d ∨ d' = D.opp d) d e :=
      (D.componentOf_eq_iff_rel d e).1 h
    clear h
    have hedge : ∀ d, arcOf (D.edge d) = arcOf d ∧
        ∀ n, framedLongitude o n (Sum.inl (D.edge d)) = framedLongitude o n (Sum.inl d) := by
      intro d
      have h1 : arcOf (D.edge d) = arcOf d := by
        rw [← arcOf_arrival o (D.edge d), arrival_edge, arcOf_arrival]
      exact ⟨h1, fun n => by
        rw [framedLongitude_inl, framedLongitude_inl, arrival_edge, h1, D.componentOf_edge]⟩
    have hnext : ∀ a, o.out a = false → SemiconjBy (underWord o [a])
          (meridian o (arcOf (D.opp a))) (meridian o (arcOf a)) ∧
        ∀ n, SemiconjBy (underWord o [a]) (framedLongitude o n (Sum.inl (D.opp a)))
          (framedLongitude o n (Sum.inl a)) := by
      intro a ha
      rw [← (hedge (D.opp a)).1]
      simp only [← (hedge (D.opp a)).2]
      have h1 : arrival o a = a := by
        rw [arrival, ha]
        rfl
      have h2 : arrival o (D.edge (D.opp a)) = nextPassage D a := by
        rw [arrival, o.out_edge, o.out_opp, ha]
        rfl
      have h3 : SemiconjBy (underWord o [a]) (meridian o (arcOf (D.edge (D.opp a))))
          (meridian o (arcOf a)) := (meridian_mul_underWord_singleton o ha).symm
      refine ⟨h3, fun n => ?_⟩
      rw [framedLongitude_inl, framedLongitude_inl, h1, h2, D.componentOf_edge, D.componentOf_opp]
      exact SemiconjBy.mul_right (underWord_mul_aroundWord o a) (h3.zpow_right _)
    induction h' with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · refine ⟨1, ?_, fun n => ?_⟩
        · simp only [Sum.elim_inl, (hedge x).1]
          exact SemiconjBy.one_left _
        · rw [(hedge x).2]
          exact SemiconjBy.one_left _
      · cases hx : o.out x
        · exact ⟨_, (hnext x hx).1.inv_symm_left, fun n => ((hnext x hx).2 n).inv_symm_left⟩
        · have h1 := hnext (D.opp x) (by rw [o.out_opp, hx]; rfl)
          rw [D.opp_opp] at h1
          exact ⟨_, h1⟩
    | refl x => exact ⟨1, SemiconjBy.one_left _, fun n => SemiconjBy.one_left _⟩
    | symm x y _ ih =>
      obtain ⟨u, h1, h2⟩ := ih
      exact ⟨u⁻¹, h1.inv_symm_left, fun n => (h2 n).inv_symm_left⟩
    | trans x y z _ _ ih ih' =>
      obtain ⟨u, h1, h2⟩ := ih
      obtain ⟨v, h3, h4⟩ := ih'
      exact ⟨v * u, h3.mul_left h1, fun n => (h4 n).mul_left (h2 n)⟩
  · exact absurd h (D.componentOf_ne_loopComponent d l)
  · exact absurd h.symm (D.componentOf_ne_loopComponent e k)
  · obtain rfl := D.loopComponent_injective h
    exact ⟨1, SemiconjBy.one_left _, fun n => SemiconjBy.one_left _⟩

/-! ### Linking numbers of longitudes -/

/-- The way around a component meets all its passages. -/
theorem mem_iterate_nextPassage {a b : D.Dart} (ha : o.out a = false) :
    b ∈ List.iterate (nextPassage D) a (Function.minimalPeriod (nextPassage D) a) ↔
      o.out b = false ∧ D.componentOf b = D.componentOf a := by
  have hp := (nextPassage_injective D).mem_periodicPts a
  have hmem : ∀ b, b ∈ List.iterate (nextPassage D) a (Function.minimalPeriod (nextPassage D) a) ↔
      ∃ k, b = (nextPassage D)^[k] a := fun b => by
    rw [List.mem_iterate]
    refine ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k % Function.minimalPeriod (nextPassage D) a,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hp), ?_⟩⟩
    rw [h, Function.iterate_mod_minimalPeriod_eq]
  rw [hmem]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact ⟨ha, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', out_nextPassage, nextPassage, D.componentOf_edge,
        D.componentOf_opp]
      exact ih
  · rintro ⟨hb, h⟩
    have hnext : ∀ b, (∃ k, nextPassage D b = (nextPassage D)^[k] a) ↔
        ∃ k, b = (nextPassage D)^[k] a := by
      refine fun b => ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨k + 1, by
        rw [Function.iterate_succ_apply', hk]⟩⟩
      obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod (nextPassage D) a = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Function.minimalPeriod_pos_of_mem_periodicPts hp).ne'
      have h1 : (nextPassage D)^[m + k + 1] a = (nextPassage D)^[k] a := by
        rw [show m + k + 1 = k + (m + 1) by omega, Function.iterate_add_apply, ← hm,
          Function.iterate_minimalPeriod]
      exact ⟨m + k, nextPassage_injective D
        (hk.trans (h1.symm.trans (Function.iterate_succ_apply' _ _ _)))⟩
    have key := D.eq_of_componentOf_eq (fun x => ∃ k, arrival o x = (nextPassage D)^[k] a)
      (fun x => by rw [arrival_edge]) (fun x => propext ?_) h
    · have h1 : ∀ x, o.out x = false → arrival o x = x := fun x hx => by
        rw [arrival, hx]
        rfl
      rw [h1 a ha, h1 b hb] at key
      exact key.mpr ⟨0, rfl⟩
    · cases hx : o.out x
      · have h1 : arrival o x = x := by
          rw [arrival, hx]
          rfl
        have h2 : arrival o (D.opp x) = nextPassage D x := by
          rw [arrival, o.out_opp, hx]
          rfl
        rw [h1, h2]
        exact hnext x
      · have h1 : arrival o x = nextPassage D (D.opp x) := by
          rw [arrival, hx, nextPassage, D.opp_opp]
          rfl
        have h2 : arrival o (D.opp x) = D.opp x := by
          rw [arrival, o.out_opp, hx]
          rfl
        rw [h1, h2]
        exact (hnext _).symm

/-- The two strands at a crossing, seen from a dart below. -/
theorem componentOf_eq_underComponent {a : D.Dart} (h : D.isOver a = false) :
    D.componentOf a = D.underComponent a.1 ∧ D.componentOf (D.rot a) = D.overComponent a.1 := by
  obtain ⟨c, i⟩ := a
  have h2 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
  have h3 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
  rw [D.isOver_eq] at h
  unfold PD.underComponent PD.overComponent PD.rot
  cases hc : D.oddOver c <;> rw [hc] at h <;> fin_cases i <;>
    first
    | exact absurd h (by decide)
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, h2⟩
    | exact ⟨h3, rfl⟩
    | exact ⟨h2, h3⟩

/-- At every crossing one strand arrives that passes under. -/
theorem existsUnique_under (c : D.Crossing) :
    ∃! a : D.Dart, a.1 = c ∧ D.isOver a = false ∧ o.out a = false := by
  have key : ∀ (b : Bool) (f : ZMod 4 → Bool), (∀ i, f (i + 2) = !f i) →
      ∃ i : ZMod 4, ((decide (i = 1 ∨ i = 3) == b) = false ∧ f i = false) ∧
        ∀ j, (decide (j = 1 ∨ j = 3) == b) = false ∧ f j = false → j = i := by decide
  obtain ⟨i, hi, hu⟩ := key (D.oddOver c) (fun i => o.out (c, i)) fun i => o.out_opp (c, i)
  refine ⟨(c, i), ⟨rfl, (D.isOver_eq c i).trans hi.1, hi.2⟩, ?_⟩
  rintro ⟨c', j⟩ ⟨rfl, h1, h2⟩
  exact Prod.ext rfl (hu j ⟨(D.isOver_eq _ j).symm.trans h1, h2⟩)

/-- In a commutative group, the word once around a component is a product over the crossings at
which the component passes under. -/
theorem map_aroundWord {A : Type*} [CommGroup A] (φ : LinkGroup D o →* A) (v : D.Component → A)
    (hφ : ∀ d, φ (meridian o (arcOf d)) = v (D.componentOf d)) {a : D.Dart} (ha : o.out a = false) :
    φ (aroundWord o a) = ∏ c with D.underComponent c = D.componentOf a,
      v (D.overComponent c) ^ D.sign o c := by
  have hl : ((List.iterate (nextPassage D) a (Function.minimalPeriod (nextPassage D) a)).filter
      fun a => !D.isOver a).Nodup := (nodup_iterate_minimalPeriod _ _).filter _
  have hm : ∀ b, b ∈ ((List.iterate (nextPassage D) a
      (Function.minimalPeriod (nextPassage D) a)).filter fun a => !D.isOver a).toFinset ↔
      (o.out b = false ∧ D.componentOf b = D.componentOf a) ∧ D.isOver b = false := fun b => by
    rw [List.mem_toFinset, List.mem_filter, mem_iterate_nextPassage o ha, Bool.not_eq_true']
  rw [aroundWord, underWord, map_list_prod, List.map_map, ← List.prod_toFinset _ hl]
  refine Finset.prod_bij (fun b _ => b.1) (fun b hb => ?_) (fun b hb b' hb' h => ?_)
    (fun c hc => ?_) fun b hb => ?_
  · rw [hm] at hb
    rw [Finset.mem_filter, ← (componentOf_eq_underComponent hb.2).1]
    exact ⟨Finset.mem_univ _, hb.1.2⟩
  · rw [hm] at hb hb'
    exact (existsUnique_under o b.1).unique ⟨rfl, hb.2, hb.1.1⟩ ⟨h.symm, hb'.2, hb'.1.1⟩
  · obtain ⟨b, ⟨rfl, h1, h2⟩, -⟩ := existsUnique_under o c
    rw [Finset.mem_filter, ← (componentOf_eq_underComponent h1).1] at hc
    exact ⟨b, (hm b).2 ⟨⟨h2, hc.2⟩, h1⟩, rfl⟩
  · rw [hm] at hb
    rw [← (componentOf_eq_underComponent hb.2).2]
    exact (map_zpow φ _ _).trans (congrArg (· ^ D.sign o b.1) (hφ _))

/-- Linking numbers with a component `b` are a homomorphism to the integers, with the value `1` on
its meridians and `0` on the others.  A longitude with framing `n` has the linking number `n` with
its component, and the linking numbers of its component with the other ones. -/
theorem map_framedLongitude (b : D.Component) (φ : LinkGroup D o →* Multiplicative ℤ)
    (hφ : ∀ x : D.Dart ⊕ Fin D.loops, φ (meridian o (Sum.elim arcOf loopArc x)) =
      Multiplicative.ofAdd (if Sum.elim D.componentOf D.loopComponent x = b then 1 else 0))
    (n : ℤ) (x : D.Dart ⊕ Fin D.loops) : φ (framedLongitude o n x) =
      Multiplicative.ofAdd (if Sum.elim D.componentOf D.loopComponent x = b then n
        else D.linking o b (Sum.elim D.componentOf D.loopComponent x)) := by
  have hz : ∀ (m : ℤ) (k : ℤ), Multiplicative.ofAdd m ^ k = Multiplicative.ofAdd (k * m) :=
    fun m k => by rw [← ofAdd_zsmul, smul_eq_mul]
  rcases x with d | k
  · have h1 := map_aroundWord o φ (fun a => Multiplicative.ofAdd (if a = b then 1 else 0))
      (fun d => hφ (Sum.inl d)) (out_arrival o d)
    have h2 : D.componentOf (arrival o d) = D.componentOf d := by
      unfold arrival
      split_ifs
      · exact D.componentOf_edge d
      · rfl
    have h3 : φ (aroundWord o (arrival o d)) =
        Multiplicative.ofAdd (D.linking o b (D.componentOf d)) := by
      rw [h1, h2, PD.linking, Finset.prod_congr rfl fun c _ => hz _ _, ← ofAdd_sum,
        Finset.sum_filter, Finset.sum_filter]
      refine congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun c _ => ?_)
      by_cases h4 : D.underComponent c = D.componentOf d <;>
        by_cases h5 : D.overComponent c = b <;> simp [h4, h5]
    have h4 : φ (meridian o (arcOf d)) =
      Multiplicative.ofAdd (if D.componentOf d = b then 1 else 0) := hφ (Sum.inl d)
    rw [framedLongitude_inl, map_mul, h3, map_zpow, h4, hz, ← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    by_cases h : D.componentOf d = b
    · refine Eq.trans ?_ (if_pos h).symm
      rw [if_pos h, ← h]
      ring
    · refine Eq.trans ?_ (if_neg h).symm
      rw [if_neg h, mul_zero, add_zero]
      rfl
  · have h4 : φ (meridian o (loopArc k)) =
      Multiplicative.ofAdd (if D.loopComponent k = b then 1 else 0) := hφ (Sum.inr k)
    rw [show framedLongitude o n (Sum.inr k) = meridian o (loopArc k) ^ n from rfl, map_zpow, h4,
      hz]
    refine congrArg Multiplicative.ofAdd ?_
    by_cases h : D.loopComponent k = b
    · refine Eq.trans ?_ (if_pos h).symm
      rw [if_pos h, mul_one]
    · refine Eq.trans ?_ (if_neg h).symm
      rw [if_neg h, mul_zero, PD.linking, Finset.filter_false_of_mem, Finset.sum_empty]
      rintro c - ⟨-, h⟩
      exact D.componentOf_ne_loopComponent _ _ h

/-! ### The group after surgery -/

/-- A homomorphism from the link group is one from the group after surgery as soon as it kills one
surgery curve on each of the components. -/
theorem exists_surgeryHom {G : Type*} [Group G] {s : Set D.Component} {p q : D.Component → ℤ}
    (f : LinkGroup D o →* G) (h : ∀ c ∈ s, ∃ x, Sum.elim D.componentOf D.loopComponent x = c ∧
      f (meridian o (Sum.elim arcOf loopArc x)) ^ p c * f (framedLongitude o 0 x) ^ q c = 1) :
    ∃ g : SurgeryGroup o s p q →* G, ∀ a, g (toSurgeryGroup o s p q a) = f a := by
  refine ⟨QuotientGroup.lift _ f ?_, fun a => rfl⟩
  intro a ha
  refine (Subgroup.normalClosure_le_normal (N := f.ker) ?_ : _ ≤ f.ker) ha
  rintro _ ⟨c, hc, y, hy, rfl⟩
  obtain ⟨x, hx, h1⟩ := h c hc
  obtain ⟨u, h2, h3⟩ := exists_semiconjBy o (hx.trans hy.symm)
  have h4 := (((h2.zpow_right (p c)).mul_right ((h3 0).zpow_right (q c))).eq)
  have h5 := congrArg f h4
  rw [map_mul, map_mul, map_mul, map_zpow, map_zpow, h1, mul_one] at h5
  exact (mul_eq_right.1 h5.symm)

end Published3.Wirtinger
