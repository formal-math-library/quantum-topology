import Canon.Diagram.Skein
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode
import Canon.Lemmas.Links3.Proofs.Diagram.Ascending
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.KauffmanStacking

/-!
# The diagrams and markings of the descent

The construction of the HOMFLY-PT polynomial in
`FurtherProofs.RationalSurgery.LinkPoly.Descent` switches and smooths the crossings of an oriented
diagram and moves strands across triangles.

## Main results

* `switched_eq`: the switched diagram is the one with the crossing changed.
* `isSkeinTriple_iff`: the diagrams of a skein triple.
* `exists_isOrientedReidemeisterMove_iff`: the third Reidemeister moves.
* `isMarking_iff`: a marking consists of times that increase along the walk from ordered base
  points.
-/

namespace Published3.Links.Descent

open Diagram Equiv FurtherProofs.RationalSurgery.LinkPoly

/-- **The switched diagram** is the oriented diagram with the crossing changed. -/
theorem switched_eq (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    Descent.switched X c = ⟨X.1.crossingChange c, X.2.crossingChange c⟩ := rfl

/-- The smoothing has only one induced orientation. -/
private theorem isInduced_unique {D : PD} {o : D.Orientation} {c : D.Crossing} {b : Bool}
    {o₁ o₂ : (D.resolve c b).Orientation} (h₁ : o.IsInduced c b o₁) (h₂ : o.IsInduced c b o₂) :
    o₁ = o₂ := by
  have hout : o₁.out = o₂.out := funext fun x => (h₁.1 x).trans (h₂.1 x).symm
  have hloop : o₁.loopDir = o₂.loopDir := funext fun ⟨i, hi⟩ => by
    rcases lt_or_ge i D.loops with h | h
    · rw [h₁.2.1 i h hi, h₂.2.1 i h hi]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [h₁.2.2 j hi, h₂.2.2 j hi]
  cases o₁
  cases o₂
  cases hout
  cases hloop
  rfl

/-- **Skein triples** consist of a diagram with a positive crossing, the diagram switched there and
the diagram smoothed there. -/
theorem isSkeinTriple_iff (P M Z : Σ D : PD, D.Orientation) :
    PD.IsSkeinTriple P M Z ↔ ∃ c : P.1.Crossing, P.1.sign P.2 c = 1 ∧ M = Descent.switched P c ∧
      Z = Descent.smoothed P c := by
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  have h := Descent.isInduced_smoothed P c
  refine ⟨?_, fun hZ => ⟨_, h, hZ⟩⟩
  rintro ⟨o', ho', rfl⟩
  exact congrArg (Sigma.mk _) (isInduced_unique ho' h)

/-- The third moves of the oriented diagram `X`, in one direction. -/
private theorem exists_flipsOrientedTriangle_iff (X Y : Σ D : PD, D.Orientation) :
    (∃ s : Bool × Bool × Bool, PD.FlipsOrientedTriangle s.1 s.2.1 s.2.2 X Y) ↔
      ∃ (a b c : X.1.Dart) (h₁ : X.1.edge (X.1.rot a) = b) (h₂ : X.1.edge (X.1.rot b) = c)
        (h₃ : X.1.edge (X.1.rot c) = a), (a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1) ∧
          ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c) ∧
          PD.IsoCarrying (Descent.flipped X h₁ h₂ h₃).1 Y.1 (Descent.flipped X h₁ h₂ h₃).2.out
            Y.2.out := by
  simp only [PD.flipsOrientedTriangle_iff]
  constructor
  · rintro ⟨s, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, -, -, -, h⟩
    exact ⟨a, b, c, h₁, h₂, h₃, ⟨hab, hbc, hac⟩, fun e => by simp [← e.2, ← e.1, ha] at hc, h⟩
  · rintro ⟨a, b, c, h₁, h₂, h₃, ⟨hab, hbc, hac⟩, hne, h⟩
    obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, h⟩ : ∃ a b c : X.1.Dart, a.1 ≠ b.1 ∧
        b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧ X.1.edge (X.1.rot a) = b ∧ X.1.edge (X.1.rot b) = c ∧
        X.1.edge (X.1.rot c) = a ∧ X.1.isOver a = true ∧ X.1.isOver c = false ∧
        PD.IsoCarrying (X.1.flipTriangle a b c) Y.1 X.2.out Y.2.out := by
      have hrot : ∀ a b c : X.1.Dart, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
          PD.IsoCarrying (X.1.flipTriangle a b c) Y.1 X.2.out Y.2.out →
          PD.IsoCarrying (X.1.flipTriangle b c a) Y.1 X.2.out Y.2.out := fun a b c h₁ h₂ h₃ h => by
        show PD.IsoCarrying (X.1.conjEdge (X.1.trianglePerm b c a)) Y.1 X.2.out Y.2.out
        rw [GlFoam.DrawnDiagram.trianglePerm_rotate X.1 h₁ h₂ h₃]
        exact h
      cases ha : X.1.isOver a <;> cases hb : X.1.isOver b
      case false.true => exact ⟨b, c, a, hbc, hac.symm, hab.symm, h₂, h₃, h₁, hb, ha,
        hrot a b c hab hbc hac h⟩
      case true.true => exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha,
        by simpa [ha, hb] using hne, h⟩
      all_goals
        cases hc : X.1.isOver c
      case false.false.false => simp [ha, hb, hc] at hne
      case true.false.false => exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, h⟩
      all_goals exact ⟨c, a, b, hac.symm, hab, hbc.symm, h₃, h₁, h₂, hc, hb,
        hrot b c a hbc hac.symm hab.symm (hrot a b c hab hbc hac h)⟩
    exact ⟨(decide _, decide _, decide _), a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc,
      decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, h⟩

/-- **The third Reidemeister moves.**  Two oriented diagrams differ by such a move exactly if one of
them is a relabelling of the other with a strand moved across a triangle, the strands of the
triangle lying in three layers. -/
theorem exists_isOrientedReidemeisterMove_iff (X Y : Σ D : PD, D.Orientation) :
    (∃ s : Bool × Bool × Bool, PD.IsOrientedReidemeisterMove (.inr (.inr s)) X Y) ↔
      ∃ Z W : Σ D : PD, D.Orientation, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) ∧ PD.LoopsAmong W Z ∧
        ∃ (a b c : Z.1.Dart) (h₁ : Z.1.edge (Z.1.rot a) = b) (h₂ : Z.1.edge (Z.1.rot b) = c)
          (h₃ : Z.1.edge (Z.1.rot c) = a), (a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1) ∧
            ¬ (Z.1.isOver a = Z.1.isOver b ∧ Z.1.isOver b = Z.1.isOver c) ∧
            PD.IsoCarrying (Descent.flipped Z h₁ h₂ h₃).1 W.1 (Descent.flipped Z h₁ h₂ h₃).2.out
              W.2.out := by
  constructor
  · rintro ⟨s, ⟨h, hl⟩ | ⟨h, hl⟩⟩
    · exact ⟨X, Y, Or.inl ⟨rfl, rfl⟩, hl, (exists_flipsOrientedTriangle_iff X Y).1 ⟨s, h⟩⟩
    · exact ⟨Y, X, Or.inr ⟨rfl, rfl⟩, hl, (exists_flipsOrientedTriangle_iff Y X).1 ⟨s, h⟩⟩
  · rintro ⟨Z, W, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hl, h⟩
    · obtain ⟨s, h⟩ := (exists_flipsOrientedTriangle_iff _ _).2 h
      exact ⟨s, Or.inl ⟨h, hl⟩⟩
    · obtain ⟨s, h⟩ := (exists_flipsOrientedTriangle_iff _ _).2 h
      exact ⟨s, Or.inr ⟨h, hl⟩⟩

/-! ### Markings -/

section Lists

variable {α : Type*}

private theorem eraseDups_of_nodup [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) :
    l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 h
    rw [List.eraseDups_cons, List.filter_eq_self.2 fun b hb => ?_, ih hl]
    simpa using fun e : b = a => ha (e ▸ hb)

private theorem removeAll_eq_self [BEq α] [LawfulBEq α] {l l' : List α} (h : l.Disjoint l') :
    l.removeAll l' = l :=
  List.filter_eq_self.2 fun a ha => by simpa using fun ha' => h ha ha'

private theorem eraseDups_flatMap [BEq α] [LawfulBEq α] {β : Type*} {g : β → List α} {l : List β}
    (h : l.Pairwise (Function.onFun List.Disjoint g)) :
    (l.flatMap g).eraseDups = l.flatMap fun b => (g b).eraseDups := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 h
    rw [List.flatMap_cons, List.flatMap_cons, List.eraseDups_append, removeAll_eq_self, ih hl]
    refine fun a ha ha' => ?_
    obtain ⟨b', hb', ha⟩ := List.mem_flatMap.1 ha
    exact hb b' hb' ha' ha

/-- The first period of an orbit meets each point of its cycle once. -/
private theorem nodup_iterate (f : Perm α) (x : α) :
    (List.iterate f x (Function.minimalPeriod f x)).Nodup := by
  rw [← List.range_map_iterate]
  refine List.nodup_range.map_on fun m hm n hn h => ?_
  rw [List.mem_range] at hm hn
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hm hn).1 h

private theorem mem_iterate_iff [Fintype α] {f : Perm α} {x y : α} {n : ℕ}
    (hn : Function.minimalPeriod f x ≤ n) : y ∈ List.iterate f x n ↔ f.SameCycle x y := by
  rw [List.mem_iterate]
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    rw [← Perm.iterate_eq_pow]
    have hp := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts x)
    exact ⟨m % Function.minimalPeriod f x, (Nat.mod_lt _ hp).trans_le hn,
      Function.iterate_mod_minimalPeriod_eq.symm⟩

/-- The repetitions of an orbit begin after one period. -/
private theorem eraseDups_iterate [Fintype α] [BEq α] [LawfulBEq α] (f : Perm α) (x : α) :
    (List.iterate f x (Fintype.card α)).eraseDups =
      List.iterate f x (Function.minimalPeriod f x) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Function.minimalPeriod_le_card (f := f) (x := x))
  rw [hk, List.iterate_add, List.eraseDups_append, eraseDups_of_nodup (nodup_iterate f x),
    show (List.iterate f (f^[Function.minimalPeriod f x] x) k).removeAll _ = [] from ?_]
  · exact List.append_nil _
  · refine List.filter_eq_nil_iff.2 fun y hy => ?_
    rw [Function.iterate_minimalPeriod] at hy
    have : y ∈ List.iterate f x (Function.minimalPeriod f x) := by
      obtain ⟨m, -, rfl⟩ := List.mem_iterate.1 hy
      exact (mem_iterate_iff le_rfl).2 ⟨m, by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩
    simpa using this

end Lists

variable {D : PD} {l : List D.Dart}

/-- Two darts at which strands arrive lie on one component exactly if they lie on one cycle of
passages. -/
private theorem componentOf_eq_iff (o : D.Orientation) {a b : D.Dart} (ha : o.out a = false)
    (hb : o.out b = false) :
    D.componentOf a = D.componentOf b ↔ (Descent.nextPass D).SameCycle a b := by
  rw [KauffmanDescent.componentOf_eq_iff_sameCycle_arrival o,
    KauffmanDescent.arrival_of_out_eq_false o ha, KauffmanDescent.arrival_of_out_eq_false o hb]

/-- The walk from the base points runs through the components one after the other. -/
private theorem passages_eq {o : D.Orientation} (hl : IsBasePoints D o l) :
    passages D l = l.flatMap fun d => List.iterate (Descent.nextPass D) (D.edge d)
      (Function.minimalPeriod (Descent.nextPass D) (D.edge d)) := by
  have hout : ∀ d ∈ l, o.out (D.edge d) = false := fun d hd => by rw [o.out_edge, hl.1 d hd]; rfl
  have h : l.Pairwise (Function.onFun List.Disjoint fun d =>
      List.iterate (Descent.nextPass D) (D.edge d) (Fintype.card D.Dart)) := by
    refine (List.pairwise_map.1 hl.2.1).imp_of_mem fun {d d'} hd hd' hne x hx hx' => hne ?_
    rw [← D.componentOf_edge d, ← D.componentOf_edge d',
      componentOf_eq_iff o (hout d hd) (hout d' hd')]
    exact ((mem_iterate_iff Function.minimalPeriod_le_card).1 hx).trans
      ((mem_iterate_iff Function.minimalPeriod_le_card).1 hx').symm
  exact (eraseDups_flatMap h).trans
    (congrArg (fun g => l.flatMap g) (funext fun d => eraseDups_iterate (Descent.nextPass D) _))

/-- **Markings.**  The times `t` are a marking exactly if they increase along the walk from some
ordered base points. -/
theorem isMarking_iff (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) :
    Descent.IsMarking X t ↔ ∃ l, IsBasePoints X.1 X.2 l ∧
      (passages X.1 l).Pairwise fun a b => t a < t b := by
  obtain ⟨D, o⟩ := X
  set f := Descent.nextPass D
  have hcyc : ∀ x y, f.SameCycle x y → ∃ m < Function.minimalPeriod f x, y = f^[m] x :=
    fun x y h => List.mem_iterate.1 ((mem_iterate_iff le_rfl).2 h)
  have hit : ∀ x m, f.SameCycle x (f^[m] x) := fun x m =>
    ⟨m, by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩
  constructor
  · intro h
    have hout : ∀ i m, o.out (f^[m] i) = o.out i := fun i m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Descent.out_nextPass, ih]
    -- the first passages of the components, in the order of their times
    let r : D.Dart → D.Dart → Prop := fun a b => t a ≤ t b
    have : Std.Total r := ⟨fun a b => le_total (t a) (t b)⟩
    have : IsTrans D.Dart r := ⟨fun _ _ _ => le_trans⟩
    let L := (Finset.univ.filter fun i => o.out i = false ∧
      ∀ j, f.SameCycle i j → t i ≤ t j).toList.insertionSort r
    have hL : ∀ i, i ∈ L ↔ o.out i = false ∧ ∀ j, f.SameCycle i j → t i ≤ t j := fun i => by
      rw [(List.perm_insertionSort r _).mem_iff, Finset.mem_toList, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ i)
    have hnd : L.Nodup := (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
    have hone : ∀ i ∈ L, ∀ j ∈ L, f.SameCycle i j → i = j := fun i hi j hj hij =>
      h.injective i j ((hL i).1 hi).1 ((hL j).1 hj).1
        ((((hL i).1 hi).2 j hij).antisymm (((hL j).1 hj).2 i hij.symm))
    have hl : IsBasePoints D o (L.map D.edge) := by
      refine ⟨fun d hd => ?_, ?_, fun d => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
        rw [o.out_edge, ((hL i).1 hi).1]
        rfl
      · rw [List.map_map]
        refine hnd.map_on fun i hi j hj hij => hone i hi j hj
          ((componentOf_eq_iff o ((hL i).1 hi).1 ((hL j).1 hj).1).1 ?_)
        simpa only [Function.comp_apply, D.componentOf_edge] using hij
      · have ha := KauffmanDescent.out_arrival o d
        obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter (f.SameCycle (KauffmanDescent.arrival o d))) t
          ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _ _⟩⟩
        have hai := (Finset.mem_filter.1 hi).2
        have hi' : o.out i = false := by
          obtain ⟨m, -, rfl⟩ := hcyc _ _ hai
          rw [hout, ha]
        refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨i, (hL i).2 ⟨hi', fun j hj => hmin j
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hai.trans hj⟩)⟩, rfl⟩, ?_⟩
        rw [D.componentOf_edge, ← (componentOf_eq_iff o ha hi').2 hai]
        rcases KauffmanDescent.arrival_eq_or o d with e | e
        · rw [e]
        · rw [e, D.componentOf_opp]
    refine ⟨_, hl, ?_⟩
    rw [passages_eq hl, List.pairwise_flatMap, List.pairwise_map]
    constructor
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
      rw [D.edge_edge, List.pairwise_iff_getElem]
      obtain ⟨hi0, hmin⟩ := (hL i).1 hi
      have hstep : ∀ n, n + 1 < Function.minimalPeriod f i → t (f^[n] i) < t (f^[n + 1] i) := by
        intro n hn
        rw [Function.iterate_succ_apply']
        refine (h.step _ ((hout i n).trans hi0)).resolve_right fun h' => ?_
        have e := h.injective _ _ ((Descent.out_nextPass o _).trans ((hout i n).trans hi0)) hi0
          ((h' i (hit i n).symm).1.antisymm (hmin _ ((hit i n).trans ⟨1, rfl⟩)))
        exact Nat.not_dvd_of_pos_of_lt n.succ_pos hn (Function.IsPeriodicPt.minimalPeriod_dvd
          ((Function.iterate_succ_apply' f n i).trans e))
      have hmono : ∀ m n, m < n → n < Function.minimalPeriod f i →
          t (f^[m] i) < t (f^[n] i) := fun m n hmn => by
        induction n, hmn using Nat.le_induction with
        | base => exact hstep m
        | succ n hmn ih => exact fun hn => (ih (n.lt_succ_self.trans hn)).trans (hstep n hn)
      intro m n _ hn hmn
      rw [List.getElem_iterate, List.getElem_iterate]
      exact hmono m n hmn (by rwa [List.length_iterate] at hn)
    · refine (hnd.and (List.pairwise_insertionSort r _)).imp_of_mem
        fun {i j} hi hj hij x hx y hy => ?_
      rw [D.edge_edge, mem_iterate_iff le_rfl] at hx hy
      have hne := mt (hone i hi j hj) hij.1
      exact h.separated i j ((hL i).1 hi).1 ((hL j).1 hj).1 hne (hij.2.lt_of_ne fun e =>
        hij.1 (h.injective i j ((hL i).1 hi).1 ((hL j).1 hj).1 e)) x y hx hy
  · rintro ⟨l, hl, h⟩
    have hout : ∀ d ∈ l, o.out (D.edge d) = false := fun d hd => by rw [o.out_edge, hl.1 d hd]; rfl
    rw [passages_eq hl, List.pairwise_flatMap] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : ∀ d ∈ l, ∀ m n, m < n → n < Function.minimalPeriod f (D.edge d) →
        t (f^[m] (D.edge d)) < t (f^[n] (D.edge d)) := fun d hd m n hmn hn => by
      have := List.pairwise_iff_getElem.1 (h1 d hd) m n
        (by rw [List.length_iterate]; exact hmn.trans hn) (by rwa [List.length_iterate]) hmn
      rwa [List.getElem_iterate, List.getElem_iterate] at this
    have h2 : ∀ d ∈ l, ∀ d' ∈ l, d ≠ d' →
        (∀ x y, f.SameCycle (D.edge d) x → f.SameCycle (D.edge d') y → t x < t y) ∨
        ∀ x y, f.SameCycle (D.edge d) x → f.SameCycle (D.edge d') y → t y < t x := by
      intro d hd d' hd' hne
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd'
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · exact Or.inl fun x y hx hy => List.pairwise_iff_getElem.1 h2 m n hm hn hmn x
          ((mem_iterate_iff le_rfl).2 hx) y ((mem_iterate_iff le_rfl).2 hy)
      · exact absurd rfl hne
      · exact Or.inr fun x y hx hy => List.pairwise_iff_getElem.1 h2 n m hn hm hmn y
          ((mem_iterate_iff le_rfl).2 hy) x ((mem_iterate_iff le_rfl).2 hx)
    have hbase : ∀ i, o.out i = false → ∃ d ∈ l, f.SameCycle (D.edge d) i := fun i hi => by
      obtain ⟨d, hd, hdi⟩ := List.mem_map.1 (hl.2.2 i)
      exact ⟨d, hd, (componentOf_eq_iff o (hout d hd) hi).1 ((D.componentOf_edge d).trans hdi)⟩
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_, fun i j hi hj hne hij i' j' hi' hj' => ?_⟩
    · obtain ⟨d, hd, hdi⟩ := hbase i hi
      obtain ⟨d', hd', hdj⟩ := hbase j hj
      by_cases hdd : d = d'
      · subst hdd
        obtain ⟨m, hm, rfl⟩ := hcyc _ _ hdi
        obtain ⟨n, hn, rfl⟩ := hcyc _ _ hdj
        rcases lt_trichotomy m n with hmn | rfl | hmn
        · exact absurd hij (h1 d hd m n hmn hn).ne
        · rfl
        · exact absurd hij (h1 d hd n m hmn hm).ne'
      · rcases h2 d hd d' hd' hdd with h | h
        · exact absurd hij (h i j hdi hdj).ne
        · exact absurd hij (h i j hdi hdj).ne'
    · obtain ⟨d, hd, hdi⟩ := hbase i hi
      obtain ⟨m, hm, rfl⟩ := hcyc _ _ hdi
      show t _ < t (f (f^[m] (D.edge d))) ∨ _
      rw [← Function.iterate_succ_apply' f]
      rcases Nat.lt_or_eq_of_le hm with hm' | hm'
      · exact Or.inl (h1 d hd m (m + 1) m.lt_succ_self hm')
      · refine Or.inr fun j hj => ?_
        obtain ⟨n, hn, rfl⟩ := hcyc _ _ (hdi.trans hj)
        rw [hm', Function.iterate_minimalPeriod]
        constructor
        · rcases n.eq_zero_or_pos with rfl | hn0
          · rfl
          · exact (h1 d hd 0 n hn0 hn).le
        · rcases (Nat.lt_succ_iff.1 (hn.trans_eq hm'.symm)).lt_or_eq with hnm | rfl
          · exact (h1 d hd n m hnm hm).le
          · rfl
    · obtain ⟨d, hd, hdi⟩ := hbase i hi
      obtain ⟨d', hd', hdj⟩ := hbase j hj
      rcases h2 d hd d' hd' (fun e => hne (hdi.symm.trans (e ▸ hdj))) with h | h
      · exact h i' j' (hdi.trans hi') (hdj.trans hj')
      · exact absurd hij (h i j hdi hdj).le.not_gt

end Published3.Links.Descent
