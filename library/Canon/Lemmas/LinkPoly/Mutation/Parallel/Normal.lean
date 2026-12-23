/-
Normal forms of layered insides and their values.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Stacking

/-!
# Normal forms of layered insides

Numbers of the exits and a choice of rising and falling arcs give over strands at all crossings
inside: the arc of smaller number is on top, on a rising arc the earlier passage, on a falling
one the later passage, and the closed strands lie under the arcs in the order of a stacking.
The reflection of the code with all arcs falling is an outside for which these codes are stacked.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.place`: places along rising and falling arcs.
* `LinkPoly.Mutation.MarkedCode.normalCode`: the code with the over strands of the normal form.
* `LinkPoly.Mutation.MarkedCode.fallTarget`: the outside for which normal forms are stacked.
* `LinkPoly.Mutation.MarkedCode.IsShaped`: keys inside that make a code stacked with that outside.

## Main statements

* `LinkPoly.Mutation.MarkedCode.isShaped_normalCode`: normal forms are shaped.
* `LinkPoly.Mutation.MarkedCode.IsShaped.isStacked`: they are stacked on the reflected target.
* `LinkPoly.Mutation.MarkedCode.isStacked_normalCode`: rising normal forms with any outside.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking arrival)

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-! ### Changed over strands -/

variable (b : Bool) (o : T.code.Crossing → Bool)

/-- The passages left up to the exit do not depend on the over strands. -/
theorem toExit_setOver : (T.setOver b o).toExit = T.toExit :=
  rfl

/-- The exits do not depend on the over strands. -/
theorem exitPoint_setOver : (T.setOver b o).exitPoint = T.exitPoint :=
  rfl

/-- The arcs do not depend on the over strands. -/
theorem onArc_setOver (d : T.code.Dart) : (T.setOver b o).OnArc d ↔ T.OnArc d :=
  Iff.rfl

/-- The regions do not depend on the over strands. -/
theorem region_setOver (d : T.code.Dart) : (T.setOver b o).region d = T.region d :=
  rfl

/-- The keys do not depend on the over strands. -/
theorem innerKey_setOver (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (d : T.code.Dart) : (T.setOver b o).innerKey κ s g f d = T.innerKey κ s g f d := by
  have e : (T.setOver b o).markIndex d = T.markIndex d := rfl
  unfold innerKey innerPart
  simp only [exitPoint_setOver, region_setOver, e]
  congr 1

/-- The number of closed strands does not depend on the over strands. -/
theorem freeCount_setOver : (T.setOver b o).freeCount = T.freeCount := by
  have e : (T.setOver b o).freeDarts = T.freeDarts := by
    unfold freeDarts
    congr 1
  unfold freeCount
  rw [e]
  exact congrArg (T.code.loops + ·) (card_image_eq_card_image _ _ fun d _ d' _ =>
    ((T.setOver b o).code.componentOf_eq_iff_rel d d').trans
      (T.code.componentOf_eq_iff_rel d d').symm)

/-! ### The twice reflected code -/

/-- The arcs of the twice reflected code. -/
theorem edge_flip_flip (d : T.code.Dart) : T.flip.flip.code.edge d = T.code.edge d := by
  have e : ∀ x : T.code.Dart, T.flip.reflectDart x = T.reflectDart x := fun _ => rfl
  show T.flip.reflectDart (T.flip.code.edge (T.flip.reflectDart d)) = _
  simp [e, flipEdge]

/-- The directions of the twice reflected code. -/
theorem out_flip_flip (d : T.code.Dart) : T.flip.flip.ori.out d = T.ori.out d := by
  show ((T.ori.out (T.reflectDart (T.reflectDart d)) ==
      decide (T.region (T.reflectDart (T.reflectDart d)) = none)) ==
    decide (T.flip.region (T.reflectDart d) = none)) = _
  have h : (T.flip.region (T.reflectDart d) = none) ↔ T.region d = none := by
    rw [T.region_flip, T.reflectDart_reflectDart, Option.map_eq_none_iff]
  simp only [T.reflectDart_reflectDart, decide_eq_decide.2 h]
  cases T.ori.out d <;> cases decide (T.region d = none) <;> rfl

/-- The components of the twice reflected code. -/
theorem componentOf_flip_flip_iff (d d' : T.code.Dart) :
    T.flip.flip.code.componentOf d = T.flip.flip.code.componentOf d' ↔
      T.code.componentOf d = T.code.componentOf d' := by
  constructor
  · refine fun e => T.flip.flip.code.eq_of_componentOf_eq (fun x => T.code.componentOf x)
      (fun x => ?_) (fun x => T.code.componentOf_opp x) e
    rw [edge_flip_flip]
    exact T.code.componentOf_edge x
  · refine fun e => T.code.eq_of_componentOf_eq (fun x => T.flip.flip.code.componentOf x)
      (fun x => ?_) (fun x => T.flip.flip.code.componentOf_opp x) e
    rw [← edge_flip_flip]
    exact T.flip.flip.code.componentOf_edge x

/-- The arcs through the circle of the twice reflected code. -/
theorem onArc_flip_flip (d : T.code.Dart) : T.flip.flip.OnArc d ↔ T.OnArc d :=
  exists_congr fun _ => componentOf_flip_flip_iff T _ _

/-- The exits of the twice reflected code. -/
theorem toExit_flip_flip {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d) :
    T.flip.flip.toExit d = T.toExit d ∧ T.flip.flip.exitPoint d = T.exitPoint d := by
  have hnext : nextPass T.flip.flip.code = nextPass T.code := Equiv.ext fun x => by
    rw [nextPass_apply, nextPass_apply]
    exact edge_flip_flip T _
  have harr : arrival T.flip.flip.ori d = arrival T.ori d := by
    unfold arrival
    rw [out_flip_flip]
    rfl
  have hdir : ∀ q, T.flip.flip.dir q = T.dir q := fun q => (T.flip.dir_flip q).trans (T.dir_flip q)
  obtain ⟨hq, hn⟩ := exitPoint_spec hd ha
  obtain ⟨-, hmin⟩ := toExit_spec hd ha
  refine toExit_eq ((hdir _).trans hq) ?_ fun k hk => ?_
  · rw [hnext, harr]
    exact hn
  · rw [hnext, harr]
    rintro ⟨q, hq', e⟩
    exact hmin k hk ⟨q, (hdir q).symm.trans hq', e⟩

/-- A stacking of the code is one of the twice reflected code. -/
theorem isStacking_flip_flip {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) :
    IsStacking T.flip.flip.code f := by
  refine ⟨hf.opp, hf.injective, fun d => ?_, fun d₁ d₂ d' h12 h' hlt =>
    hf.separated d₁ d₂ d' ((componentOf_flip_flip_iff T _ _).1 h12)
      (fun e => h' ((componentOf_flip_flip_iff T _ _).2 e)) hlt⟩
  rw [edge_flip_flip, edge_flip_flip]
  rcases hf.unimodal d with l | l | l
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr fun d' e => l d' ((componentOf_flip_flip_iff T _ _).1 e))

/-! ### Normal forms -/

/-- A number of passages that no arc exceeds. -/
noncomputable def depth : ℕ :=
  Finset.univ.sup T.toExit

/-- The place of a passage: along an arc with `φ` it falls to the exit, along the others it
rises. -/
noncomputable def place (φ : ZMod N → Bool) (d : T.code.Dart) : ℕ :=
  if φ (T.exitPoint d) then T.toExit d else T.depth - T.toExit d

open Classical in
/-- The beginning of the block of an arc: inside for a falling arc with passages inside. -/
noncomputable def blockStart (φ : ZMod N → Bool) (q : ZMod N) : ZMod 4 :=
  if φ q = true ∧ ¬ T.IsMarked (T.code.edge (T.mark q, 0)).1 then 1 else 0

/-- The over strands that agree with keys. -/
noncomputable def keyOver (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (c : T.code.Crossing) : Bool :=
  decide (T.innerKey κ s g f (c, 1) < T.innerKey κ s g f (c, 0))

/-- The code with the over strands of the normal form. -/
noncomputable abbrev normalCode (κ : ZMod N → ℕ) (φ : ZMod N → Bool) (f : T.code.Dart → ℕ) :
    MarkedCode N :=
  T.setOver true (T.keyOver κ (T.blockStart φ) (T.place φ) f)

/-- The outside for which normal forms are stacked: the reflection of the code with all arcs
falling. -/
noncomputable abbrev fallTarget (κ : ZMod N → ℕ) (f : T.code.Dart → ℕ) : MarkedCode N :=
  (T.setOver true (T.keyOver κ (fun _ => 0) T.toExit f)).flip

variable {T}

/-- Keys inside with which a code is stacked on the reflection of the code with all arcs
falling. -/
structure IsShaped (T : MarkedCode N) (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4)
    (g f : T.code.Dart → ℕ) : Prop where
  /-- Different exits have different numbers. -/
  injOn_rank : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q'
  /-- The heights of the closed strands. -/
  stacking : IsStacking T.code f
  /-- The two darts of a passage have one place. -/
  place_opp : ∀ d, T.OnSide true d.1 → g (T.code.opp d) = g d
  /-- Different passages of an arc have different places. -/
  place_inj : ∀ d d', T.OnSide true d.1 → T.OnSide true d'.1 → T.OnArc d → T.OnArc d' →
    T.exitPoint d = T.exitPoint d' → g d = g d' → d' = d ∨ d' = T.code.opp d
  /-- A block does not begin with the strand outside. -/
  ne_three : ∀ q, s q ≠ 3
  /-- A block that begins inside has passages inside. -/
  nonempty : ∀ q, T.dir q = false → s q = 1 → ¬ T.IsMarked (T.code.edge (T.mark q, 0)).1
  /-- A passage has a lower neighbour or is the lowest of its block. -/
  shape : ∀ d, T.OnSide true d.1 → T.OnArc d →
    T.innerKey κ s g f (T.code.edge d) < T.innerKey κ s g f d ∨
    T.innerKey κ s g f (T.code.edge (T.code.opp d)) < T.innerKey κ s g f d ∨
    (s (T.exitPoint d) = 1 ∧ ∀ d', T.OnSide true d'.1 → T.OnArc d' →
      T.exitPoint d' = T.exitPoint d → g d ≤ g d')
  /-- The over strands agree with the keys. -/
  over : ∀ c, T.OnSide true c → T.code.oddOver c = T.keyOver κ s g f c

/-- An arc with a passage inside does not go from the exit straight to the circle. -/
theorem not_isMarked_edge_exit : ∀ n d, T.toExit d = n → T.OnSide true d.1 → T.OnArc d →
    ¬ T.IsMarked (T.code.edge (T.mark (T.exitPoint d), 0)).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn hs ha
    obtain ⟨y, hy, hys, hya, hq, ht⟩ : ∃ y, T.ori.out y = true ∧ T.OnSide true y.1 ∧ T.OnArc y ∧
        T.exitPoint y = T.exitPoint d ∧ T.toExit y = n := by
      cases hout : T.ori.out d
      · exact ⟨T.code.opp d, by rw [T.ori.out_opp, hout]; rfl, hs, (onArc_opp d).2 ha,
          (toExit_opp d).2, (toExit_opp d).1.trans hn⟩
      · exact ⟨d, hout, hs, ha, rfl, hn⟩
    obtain ⟨t1, t2⟩ := toExit_edge (T.region_of_onSide hys) hya hy
    rcases eq_mark_or_onSide ((T.region_edge y).trans (T.region_of_onSide hys)) with h | ⟨r, hr⟩
    · have := ih (T.toExit (T.code.edge y)) (by omega) (T.code.edge y) rfl h
        ((onArc_edge y).2 hya)
      rwa [t2, hq] at this
    · have hdir : T.dir r = false := by
        show T.ori.out (T.mark r, 0) = false
        rw [← hr, T.ori.out_edge, hy]
        rfl
      rw [hr, (toExit_mark hdir).2, hq] at t2
      rw [← t2, ← hr, T.code.edge_edge]
      exact hys.1

/-- The two darts of a passage have one place. -/
theorem place_opp (φ : ZMod N → Bool) (d : T.code.Dart) :
    T.place φ (T.code.opp d) = T.place φ d := by
  unfold place
  rw [(toExit_opp d).1, (toExit_opp d).2]

/-- An arc inside is not yet at its exit. -/
theorem toExit_pos {d : T.code.Dart} (hs : T.OnSide true d.1) (ha : T.OnArc d) :
    0 < T.toExit d := by
  obtain ⟨-, hn⟩ := exitPoint_spec (T.region_of_onSide hs) ha
  rcases Nat.eq_zero_or_pos (T.toExit d) with h0 | h0
  · rw [h0, Function.iterate_zero_apply] at hn
    have hfst : d.1 = T.mark (T.exitPoint d) := by
      rcases KauffmanDescent.arrival_eq_or T.ori d with e | e <;>
        exact (congrArg Prod.fst (e.symm.trans hn))
    exact absurd ⟨_, hfst.symm⟩ hs.1
  · exact h0

/-- Different passages of an arc have different places. -/
theorem eq_or_eq_opp_of_place {φ : ZMod N → Bool} {d d' : T.code.Dart} (hs : T.OnSide true d.1)
    (hs' : T.OnSide true d'.1) (ha : T.OnArc d) (ha' : T.OnArc d')
    (hq : T.exitPoint d = T.exitPoint d') (e : T.place φ d = T.place φ d') :
    d' = d ∨ d' = T.code.opp d := by
  refine eq_or_eq_opp_of_toExit (T.region_of_onSide hs) ha (T.region_of_onSide hs') ha' hq ?_
  have h1 : T.toExit d ≤ T.depth := Finset.le_sup (Finset.mem_univ d)
  have h2 : T.toExit d' ≤ T.depth := Finset.le_sup (Finset.mem_univ d')
  unfold place at e
  rw [hq] at e
  split_ifs at e <;> omega

/-- On a rising arc the passage before is lower; on a falling one the passage after is lower or
the passage is the lowest. -/
theorem shape_place (κ : ZMod N → ℕ) (φ : ZMod N → Bool) (f : T.code.Dart → ℕ) {d : T.code.Dart}
    (hs : T.OnSide true d.1) (ha : T.OnArc d) :
    T.innerKey κ (T.blockStart φ) (T.place φ) f (T.code.edge d) <
        T.innerKey κ (T.blockStart φ) (T.place φ) f d ∨
      T.innerKey κ (T.blockStart φ) (T.place φ) f (T.code.edge (T.code.opp d)) <
        T.innerKey κ (T.blockStart φ) (T.place φ) f d ∨
      (T.blockStart φ (T.exitPoint d) = 1 ∧ ∀ d', T.OnSide true d'.1 → T.OnArc d' →
        T.exitPoint d' = T.exitPoint d → T.place φ d ≤ T.place φ d') := by
  have hnm := not_isMarked_edge_exit _ d rfl hs ha
  have hle : ∀ x, T.toExit x ≤ T.depth := fun x => Finset.le_sup (Finset.mem_univ x)
  obtain ⟨y, hy, hyd⟩ : ∃ y, T.ori.out y = φ (T.exitPoint d) ∧ (y = d ∨ y = T.code.opp d) := by
    cases hout : T.ori.out d <;> cases hφ : φ (T.exitPoint d)
    · exact ⟨d, hout, Or.inl rfl⟩
    · exact ⟨T.code.opp d, by rw [T.ori.out_opp, hout]; rfl, Or.inr rfl⟩
    · exact ⟨T.code.opp d, by rw [T.ori.out_opp, hout]; rfl, Or.inr rfl⟩
    · exact ⟨d, hout, Or.inl rfl⟩
  obtain ⟨hyr, hya, hyq, hyt⟩ : T.region y = some true ∧ T.OnArc y ∧
      T.exitPoint y = T.exitPoint d ∧ T.toExit y = T.toExit d := by
    rcases hyd with rfl | rfl
    · exact ⟨T.region_of_onSide hs, ha, rfl, rfl⟩
    · exact ⟨region_opp hs, (onArc_opp d).2 ha, (toExit_opp d).2, (toExit_opp d).1⟩
  suffices T.innerKey κ (T.blockStart φ) (T.place φ) f (T.code.edge y) <
        T.innerKey κ (T.blockStart φ) (T.place φ) f d ∨
      (T.blockStart φ (T.exitPoint d) = 1 ∧ ∀ d', T.OnSide true d'.1 → T.OnArc d' →
        T.exitPoint d' = T.exitPoint d → T.place φ d ≤ T.place φ d') by
    rcases this with l | l
    · rcases hyd with rfl | rfl
      · exact Or.inl l
      · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr l)
  have hea : T.OnArc (T.code.edge y) := (onArc_edge y).2 hya
  have her : T.region (T.code.edge y) = some true := (T.region_edge y).trans hyr
  rw [innerKey_onSide hs ha]
  cases hφ : φ (T.exitPoint d) <;> rw [hφ] at hy
  · -- rising
    have hb : T.blockStart φ (T.exitPoint d) = 0 := by simp [blockStart, hφ]
    have heo : T.ori.out (T.code.edge y) = true := by rw [T.ori.out_edge, hy]; rfl
    obtain ⟨t1, t2⟩ := toExit_edge her hea heo
    rw [T.code.edge_edge, hyt] at t1
    rw [T.code.edge_edge, hyq] at t2
    refine Or.inl ?_
    rcases eq_mark_or_onSide her with h | ⟨r, hr⟩
    · rw [innerKey_onSide h hea, ← t2, stackKey_lt_iff]
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
      have := hle (T.code.edge y)
      simp only [place, ← t2, hφ, Bool.false_eq_true, if_false]
      omega
    · rw [hr] at heo t2
      rw [hr, innerKey_mark, show T.dir r = true from heo, if_pos rfl, ← t2, hb, stackKey_lt_iff]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩
  · -- falling
    have hb : T.blockStart φ (T.exitPoint d) = 1 := by simp [blockStart, hφ, hnm]
    obtain ⟨t1, t2⟩ := toExit_edge hyr hya hy
    rw [hyt] at t1
    rw [hyq] at t2
    rcases eq_mark_or_onSide her with h | ⟨r, hr⟩
    · refine Or.inl ?_
      rw [innerKey_onSide h hea, t2, stackKey_lt_iff]
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
      simp only [place, t2, hφ, if_true]
      omega
    · refine Or.inr ⟨hb, fun d' hs' ha' hq => ?_⟩
      have hdir : T.dir r = false := by
        show T.ori.out (T.mark r, 0) = false
        rw [← hr, T.ori.out_edge, hy]
        rfl
      have := toExit_pos hs' ha'
      rw [hr, (toExit_mark hdir).1] at t1
      simp only [place, hq, hφ, if_true]
      omega

/-- **Normal forms are shaped.** -/
theorem isShaped_normalCode {κ : ZMod N → ℕ} {φ : ZMod N → Bool} {f : T.code.Dart → ℕ}
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
    (hf : IsStacking T.code f) :
    (T.normalCode κ φ f).IsShaped κ (T.blockStart φ) (T.place φ) f := by
  refine ⟨hκ, ⟨hf.opp, hf.injective, hf.unimodal, hf.separated⟩, fun d _ => place_opp (T := T) φ d,
    fun d d' hs hs' ha ha' hq e =>
      eq_or_eq_opp_of_place (T := T) (φ := φ) (d := d) (d' := d') hs hs' ha ha' hq e, fun q => ?_,
    fun q _ hq => ?_, fun d hs ha => ?_, fun c hc => ?_⟩
  · unfold blockStart
    split_ifs <;> decide
  · have hq' : T.blockStart φ q = 1 := hq
    unfold blockStart at hq'
    split_ifs at hq' with h1
    · exact h1.2
    · exact absurd hq' (by decide)
  · rw [innerKey_setOver, innerKey_setOver, innerKey_setOver]
    rw [exitPoint_setOver]
    rcases shape_place (T := T) (d := d) κ φ f hs ha with l | l | ⟨l1, l2⟩
    · exact Or.inl l
    · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr ⟨l1, fun d' h1 h2 h3 => l2 d' h1 h2 h3⟩)
  · rw [oddOver_setOver T hc]
    unfold keyOver
    rw [innerKey_setOver, innerKey_setOver]

/-- The exits of the reflected target agree with those inside. -/
theorem exitPoint_fallTarget (κ : ZMod N → ℕ) (f : T.code.Dart → ℕ) {d : T.code.Dart}
    (hd : T.region d = some true) (ha : T.OnArc d) :
    (T.fallTarget κ f).flip.toExit d = T.toExit d ∧
      (T.fallTarget κ f).flip.exitPoint d = T.exitPoint d :=
  toExit_flip_flip (T.setOver true (T.keyOver κ (fun _ => 0) T.toExit f)) (d := d) hd ha

/-- The reflected target matches. -/
theorem matches_fallTarget (κ : ZMod N → ℕ) (f : T.code.Dart → ℕ) :
    T.Matches (T.fallTarget κ f) :=
  fun p => ((T.setOver true (T.keyOver κ (fun _ => 0) T.toExit f)).dir_flip p).symm

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The over strands of the reflected target agree with its keys. -/
theorem oddOver_fallTarget {κ : ZMod N → ℕ} (s : ZMod N → ZMod 4) {f : T.code.Dart → ℕ}
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
    (hf : IsStacking T.code f) {c : T.code.Crossing} (hcT : T.OnSide true c) :
    (T.fallTarget κ f).code.oddOver c = decide
      ((T.fallTarget κ f).outerKey κ s f ((T.fallTarget κ f).reflectDart (c, 1)) <
        (T.fallTarget κ f).outerKey κ s f ((T.fallTarget κ f).reflectDart (c, 0))) := by
  let T' := T.setOver true (T.keyOver κ (fun _ => 0) T.toExit f)
  have hval : ∀ i : ZMod 4, (T.fallTarget κ f).reflectDart (c, i) = (c, -i) := fun i => by
    show ((c, (if T'.flip.IsMarked c then (2 : ZMod 4) else 0) - i) : T.code.Dart) = _
    rw [if_neg (show ¬ T'.flip.IsMarked c from hcT.1), zero_sub]
  rw [hval, hval, show (-(1 : ZMod 4)) = 3 from rfl, show (-(0 : ZMod 4)) = 0 from rfl]
  have hover : (T.fallTarget κ f).code.oddOver c = T'.code.isOver (c, 3) := by
    show T'.code.isOver (T'.reflectDart (c, 1)) = _
    congr 1
    show ((c, (if T'.IsMarked c then (2 : ZMod 4) else 0) - 1) : T.code.Dart) = _
    rw [if_neg (show ¬ T'.IsMarked c from hcT.1)]
    rfl
  have h31 : T'.code.isOver (c, 3) = T'.code.oddOver c := by
    rw [T'.code.isOver_eq]
    cases T'.code.oddOver c <;> rfl
  rw [hover, h31, oddOver_setOver T hcT]
  have hk : ∀ i : ZMod 4, T.innerKey κ (fun _ => 0) T.toExit f (c, i) =
      if T.OnArc (c, i) then stackKey 1 (κ (T.exitPoint (c, i))) 1 (T.toExit (c, i))
      else stackKey 2 0 0 (f (c, i)) := fun i => by
    by_cases ha : T.OnArc (c, i)
    · rw [if_pos ha, innerKey_onSide (d := (c, i)) hcT ha]
      rfl
    · rw [if_neg ha, innerKey_free (by rw [T.region_of_onSide (d := (c, i)) hcT]; simp) ha]
  have hout : ∀ i : ZMod 4, (T.fallTarget κ f).outerKey κ s f (c, i) =
      if T.OnArc (c, i) then stackKey 1 (κ (T.exitPoint (c, i)))
        ((3 : ZMod 4) - s (T.exitPoint (c, i))).val (T.toExit (c, i))
      else stackKey 3 0 0 (f (c, i)) := fun i => by
    have hiff : (T.fallTarget κ f).flip.OnArc (c, i) ↔ T.OnArc (c, i) :=
      onArc_flip_flip T' (c, i)
    unfold outerKey
    by_cases ha : T.OnArc (c, i)
    · obtain ⟨e1, e2⟩ :=
        exitPoint_fallTarget κ f (T.region_of_onSide (d := (c, i)) hcT) ha
      rw [if_pos ha, if_pos (hiff.2 ha), e1, e2]
    · rw [if_neg ha, if_neg fun h => ha (hiff.1 h)]
  have h3 : (T.OnArc (c, 3) ↔ T.OnArc (c, 1)) ∧ T.toExit (c, 3) = T.toExit (c, 1) ∧
      T.exitPoint (c, 3) = T.exitPoint (c, 1) ∧ f (c, 3) = f (c, 1) :=
    ⟨onArc_opp (c, 1), (toExit_opp (T := T) (c, 1)).1, (toExit_opp (T := T) (c, 1)).2,
      hf.opp (c, 1)⟩
  have hq : ∀ i, T.OnArc (c, i) → T.dir (T.exitPoint (c, i)) = false := fun i ha =>
    (exitPoint_spec (T.region_of_onSide (d := (c, i)) hcT) ha).1
  unfold keyOver
  rw [decide_eq_decide, hk, hk, hout, hout]
  simp only [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
  by_cases h1 : T.OnArc (c, 1) <;> by_cases h0 : T.OnArc (c, 0) <;>
    simp only [if_pos, if_neg, h1, h0, not_false_iff, stackKey_lt_iff, lt_irrefl, true_and,
      false_or] <;> try omega
  by_cases e : κ (T.exitPoint (c, 1)) = κ (T.exitPoint (c, 0))
  · rw [hκ _ _ (hq 1 h1) (hq 0 h0) e]
    simp only [lt_irrefl, true_and, false_or]
  · omega

/-- A shaped form of changed over strands is stacked on the reflected target. -/
theorem IsShaped.isStacked {o : T.code.Crossing → Bool} {κ : ZMod N → ℕ}
    {s : ZMod N → ZMod 4} {g f : T.code.Dart → ℕ}
    (S : (T.setOver true o).IsShaped κ s g f) :
    IsStacked (T := T.setOver true o) (U := T.fallTarget κ f)
        (matches_fallTarget κ f) κ s g f f := by
  have hexit : ∀ p, (T.fallTarget κ f).flip.exitPoint (T.mark p, 0) = T.exitPoint (T.mark p, 0) :=
    fun p => (exitPoint_fallTarget κ f (region_mark_zero p) (onArc_mark p)).2
  have hone : ∀ q q', T.dir q = false → T.dir q' = false →
      exitComponent (T := T.setOver true o) (matches_fallTarget κ f) q' =
        exitComponent (T := T.setOver true o) (matches_fallTarget κ f) q → q' = q := by
    intro q q' hq hq' e
    obtain ⟨p, hp, hpq⟩ := exitPoint_bijOn.surjOn hq
    exact eq_of_exitComponent_eq (T := T.setOver true o) (U := T.fallTarget κ f)
      (matches_fallTarget κ f) hp hpq ((hexit p).trans hpq) hq' e
  refine ⟨S.injOn_rank, S.stacking, isStacking_flip_flip _ ⟨S.stacking.opp, S.stacking.injective,
    S.stacking.unimodal, S.stacking.separated⟩, S.place_opp, S.place_inj, S.ne_three, ?_,
    S.nonempty, S.shape, fun p _ => Or.inl (hexit p).symm, fun q₁ q₂ q' h₁ h₂ _ e _ hlt => ?_,
    S.over, fun c hc => ?_⟩
  · intro q hq _
    obtain ⟨p, hp, hpq⟩ := (exitPoint_bijOn (T := T)).surjOn hq
    exact ⟨p, hp, hpq, (hexit p).trans hpq⟩
  · rwa [hone q₁ q₂ h₁ h₂ e]
  · exact oddOver_fallTarget (T := T) (c := c) s S.injOn_rank ⟨S.stacking.opp, S.stacking.injective,
      S.stacking.unimodal, S.stacking.separated⟩ ⟨hc.1, by simpa using hc.2⟩

/-- Two insides with one pairing, stacked on one outside, have values in the ratio given by their
closed strands. -/
theorem IsStacked.value_mul_pow (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {T' U : MarkedCode N}
    {h : T.Matches U} {h' : T'.Matches U} {κ κ' : ZMod N → ℕ} {s s' : ZMod N → ZMod 4}
    {g f : T.code.Dart → ℕ} {g' f₁ : T'.code.Dart → ℕ} {f' f₁' : U.flip.code.Dart → ℕ}
    (S : IsStacked h κ s g f f') (S' : IsStacked h' κ' s' g' f₁ f₁')
    (hpair : ∀ p, T.exitPoint (T.mark p, 0) = T'.exitPoint (T'.mark p, 0)) :
    δ ^ T'.freeCount * value a z δ T U = δ ^ T.freeCount * value a z δ T' U := by
  rw [S.value_eq_pow hδ, S'.value_eq_pow hδ, ← pow_add, ← pow_add]
  have e := numComponents_glue_add h h' hpair
  have h1 := numComponents_glue h
  have h2 := numComponents_glue h'
  congr 1
  omega

/-- **Rising normal forms are stacked on every outside** that respects the numbers of the
exits. -/
theorem isStacked_normalCode {κ : ZMod N → ℕ} {f : T.code.Dart → ℕ} {U : MarkedCode N}
    {f' : U.flip.code.Dart → ℕ} (h : T.Matches U)
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
    (hf : IsStacking T.code f) (hf' : IsStacking U.flip.code f')
    (hsucc : ∀ p, T.dir p = true →
      T.exitPoint (T.mark p, 0) = U.flip.exitPoint (U.mark p, 0) ∨
      κ (U.flip.exitPoint (U.mark p, 0)) < κ (T.exitPoint (T.mark p, 0)) ∨
      ∀ q, T.dir q = false →
        exitComponent (T := T.normalCode κ (fun _ => false) f) (U := U) h q =
          exitComponent (T := T.normalCode κ (fun _ => false) f) (U := U) h
            (T.exitPoint (T.mark p, 0)) →
        κ (T.exitPoint (T.mark p, 0)) ≤ κ q)
    (hcontig : ∀ q₁ q₂ q', T.dir q₁ = false → T.dir q₂ = false → T.dir q' = false →
      exitComponent (T := T.normalCode κ (fun _ => false) f) (U := U) h q₂ =
        exitComponent (T := T.normalCode κ (fun _ => false) f) (U := U) h q₁ →
      exitComponent (T := T.normalCode κ (fun _ => false) f) (U := U) h q' ≠
        exitComponent (T := T.normalCode κ (fun _ => false) f) (U := U) h q₁ →
      κ q₁ < κ q' → κ q₂ < κ q')
    (hover : ∀ c, U.OnSide false c → U.code.oddOver c =
      decide (U.outerKey κ (fun _ => 0) f' (U.reflectDart (c, 1)) <
        U.outerKey κ (fun _ => 0) f' (U.reflectDart (c, 0)))) :
    IsStacked (T := T.normalCode κ (fun _ => false) f) (U := U) h κ
      (T.blockStart fun _ => false) (T.place fun _ => false) f f' := by
  have hs0 : T.blockStart (fun _ => false) = fun _ => 0 := funext fun q => by simp [blockStart]
  have S := isShaped_normalCode (φ := fun _ => false) hκ hf
  refine ⟨S.injOn_rank, S.stacking, hf', S.place_opp, S.place_inj, S.ne_three,
    fun q _ hne => absurd (congrFun hs0 q) hne, S.nonempty, S.shape, hsucc, hcontig, S.over, ?_⟩
  rw [hs0]
  exact hover

end MarkedCode

end Mutation

end LinkPoly
