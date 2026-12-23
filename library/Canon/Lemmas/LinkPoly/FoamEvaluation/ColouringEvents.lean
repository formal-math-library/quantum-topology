/-
The events of coloured resolutions as levels of open foams between them.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenJoins

/-!
# Parities between coloured resolutions

The events of two pigments in a coloured resolution, as points of the plane, are balanced levels
at the ends of a slab foam over it.  If the events of the resolution above are those of the one
below renamed, with one pair more or one pair less, and renamed events are joined by paths, the
circles with the references and the gauges of the two choices see only the pair.

* `GlFoam.SlabFoam.even_openCircleCount_through`, `even_openCircleCount_birth`,
  `even_openCircleCount_death`: the parities at lists of events.
* `GlFoam.BraidDrawing.colouringPoints`, `GlFoam.BraidDrawing.isEventLevel_colouringPoints`.
* `GlFoam.Vinyl.levelEvents_relabel`, `GlFoam.Vinyl.choiceGauge_relabel`: labels do not matter.
* `GlFoam.BraidDrawing.even_circles_through`, `even_circles_birth`, `even_circles_death`: the
  parities in terms of `choiceGauge`.
-/

namespace GlFoam

namespace SlabFoam

variable {Γ Γ' : PlaneWeb} {N : ℕ} {i j : Fin N}
  {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}
  {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} {L₀ L₁ A B A' B' : List (Bool × (ℝ × ℝ))}
  {b b' : Bool} {x₀ x₁ y₀ y₁ : ℝ × ℝ}
  (hb : FoamBetween.IsFillable (W.bottomPigments y))
  (ht : FoamBetween.IsFillable (W.topPigments y))
  (h₀ : IsEventLevel L₀ (y.startsAt i j 0) (y.endsAt i j 0))
  (h₁ : IsEventLevel L₁ (y.endsAt i j 1) (y.startsAt i j 1))
  (hR : HasArcs y i j R)
  (hexit : ∀ a b, R a b → ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧ Relation.EqvGen R a w)

/-- The relation of events joined by a path from the lower plane to the upper. -/
abbrev IsJoined (R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop) (e e' : Bool × (ℝ × ℝ)) : Prop :=
  e.1 = e'.1 ∧ Relation.EqvGen R (e.2, 0) (e'.2, 1)

/-- Events that go through are joined. -/
theorem isEventJoin_of_isJoined {l l' : List (Bool × (ℝ × ℝ))}
    (hl : List.Forall₂ (IsJoined R) l l') :
    IsEventJoin (Relation.EqvGen R) (eventsAt 1 l' ++ turnEvents (eventsAt 0 l))
      ((eventPoints false l').length : ℤ) := by
  have hj := IsEventJoin.through (J := Relation.EqvGen R) (fun _ _ => .symm _ _)
    (l := eventsAt 1 l') (l' := eventsAt 0 l) (by
      simp only [eventsAt, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hl.flip.imp fun e e' he => ⟨he.1.symm, he.2.symm _ _⟩)
  simpa [eventsAt, eventPoints_map (fun p : ℝ × ℝ => (p, (1 : ℝ)))] using hj

/-- Events that go through are as many of either mark at both planes. -/
theorem length_eventPoints_of_isJoined {l l' : List (Bool × (ℝ × ℝ))}
    (hl : List.Forall₂ (IsJoined R) l l') (up : Bool) :
    (eventPoints up l).length = (eventPoints up l').length := by
  induction hl with
  | nil => rfl
  | cons he _ ih => simp only [eventPoints, he.1]; split_ifs <;> simp [ih]

include hb ht h₀ h₁ hR hexit in
/-- The parity from a join, with the change of the gauge. -/
theorem even_openCircleCount_of_join {e δ : ℤ}
    (hjoin : IsEventJoin (Relation.EqvGen R) (eventsAt 1 L₁ ++ turnEvents (eventsAt 0 L₀)) e)
    (he : Even (e + (eventPoints true L₀).length + δ)) :
    Even ((y.openCircleCount i j (eventRefs L₀) (eventRefs L₁) : ℤ) + (eventRefs L₀).card +
      (eventGauge 0 L₁ + (eventPoints true L₁).length -
        (eventGauge 0 L₀ + (eventPoints true L₀).length)) + δ) := by
  have bal : ∀ {L U D}, IsEventLevel L U D → eventExcess L = 0 := fun hL => by
    rw [eventExcess, hL.balanced, sub_self]
  obtain ⟨k, hk⟩ := even_openCircleCount_join hb ht h₀.refs h₁.refs rfl rfl (bal h₀) (bal h₁)
    h₀.nodup h₁.nodup hR hexit hjoin
  obtain ⟨l, hl⟩ := he
  exact ⟨k + δ - l - eventGauge 0 L₀, by omega⟩

include hb ht h₀ h₁ hR hexit in
/-- **All events go through.** -/
theorem even_openCircleCount_through (hj : List.Forall₂ (IsJoined R) L₀ L₁) :
    Even ((y.openCircleCount i j (eventRefs L₀) (eventRefs L₁) : ℤ) + (eventRefs L₀).card +
      (eventGauge 0 L₁ + (eventPoints true L₁).length -
        (eventGauge 0 L₀ + (eventPoints true L₀).length))) := by
  have := even_openCircleCount_of_join hb ht h₀ h₁ hR hexit (isEventJoin_of_isJoined hj)
    (δ := 0) ⟨((eventPoints true L₀).length : ℤ), by
      rw [← length_eventPoints_of_isJoined hj, h₀.balanced]
      ring⟩
  simpa using this

include hb ht h₀ h₁ hR hexit in
/-- **A birth.** -/
theorem even_openCircleCount_birth (hL₁ : L₁ = A' ++ (b', x₁) :: (!b', y₁) :: B')
    (hj : List.Forall₂ (IsJoined R) L₀ (A' ++ B'))
    (hpair : Relation.EqvGen R (x₁, 1) (y₁, 1)) :
    Even ((y.openCircleCount i j (eventRefs L₀) (eventRefs L₁) : ℤ) + (eventRefs L₀).card +
      (eventGauge 0 L₁ + (eventPoints true L₁).length -
        (eventGauge 0 L₀ + (eventPoints true L₀).length)) + if b' then 0 else 1) := by
  have hjoin := isEventJoin_of_isJoined hj
  rw [eventsAt, List.map_append, List.append_assoc] at hjoin
  have hjoin' : IsEventJoin (Relation.EqvGen R)
      (eventsAt 1 L₁ ++ turnEvents (eventsAt 0 L₀))
      ((eventPoints false (A' ++ B')).length + if b' then 0 else 1) := by
    simpa [hL₁, eventsAt] using hjoin.pair b' (x₁, (1 : ℝ)) (y₁, 1) hpair
  refine even_openCircleCount_of_join hb ht h₀ h₁ hR hexit hjoin'
    ⟨((eventPoints true L₀).length : ℤ) + if b' then 0 else 1, ?_⟩
  rw [← length_eventPoints_of_isJoined hj, ← h₀.balanced]
  ring

include hb ht h₀ h₁ hR hexit in
/-- **A death.** -/
theorem even_openCircleCount_death (hL₀ : L₀ = A ++ (b, x₀) :: (!b, y₀) :: B)
    (hj : List.Forall₂ (IsJoined R) (A ++ B) L₁)
    (hpair : Relation.EqvGen R (x₀, 0) (y₀, 0)) :
    Even ((y.openCircleCount i j (eventRefs L₀) (eventRefs L₁) : ℤ) + (eventRefs L₀).card +
      (eventGauge 0 L₁ + (eventPoints true L₁).length -
        (eventGauge 0 L₀ + (eventPoints true L₀).length)) + (1 + if b then 0 else 1)) := by
  have hjoin := isEventJoin_of_isJoined hj
  rw [eventsAt, eventsAt, List.map_append, turnEvents_append, ← List.append_assoc] at hjoin
  have hjoin' : IsEventJoin (Relation.EqvGen R)
      (eventsAt 1 L₁ ++ turnEvents (eventsAt 0 L₀))
      ((eventPoints false L₁).length + if b then 0 else 1) := by
    simpa [hL₀, eventsAt, turnEvents_append, turnEvents_cons] using
      hjoin.pair b (y₀, (0 : ℝ)) (x₀, 0) (hpair.symm _ _)
  refine even_openCircleCount_of_join hb ht h₀ h₁ hR hexit hjoin'
    ⟨((eventPoints false L₁).length : ℤ) + 1 + if b then 0 else 1, ?_⟩
  have := length_eventPoints_of_isJoined hj true
  have := h₁.balanced
  simp only [eventPoints_append, List.length_append, hL₀] at *
  cases b <;> simp [eventPoints] <;> omega

end SlabFoam

namespace Vinyl

variable {k : ℕ} {C α β : Type*} [DecidableEq C] (i j : C) (f : α → β)

/-- Along letters on which `ρ` is the relabelling the events are renamed by `ρ`. -/
theorem rankEvents_relabel {ρ : α × Bool → β × Bool} (r : ℕ) :
    ∀ (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool),
      (∀ x ∈ L, ∀ b, ρ (x.2, b) = (f x.2, b)) →
        rankEvents i j r (L.map fun x => (x.1, f x.2)) y bs =
          mapEvents ρ (rankEvents i j r L y bs)
  | [], _, _, _ => rfl
  | x :: L, y, bs, h => by
    simp only [List.map_cons, rankEvents, mapEvents, List.map_append,
      rankEvents_relabel r L _ _ fun z hz => h z (List.mem_cons_of_mem _ hz)]
    congr 1
    simp only [letterEvents]
    split_ifs <;> simp [h x (List.mem_cons_self ..)]

/-- The events of a relabelled word are the relabelled events. -/
theorem levelEvents_relabel (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool) :
    levelEvents i j (L.map fun x => (x.1, f x.2)) y bs =
      mapEvents (fun x => (f x.1, x.2)) (levelEvents i j L y bs) := by
  simp only [levelEvents, mapEvents, List.map_flatMap,
    rankEvents_relabel i j f (ρ := fun x => (f x.1, x.2)) _ L y bs fun _ _ _ => rfl]

/-- The gauge of a choice does not depend on the labels. -/
theorem choiceGauge_relabel (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool) :
    choiceGauge i j (L.map fun x => (x.1, f x.2)) y bs = choiceGauge i j L y bs := by
  simp only [choiceGauge, levelEvents_relabel, mapEvents,
    eventPoints_map (fun x : α × Bool => (f x.1, x.2)),
    eventGauge_map (fun x : α × Bool => (f x.1, x.2)), List.length_map]

/-- A choice is gauged as the bare word is. -/
theorem choiceGauge_eq_word (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool) :
    choiceGauge i j L y bs =
      choiceGauge i j ((L.map Prod.fst).map fun a => (a, ())) y bs := by
  rw [List.map_map]
  exact (choiceGauge_relabel i j (fun _ => ()) L y bs).symm

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m m' : ℕ} {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)} {N : ℕ}
  {r : (diagram w).State} {r' : (diagram w').State}

variable (w N r) in
/-- The events of two pigments as points of the plane. -/
noncomputable def colouringPoints (a : LevelColouring w N r) (i j : Fin N) :
    List (Bool × (ℝ × ℝ)) :=
  (colouringEvents w N r a i j).map fun e => (e.1, eventPoint w e.2)

variable {a : LevelColouring w N r} {a' : LevelColouring w' N r'} {i j : Fin N}

/-- Their references are those of the resolution. -/
theorem eventRefs_colouringPoints :
    eventRefs (colouringPoints w N r a i j) = levelRefs w N r a i j := by
  simp only [eventRefs, colouringPoints, eventPoints_map, levelRefs]

/-- Their gauge is that of the choice. -/
theorem eventGauge_colouringPoints :
    eventGauge 0 (colouringPoints w N r a i j) +
        (eventPoints true (colouringPoints w N r a i j)).length =
      choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1) := by
  simp only [colouringPoints, eventGauge_map, eventPoints_map, List.length_map, choiceGauge,
    colouringEvents]

/-- **The events of a coloured resolution are a level.** -/
theorem isEventLevel_colouringPoints (hij : i ≠ j) :
    IsEventLevel (colouringPoints w N r a i j)
      (((diagram w).resolution r).upCrossings (toColouring w N r a).1 i j)
      (((diagram w).resolution r).downCrossings (toColouring w N r a).1 i j) := by
  have hstep := fun c => (isStep_iff w N r c _ _).2 (a.2.2 c)
  have hclosed : bottomLevel ((labelledWord w r).map Prod.fst) (a.1 0)
      (choicesOf (wide w r) a.1) = a.1 0 := by
    rw [map_fst_labelledWord]
    exact (bottomLevel_choicesOf (fun c => (w.get c).1.1) (wide w r) (letter_lt w) a.1
      hstep).1.trans a.2.1
  refine ⟨?_, fun b => ?_, eventRefs_colouringPoints (a := a) ▸
    isLevelReference_levelRefs w N r a i j hij⟩
  · simpa [colouringPoints, eventPoints_map, colouringEvents] using
      length_eventPoints_levelEvents i j hij hclosed
  · rw [colouringPoints, eventPoints_map]
    exact (nodup_eventPoints _ _ (nodup_levelEvents_choicesOf i j (letter_lt w) hstep)).map
      (eventPoint_injective w)

variable {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}
  {ρ : Fin w.length × Bool → Fin w'.length × Bool}

/-- Events joined one by one. -/
theorem forall₂_isJoined_map {l : List (Bool × Fin w.length × Bool)}
    (h : ∀ e ∈ l, Relation.EqvGen R (eventPoint w e.2, 0) (eventPoint w' (ρ e.2), 1)) :
    List.Forall₂ (SlabFoam.IsJoined R) (l.map fun e => (e.1, eventPoint w e.2))
      ((mapEvents ρ l).map fun e => (e.1, eventPoint w' e.2)) := by
  induction l with
  | nil => exact .nil
  | cons e l ih =>
    exact .cons ⟨rfl, h e (List.mem_cons_self ..)⟩
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

variable {Γ Γ' : PlaneWeb} {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}
  (hb : FoamBetween.IsFillable (W.bottomPigments y))
  (ht : FoamBetween.IsFillable (W.topPigments y))
  (h₀ : IsEventLevel (colouringPoints w N r a i j) (y.startsAt i j 0) (y.endsAt i j 0))
  (h₁ : IsEventLevel (colouringPoints w' N r' a' i j)
    (y.endsAt i j 1) (y.startsAt i j 1))
  (hR : SlabFoam.HasArcs y i j R)
  (hexit : ∀ u v, R u v → ∃ x, (x.2 = 0 ∨ x.2 = 1) ∧ Relation.EqvGen R u x)

include hb ht h₀ h₁ hR hexit in
/-- **No pair changes.** -/
theorem even_circles_through
    (heq : colouringEvents w' N r' a' i j = mapEvents ρ (colouringEvents w N r a i j))
    (hρ : ∀ e ∈ colouringEvents w N r a i j,
      Relation.EqvGen R (eventPoint w e.2, 0) (eventPoint w' (ρ e.2), 1)) :
    Even ((y.openCircleCount i j (levelRefs w N r a i j) (levelRefs w' N r' a' i j) : ℤ) +
      (levelRefs w N r a i j).card +
      (choiceGauge i j (labelledWord w' r') (a'.1 0) (choicesOf (wide w' r') a'.1) -
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1))) := by
  have := SlabFoam.even_openCircleCount_through hb ht h₀ h₁ hR hexit
    (by rw [colouringPoints, colouringPoints, heq]; exact forall₂_isJoined_map hρ)
  simpa only [eventRefs_colouringPoints, eventGauge_colouringPoints] using this

include hb ht h₀ h₁ hR hexit in
/-- **A pair is born.** -/
theorem even_circles_birth {b : Bool} {x z : Fin w'.length × Bool}
    (heq : ∃ P Q, colouringEvents w N r a i j = P ++ Q ∧
      colouringEvents w' N r' a' i j = mapEvents ρ P ++ [(b, x), (!b, z)] ++ mapEvents ρ Q)
    (hρ : ∀ e ∈ colouringEvents w N r a i j,
      Relation.EqvGen R (eventPoint w e.2, 0) (eventPoint w' (ρ e.2), 1))
    (hpair : Relation.EqvGen R (eventPoint w' x, 1) (eventPoint w' z, 1)) :
    Even ((y.openCircleCount i j (levelRefs w N r a i j) (levelRefs w' N r' a' i j) : ℤ) +
      (levelRefs w N r a i j).card +
      (choiceGauge i j (labelledWord w' r') (a'.1 0) (choicesOf (wide w' r') a'.1) -
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1)) +
      if b then 0 else 1) := by
  obtain ⟨P, Q, h, h'⟩ := heq
  rw [h] at hρ
  have := SlabFoam.even_openCircleCount_birth hb ht h₀ h₁ hR hexit
    (b' := b) (x₁ := eventPoint w' x) (y₁ := eventPoint w' z)
    (A' := (mapEvents ρ P).map fun e => (e.1, eventPoint w' e.2))
    (B' := (mapEvents ρ Q).map fun e => (e.1, eventPoint w' e.2))
    (by simp [colouringPoints, h'])
    (by
      rw [colouringPoints, h, List.map_append]
      exact List.rel_append (forall₂_isJoined_map fun e he => hρ e (List.mem_append_left _ he))
        (forall₂_isJoined_map fun e he => hρ e (List.mem_append_right _ he)))
    hpair
  simpa only [eventRefs_colouringPoints, eventGauge_colouringPoints] using this

include hb ht h₀ h₁ hR hexit in
/-- **A pair dies.** -/
theorem even_circles_death {ρ : Fin w'.length × Bool → Fin w.length × Bool} {b : Bool}
    {x z : Fin w.length × Bool}
    (heq : ∃ P Q, colouringEvents w' N r' a' i j = P ++ Q ∧
      colouringEvents w N r a i j = mapEvents ρ P ++ [(b, x), (!b, z)] ++ mapEvents ρ Q)
    (hρ : ∀ e ∈ colouringEvents w' N r' a' i j,
      Relation.EqvGen R (eventPoint w (ρ e.2), 0) (eventPoint w' e.2, 1))
    (hpair : Relation.EqvGen R (eventPoint w x, 0) (eventPoint w z, 0)) :
    Even ((y.openCircleCount i j (levelRefs w N r a i j) (levelRefs w' N r' a' i j) : ℤ) +
      (levelRefs w N r a i j).card +
      (choiceGauge i j (labelledWord w' r') (a'.1 0) (choicesOf (wide w' r') a'.1) -
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1)) +
      (1 + if b then 0 else 1)) := by
  obtain ⟨P, Q, h, h'⟩ := heq
  rw [h] at hρ
  have join : ∀ {l : List (Bool × Fin w'.length × Bool)}, (∀ e ∈ l, e ∈ P ++ Q) →
      List.Forall₂ (SlabFoam.IsJoined R) ((mapEvents ρ l).map fun e => (e.1, eventPoint w e.2))
        (l.map fun e => (e.1, eventPoint w' e.2)) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons e l ih =>
      exact .cons ⟨rfl, hρ e (hl e (List.mem_cons_self ..))⟩
        (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have := SlabFoam.even_openCircleCount_death hb ht h₀ h₁ hR hexit
    (b := b) (x₀ := eventPoint w x) (y₀ := eventPoint w z)
    (A := (mapEvents ρ P).map fun e => (e.1, eventPoint w e.2))
    (B := (mapEvents ρ Q).map fun e => (e.1, eventPoint w e.2))
    (by simp [colouringPoints, h'])
    (by
      rw [colouringPoints, h, List.map_append]
      exact List.rel_append (join fun e he => List.mem_append_left _ he)
        (join fun e he => List.mem_append_right _ he))
    hpair
  simpa only [eventRefs_colouringPoints, eventGauge_colouringPoints] using this

end BraidDrawing

end GlFoam
