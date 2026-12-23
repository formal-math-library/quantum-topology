import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.MoveErase
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Links.Proofs.Diagram.LabelledDiagram

/-!
# Reidemeister moves of labelled diagrams: the two versions agree

`Diagram.PD.IsTrackedMove` and `Published.LinkDiagram.Labelled.IsReidemeisterMove` both say that two
oriented link diagrams with labelled components differ by one Reidemeister move which carries the
directions and the labels of the strands.  The first names the oriented form of the move and makes
it in one direction, and it looks only at the strands through the crossings that remain.  The second
allows both directions and every form, and it also asks that the two diagrams have the same labels
and that a component without crossings before and after the move keeps its direction.

## Main results

* `Published.Links.TrackedMove.isReidemeisterMove_iff`: two labelled diagrams differ by a
  Reidemeister move exactly when there is a tracked move from one to the other, they have the same
  labels, and the components without crossings in both keep their directions.
* `Published.Links.TrackedMove.exists_isTrackedMove_iff`: the tracked moves of all forms between
  diagrams with the same labels are the moves that add a curl, add a bigon or flip a triangle.
* `Published.Links.TrackedMove.exists_isTrackedMove_not_isReidemeisterMove`: the directions of the
  components without crossings do make a difference.
-/

open Diagram Diagram.PD

namespace Published.Links.TrackedMove

/-- The strands through two crossings can be pulled straight in either order. -/
theorem straightened_pair_comm (D : PD) (c c' : D.Crossing) :
    D.straightened [c, c'] = D.straightened [c', c] := by
  by_cases h : c = c'
  · rw [h]
  have x : ∀ i j : ZMod 4, ((c, i) : D.Dart) ≠ (c', j) := fun i j e => h (congrArg Prod.fst e)
  have y : ∀ (c : D.Crossing) {i j : ZMod 4}, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) :=
    fun c i j hij e => hij (congrArg Prod.snd e)
  have he : Function.Involutive D.edge := D.edge_edge
  have hne := D.edge_ne
  have i1 := detach_involutive he (c', 0) (c', 2)
  have n1 := detach_ne hne (c', 0) (c', 2)
  have i2 := detach_involutive he (c, 0) (c, 2)
  have n2 := detach_ne hne (c, 0) (c, 2)
  have i3 := detach_involutive i2 (c', 0) (c', 2)
  have n3 := detach_ne n2 (c', 0) (c', 2)
  change detach (detach (detach (detach D.edge (c', 0) (c', 2)) (c', 1) (c', 3))
      (c, 0) (c, 2)) (c, 1) (c, 3) =
    detach (detach (detach (detach D.edge (c, 0) (c, 2)) (c, 1) (c, 3)) (c', 0) (c', 2))
      (c', 1) (c', 3)
  rw [detach_detach_comm i1 n1 (y c' (by decide)) (y c (by decide)) (x _ _).symm (x _ _).symm
      (x _ _).symm (x _ _).symm,
    detach_detach_comm he hne (y c' (by decide)) (y c (by decide)) (x _ _).symm (x _ _).symm
      (x _ _).symm (x _ _).symm,
    detach_detach_comm i3 n3 (y c' (by decide)) (y c (by decide)) (x _ _).symm (x _ _).symm
      (x _ _).symm (x _ _).symm,
    detach_detach_comm i2 n2 (y c' (by decide)) (y c (by decide)) (x _ _).symm (x _ _).symm
      (x _ _).symm (x _ _).symm]

/-- The number of strands that close up when the strands through two crossings are pulled straight
does not depend on their order. -/
theorem closedStrands_pair_comm (D : PD) (c c' : D.Crossing) :
    D.closedStrands [c, c'] = D.closedStrands [c', c] := by
  have h1 := D.isStraightening.numCycles_add [c, c']
  have h2 := D.isStraightening.numCycles_add [c', c]
  have key : ∀ (f g : D.Dart → D.Dart) (hf : Function.Involutive f) (hg : Function.Involutive g),
      f = g → Function.Involutive.toPerm f hf = Function.Involutive.toPerm g hg := by
    rintro f _ _ _ rfl
    rfl
  rw [key _ _ _ (D.isStraightening.involutive [c', c]) (straightened_pair_comm D c c')] at h1
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

/-- Two crossings can be erased in either order, with the same relabelling. -/
theorem erasesVia_pair_comm {D D' : PD} (c c' : D'.Crossing) (f : D.Crossing → D'.Crossing)
    (r : D.Crossing → ZMod 4) : D'.ErasesVia [c, c'] D f r ↔ D'.ErasesVia [c', c] D f r := by
  have h : ∀ b, b ∈ [c, c'] ↔ b ∈ [c', c] := fun b => (List.Perm.swap c' c []).mem_iff
  unfold ErasesVia
  simp only [closedStrands_pair_comm D' c c', straightened_pair_comm D' c c', h]

variable {ι : Type*} {X Y : LabelledCode ι}

open LabelledDiagram

/-- A matching of darts carries directions and labels, in the two senses. -/
theorem carries_iff (f : X.code.Crossing → Y.code.Crossing) (r : X.code.Crossing → ZMod 4) :
    (equiv X).Carries (equiv Y) f r ↔ Set.range X.label = Set.range Y.label ∧
      ∀ x i, Y.track (f x, i + r x) = X.track (x, i) :=
  and_congr_right fun _ => ⟨fun h x i => Prod.ext (h.1 x i) (h.2 x i),
    fun h => ⟨fun x i => congrArg Prod.fst (h x i), fun x i => congrArg Prod.snd (h x i)⟩⟩

/-- Crossings of a labelled diagram are erased, in the two senses. -/
theorem erasesTo_iff (cs : List Y.code.Crossing) :
    (equiv Y).ErasesTo cs (equiv X) ↔ Set.range X.label = Set.range Y.label ∧
      ErasesCarryingTo Y.code cs X.code Y.track X.track := by
  constructor
  · rintro ⟨f, r, h, h'⟩
    exact ⟨h'.1, f, r, h, ((carries_iff f r).1 h').2⟩
  · rintro ⟨h₀, f, r, h, h'⟩
    exact ⟨f, r, h, (carries_iff f r).2 ⟨h₀, h'⟩⟩

/-- Two crossings are erased in either order, values being carried along. -/
theorem erasesCarryingTo_pair_comm {α : Type*} {D D' : PD} {t : D.Dart → α} {t' : D'.Dart → α}
    (c c' : D'.Crossing) :
    ErasesCarryingTo D' [c, c'] D t' t ↔ ErasesCarryingTo D' [c', c] D t' t := by
  unfold ErasesCarryingTo
  simp only [erasesVia_pair_comm c c']

/-- A curl is added to a labelled diagram, in the two senses. -/
theorem addsCurl_iff :
    (equiv X).AddsCurl (equiv Y) ↔ Set.range X.label = Set.range Y.label ∧
      ∃ p, IsTrackedMove (.inl p) X Y := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨h₀, h⟩ := (erasesTo_iff _).1 h
    exact ⟨h₀, (_, _), d, hd, rfl, rfl, h⟩
  · rintro ⟨h₀, _, d, hd, -, -, h⟩
    exact ⟨d, hd, (erasesTo_iff _).2 ⟨h₀, h⟩⟩

/-- One strand of a labelled diagram is pushed over another, in the two senses. -/
theorem addsBigon_iff :
    (equiv X).AddsBigon (equiv Y) ↔ Set.range X.label = Set.range Y.label ∧
      ∃ p, IsTrackedMove (.inr (.inl p)) X Y := by
  constructor
  · rintro ⟨a, b, hab, h₁, h₂, ho, h⟩
    obtain ⟨h₀, h⟩ := (erasesTo_iff _).1 h
    refine ⟨h₀, ?_⟩
    have key : ∀ a b : Y.code.Dart, a.1 ≠ b.1 → Y.code.edge (Y.code.rot a) = b →
        Y.code.edge (Y.code.rot b) = a → Y.code.isOver a = true → Y.code.isOver b = false →
        ErasesCarryingTo Y.code [a.1, b.1] X.code Y.track X.track →
        ∃ p, IsTrackedMove (.inr (.inl p)) X Y := fun a b hab h₁ h₂ ha hb h =>
      ⟨(decide (Y.orient.out a ≠ Y.orient.out b),
        decide (Y.code.sign Y.orient (if Y.orient.out a then a.1 else b.1) = 1)),
        a, b, hab, h₁, h₂, ha, hb, decide_eq_true_iff, decide_eq_true_iff, h⟩
    cases ha : Y.code.isOver a
    · refine key b a hab.symm h₂ h₁ ?_ ha ((erasesCarryingTo_pair_comm _ _).1 h)
      cases hb : Y.code.isOver b
      · exact absurd (ha.trans hb.symm) ho
      · rfl
    · refine key a b hab h₁ h₂ ha ?_ h
      cases hb : Y.code.isOver b
      · rfl
      · exact absurd (ha.trans hb.symm) ho
  · rintro ⟨h₀, _, a, b, hab, h₁, h₂, ha, hb, -, -, h⟩
    exact ⟨a, b, hab, h₁, h₂, fun h' => by simp [ha, hb] at h', (erasesTo_iff _).2 ⟨h₀, h⟩⟩

/-- The labelled diagram `Y` is `X` with a triangular face flipped, in the two senses. -/
theorem exists_flipEdge_iff {a b c : X.code.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : X.code.edge (X.code.rot a) = b) (h₂ : X.code.edge (X.code.rot b) = c)
    (h₃ : X.code.edge (X.code.rot c) = a) :
    (X.code.loops = Y.code.loops ∧ ∃ (e : X.code.Crossing ≃ Y.code.Crossing)
      (r : X.code.Crossing → ZMod 4),
      (∀ x i, Y.code.edge (e x, i + r x) = (e (X.code.flipEdge a b c (x, i)).1,
        (X.code.flipEdge a b c (x, i)).2 + r (X.code.flipEdge a b c (x, i)).1)) ∧
      (∀ x i, Y.code.isOver (e x, i + r x) = X.code.isOver (x, i)) ∧
      (equiv X).Carries (equiv Y) e r) ↔
    Set.range X.label = Set.range Y.label ∧
      IsoCarryingTo (X.code.flipTriangle a b c) Y.code X.track Y.track := by
  have he := flipTriangle_edge (D := X.code) hab hbc hac h₁ h₂ h₃
  constructor
  · rintro ⟨hl, e, r, h, ho, hc⟩
    obtain ⟨h₀, hc⟩ := (carries_iff _ _).1 hc
    refine ⟨h₀, hl, e, r, fun x i => ?_, ho, hc⟩
    rw [he]
    exact h x i
  · rintro ⟨h₀, hl, e, r, h, ho, hc⟩
    refine ⟨hl, e, r, fun x i => ?_, ho, (carries_iff _ _).2 ⟨h₀, hc⟩⟩
    have h' := h x i
    rw [he] at h'
    exact h'

/-- A strand of a labelled diagram is moved across a crossing, in the two senses. -/
theorem flipsTriangle_iff :
    (equiv X).FlipsTriangle (equiv Y) ↔ Set.range X.label = Set.range Y.label ∧
      ∃ p, IsTrackedMove (.inr (.inr p)) X Y := by
  constructor
  · rintro ⟨hl, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, h⟩
    obtain ⟨h₀, h⟩ := (exists_flipEdge_iff hab hbc hac h₁ h₂ h₃).1 ⟨hl, h⟩
    refine ⟨h₀, ?_⟩
    change ¬ (X.code.isOver a = X.code.isOver b ∧ X.code.isOver b = X.code.isOver c) at ho
    have hcongr : ∀ ρ ρ' : Equiv.Perm X.code.Dart, ρ = ρ' →
        IsoCarryingTo (X.code.conjEdge ρ) Y.code X.track Y.track →
        IsoCarryingTo (X.code.conjEdge ρ') Y.code X.track Y.track := by
      rintro ρ _ rfl h
      exact h
    have key : ∀ a' b' c' : X.code.Dart, a'.1 ≠ b'.1 → b'.1 ≠ c'.1 → a'.1 ≠ c'.1 →
        X.code.edge (X.code.rot a') = b' → X.code.edge (X.code.rot b') = c' →
        X.code.edge (X.code.rot c') = a' → X.code.isOver a' = true → X.code.isOver c' = false →
        X.code.trianglePerm a' b' c' = X.code.trianglePerm a b c →
        ∃ p, IsTrackedMove (.inr (.inr p)) X Y := by
      intro a' b' c' hab hbc hac h₁ h₂ h₃ ha hc hp
      refine ⟨(decide (X.code.sign X.orient (if X.code.isOver b' then a'.1 else c'.1) = 1),
        decide (X.code.sign X.orient (if X.code.isOver b' then c'.1 else a'.1) = 1),
        decide (X.code.sign X.orient b'.1 = 1)), a', b', c', hab, hbc, hac, h₁, h₂, h₃, ha, hc,
        decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, ?_⟩
      exact hcongr _ _ hp.symm h
    have e₁ := X.code.trianglePerm_rotate hab hbc hac
    have e₂ := X.code.trianglePerm_rotate hbc hac.symm hab.symm
    cases ha : X.code.isOver a <;> cases hb : X.code.isOver b <;> cases hc : X.code.isOver c <;>
      simp only [ha, hb, hc, and_self, not_true_eq_false, reduceCtorEq, and_false, false_and,
        not_false_eq_true] at ho
    · exact key c a b hac.symm hab hbc.symm h₃ h₁ h₂ hc hb (e₂.trans e₁)
    · exact key b c a hbc hac.symm hab.symm h₂ h₃ h₁ hb ha e₁
    · exact key b c a hbc hac.symm hab.symm h₂ h₃ h₁ hb ha e₁
    · exact key a b c hab hbc hac h₁ h₂ h₃ ha hc rfl
    · exact key c a b hac.symm hab hbc.symm h₃ h₁ h₂ hc hb (e₂.trans e₁)
    · exact key a b c hab hbc hac h₁ h₂ h₃ ha hc rfl
  · rintro ⟨h₀, _, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, -, -, -, h⟩
    obtain ⟨hl, h⟩ := (exists_flipEdge_iff hab hbc hac h₁ h₂ h₃).2 ⟨h₀, h⟩
    exact ⟨hl, a, b, c, hab, hbc, hac, h₁, h₂, h₃,
      fun h' => by simp [ha, hc] at h', h⟩

/-- The tracked moves between diagrams with the same labels are the moves that add a curl, push one
strand over another, or move a strand across a crossing, carrying directions and labels. -/
theorem exists_isTrackedMove_iff :
    (Set.range X.label = Set.range Y.label ∧ ∃ τ, IsTrackedMove τ X Y) ↔
      (equiv X).AddsCurl (equiv Y) ∨ (equiv X).AddsBigon (equiv Y) ∨
        (equiv X).FlipsTriangle (equiv Y) := by
  rw [addsCurl_iff, addsBigon_iff, flipsTriangle_iff, ← and_or_left, ← and_or_left, Sum.exists,
    Sum.exists]

/-- **The two notions of a Reidemeister move of labelled diagrams agree**: two labelled diagrams
satisfy `Published.LinkDiagram.Labelled.IsReidemeisterMove` exactly when one is obtained from the
other by a tracked move, `Diagram.PD.IsTrackedMove`, of some form, they have the same labels, and
every component that has no crossings in either of them has the same direction in both. -/
theorem isReidemeisterMove_iff :
    (equiv X).IsReidemeisterMove (equiv Y) ↔
      (∃ τ, IsTrackedMove τ X Y ∨ IsTrackedMove τ Y X) ∧
        Set.range X.label = Set.range Y.label ∧
        ∀ k l, X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l) →
          X.orient.loopDir k = Y.orient.loopDir l := by
  rw [← and_assoc, exists_or, and_comm (b := Set.range _ = _), and_or_left]
  refine and_congr_left fun _ => ?_
  rw [or_or_or_comm (a := LinkDiagram.Labelled.AddsBigon _ _), or_or_or_comm,
    ← exists_isTrackedMove_iff, ← exists_isTrackedMove_iff, eq_comm (a := Set.range Y.label)]

/-- Two circles without crossings, labelled by `0` and `1`. -/
def twoCircles : LabelledCode (Fin 2) where
  code := Example.unlink 2
  orient := Example.unlinkOrientation 2 fun _ => true
  label x := Sum.elim (fun _ => 0) id x
  label_injective := by decide

/-- A circle with a curl, labelled by `0`, and a circle without crossings, labelled by `1`, whose
direction is not that of the circle `1` of `twoCircles`. -/
def curlAndCircle : LabelledCode (Fin 2) where
  code := { Example.kink with loops := 1 }
  orient := { Example.kinkOrientation with loopDir := fun _ => false }
  label x := Sum.elim (fun _ => 0) (fun _ => 1) x
  label_injective := by decide

/-- A tracked move between diagrams with the same labels may change the direction of a component
without crossings, and then it is not a Reidemeister move of the labelled diagrams. -/
theorem exists_isTrackedMove_not_isReidemeisterMove :
    (∃ τ, IsTrackedMove τ twoCircles curlAndCircle) ∧
      Set.range twoCircles.label = Set.range curlAndCircle.label ∧
      ¬ (equiv twoCircles).IsReidemeisterMove (equiv curlAndCircle) := by
  refine ⟨⟨.inl (_, _), ((0 : Fin 1), 0), by decide, rfl, rfl, fun x => x.elim0, fun x => x.elim0,
    by decide, fun x => x.elim0⟩, ?_, fun h => ?_⟩
  · have h₁ : Function.Surjective twoCircles.label := by decide
    have h₂ : Function.Surjective curlAndCircle.label := by decide
    rw [h₁.range_eq, h₂.range_eq]
  · exact absurd (h.2 (1 : Fin 2) (0 : Fin 1) rfl) (by decide)

end Published.Links.TrackedMove
