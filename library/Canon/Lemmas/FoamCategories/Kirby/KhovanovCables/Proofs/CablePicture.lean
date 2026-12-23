/-
Readings of the words of cables as drawn links.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableReading
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PictureNames
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedCircuits

/-!
# Drawn cables

A framed tangle diagram without ends is read off a plane diagram.  A drawn link along parallels of
the curves of this diagram reads as the word of the cable.

## Main results

* `FoamCat.IsParallelPicture.exists_wordReading`: the reading.
-/

noncomputable section

open Diagram Diagram.Layered Set KhRTwo

namespace FoamCat

variable {r : ℕ}

/-- Every component passes a level. -/
theorem FramedTangle.exists_place {u v : List Bool} (T : FramedTangle r u v) (i : Fin r) :
    ∃ (j s : ℕ) (up : Bool), j ≤ T.layers.length ∧
      (levelWord u T.layers j)[s]? = some (some i, up) := by
  obtain ⟨path, ⟨hne, -, hstrand, -⟩, -⟩ := T.exists_circuit i
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨σ, hσ, hi⟩ := hstrand s hs
  obtain ⟨⟨d, hd, hl⟩, -⟩ := endStrand_level T.isPath hσ
  have hlt : s.1 < T.layers.length := by
    obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
    exact (List.getElem?_eq_some_iff.1 hl).1
  refine ⟨σ.tail.1, σ.tail.2, d, ?_, hi ▸ hd⟩
  rw [hl]
  split_ifs <;> omega

/-- An entry of a list of lists. -/
theorem getElem?_flatten_of_getElem? {α : Type*} {L : List (List α)} {s a : ℕ} {E : List α}
    (hE : L[s]? = some E) (ha : a < E.length) :
    L.flatten[((L.take s).map List.length).sum + a]? = E[a]? := by
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 hE
  have e : L.flatten = (L.take s).flatten ++ (L[s] ++ (L.drop (s + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.drop_eq_getElem_cons hs, ← List.flatten_append,
      List.take_append_drop]
  rw [e, ← List.length_flatten, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left ha]

section

variable {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram}
  {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ}

/-- The parameter of a strand keeps the distance `δ` from those of the crossings. -/
theorem StrandParameters.le_abs_sub (S : StrandParameters T D δ) (hδ : 0 ≤ δ) {j s : ℕ}
    {i i' : Fin r} {up : Bool} (hs : (levelWord [] T.layers j)[s]? = some (some i, up)) {a b : ℝ}
    (hab : D.IsCrossingParam i i' a b) : δ ≤ |S.place (j, s) - a| := by
  rcases S.clear j s i up hs i' a b hab with h | h
  · rw [abs_sub_comm]
    exact (by linarith : δ ≤ a - S.place (j, s)).trans (le_abs_self _)
  · exact (by linarith : δ ≤ S.place (j, s) - a).trans (le_abs_self _)

/-- The crossings of the link are those of two parallels. -/
theorem IsParallelPicture.namesCrossings {G : Fin r → ℕ → Set ℝ}
    (h : IsParallelPicture Z D z ε δ m lev G) (S : StrandParameters T D δ) :
    NamesCrossings T m (meetingAt S Z m lev) := by
  refine ⟨fun c => ?_, fun j a b c hc => ?_⟩
  · simp only [h.meetingAt_eq_some_iff S]
    exact h.existsUnique_isMeeting S c
  · obtain ⟨p, q, y, y', o, i, i', θ, θ', hl, hy, hy', ha, hb, -⟩ :=
      (h.meetingAt_eq_some_iff S).1 hc
    exact ⟨p, y, y', o, q, hl, by rwa [hy], by rwa [hy']⟩

variable [Nonempty (CodeArc Z.diagram)] {w : List (TangleStrand r)} {θ : ℕ → ℝ} {s : ℕ} {i : Fin r}
  {up : Bool} (hs : w[s]? = some (some i, up))
include hs

/-- The arcs on the parallels of a strand. -/
theorem getElem?_levelArcs : (levelArcs Z D z m lev w θ)[s]? =
    some ((List.range (m i)).map fun a =>
      parallelArc Z D z lev i (θ s) (laneIndex (m i) up a)) := by
  simp only [levelArcs, lineArcs, List.getElem?_mapIdx, hs]
  rfl

/-- The arc on a parallel of a strand. -/
theorem getElem?_flatten_levelArcs {a : ℕ} (ha : a < m i) :
    (levelArcs Z D z m lev w θ).flatten[((w.take s).map fun x => cableBase m x.1).sum +
      laneIndex (m i) up a]? = some (parallelArc Z D z lev i (θ s) a) := by
  have hlen : (w.take s).map (fun x => cableBase m x.1) =
      ((levelArcs Z D z m lev w θ).take s).map List.length := by
    rw [List.map_take, List.map_take]
    exact congrArg (List.take s) map_length_lineArcs.symm
  rw [hlen, getElem?_flatten_of_getElem? (getElem?_levelArcs hs)
    (by simpa using laneIndex_lt up ha), List.getElem?_map,
    List.getElem?_range (laneIndex_lt up ha), Option.map_some,
    laneIndex_laneIndex up ha]

end

namespace IsParallelPicture

variable {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram}
  {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ}
  (h : IsParallelPicture Z D z ε δ m lev fun _ _ => ∅) (S : StrandParameters T D δ)
include h

/-- **The word of a cable reads as a link drawn along parallels.**  At the level `j` the parallel
`a` of the strand number `s` lies on the arc over the parallel at the parameter of this strand. -/
theorem exists_wordReading :
    ∃ R : WordReading (cableWord T.layers (segmentBase T.layers m)) Z.diagram,
      (∀ c, IsMeetingSlot S Z z m lev c (R.slot c)) ∧
      (∀ (j s : ℕ) (i : Fin r) (up : Bool) (a : ℕ), j ≤ T.layers.length →
        (levelWord [] T.layers j)[s]? = some (some i, up) → a < m i → ∀ q,
          R.LiesOn (cableLevel T.layers (segmentBase T.layers m) j,
              (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum +
                laneIndex (m i) up a) q ↔
            IsOver Z q (planePoint (ribbonPoint D z i (lev i a) (S.place (j, s))))) ∧
      ∀ (j a b : ℕ) (c : Fin Z.diagram.numCrossings) (p q : List (TangleStrand r))
        (y y' : TangleStrand r) (o : Bool),
        T.layers[j]? = some (p, .inr (.inr (.inr (y, y', o))), q) → IsMeeting S Z m lev j a b c →
          R.piece c = cableLevel T.layers (segmentBase T.layers m) j +
            (cableBase m y.1 - 1 - a) * cableBase m y'.1 + b := by
  rcases isEmpty_or_nonempty (CodeArc Z.diagram) with hemp | hne
  · have hc : IsEmpty (Fin Z.diagram.numCrossings) :=
      ⟨fun c => hemp.false (codeArc _ (.inl (c, 0)))⟩
    have hk : IsEmpty (Fin Z.diagram.numFreeCircles) := ⟨fun k => hemp.false (codeArc _ (.inr k))⟩
    have hm : ∀ i, m i = 0 := fun i => by
      by_contra hi
      obtain ⟨κ, u, hu⟩ := mem_iUnion.1 (h.mem i 0 (Nat.pos_of_ne_zero hi) 0 (notMem_empty _))
      exact hemp.false (codeArc _ (pointAt Z κ u))
    rw [cableWord_eq_nil T hm]
    have hplace : ∀ s, ¬IsPlace 0 [] s := fun s hs => by simp [IsPlace, wordAfter] at hs
    exact ⟨⟨fun _ _ => False, fun c => hc.elim c, fun c => hc.elim c, fun c => hc.elim c,
      fun l i o hl => by simp at hl, fun s hs => absurd hs (hplace s),
      fun s _ _ hs => absurd hs (hplace s), fun c => hc.elim c, fun k => hk.elim k,
      fun s t q hs => absurd hs.1 (hplace s), fun s hs => absurd hs (hplace s)⟩,
      fun c => hc.elim c, fun j s i up a _ _ ha => by simp [hm i] at ha, fun _ _ _ c => hc.elim c⟩
  have hδ := h.grid.δ_pos
  have hcov : ∀ P ∈ Z.link.image, ∃ k ∈ {k : Fin r × ℕ | k.2 < m k.1},
      ∃ s ∈ ({lev k.1 k.2} : Set ℝ), ∃ θ, ribbonPoint D z k.1 s θ = P := by
    intro P hP
    obtain ⟨i, a, ha, s, θ, hP, rfl | ⟨-, -, hθ⟩⟩ := h.exists_level P hP
    · exact ⟨(i, a), ha, _, rfl, θ, hP⟩
    · exact absurd hθ.1 (notMem_empty θ)
  obtain ⟨name, h1, h2⟩ := h.exists_name (finite_setOf_lt m) (I := fun k => {lev k.1 k.2})
    (fun k hk => ⟨isCompact_singleton, by
      rintro _ rfl
      exact h.abs_le _ _ hk⟩)
    (fun k hk l hl hne he => disjoint_singleton.2 fun e => hne (Prod.ext he
      (h.eq_of_lev_eq hk (he ▸ hl) (by rw [e, he])))) hcov
  choose slot hslot using h.exists_isMeetingSlot S
  let line : ℕ → List (List (CodeArc Z.diagram)) := fun j =>
    levelArcs Z D z m lev (levelWord [] T.layers j) fun s => S.place (j, s)
  have hbeside : ∀ {i i' : Fin r} {a b θ : ℝ} {c : Bool}, D.IsCrossingParam i i' a b →
      IsBeside D δ i a θ c → ∀ n < m i,
        parallelArc Z D z lev i θ n = parallelArc Z D z lev i (if c then a + δ else a - δ) n :=
    fun {i i' a b θ c} hab hθ n hn => h.parallelArc_eq_of_isBeside hab hθ hn (by
      cases c
      · exact fun _ _ _ _ => notMem_empty _
      · exact fun _ _ => notMem_empty _)
  have hlayer : ∀ j l, T.layers[j]? = some l →
      LayerReads Z.diagram l (line j) (line (j + 1)) (meetingAt S Z m lev j) slot := by
    intro j l hl
    have e1 : levelWord [] T.layers j = l.dom TangleStrand.reverse PEmpty.elim :=
      (levelWord_eq T.isPath).1 j l hl
    have e2 : levelWord [] T.layers (j + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
      simp [levelWord, hl]
    simp only [line, e1, e2]
    refine h.layerReads S hslot hl (fun s i up hs n hn => ?_) (fun s i up hs n hn => ?_)
      (fun i up hp n hn => ?_) (fun i up hp n hn => ?_) fun i up i' up' o hp => ?_
    · rw [S.left j _ _ _ hl s (List.getElem?_eq_some_iff.1 hs).1]
    · rw [S.right j _ _ _ hl s (List.getElem?_eq_some_iff.1 hs).1]
    · obtain ⟨p, e, q⟩ := l
      obtain rfl : e = _ := hp
      rw [S.cap j _ _ _ hl]
    · obtain ⟨p, e, q⟩ := l
      obtain rfl : e = _ := hp
      rw [S.cup j _ _ _ hl]
    · obtain ⟨p, e, q⟩ := l
      obtain rfl : e = _ := hp
      obtain ⟨k, k', hk, hk', hcr, -, -, b1, b2, b3, b4⟩ := S.crossing j _ _ _ _ _ hl
      obtain rfl : i = k := Option.some_injective _ hk
      obtain rfl : i' = k' := Option.some_injective _ hk'
      refine ⟨fun n hn => ⟨?_, ?_⟩, fun n hn => ⟨?_, ?_⟩⟩
      · rw [hbeside hcr b1 n hn]
        cases up <;> simp [upSign]
      · rw [hbeside hcr b2 n hn]
        cases up <;> simp [upSign, sub_eq_add_neg]
      · rw [hbeside hcr.symm b3 n hn]
        cases up' <;> simp [upSign]
      · rw [hbeside hcr.symm b4 n hn]
        cases up' <;> simp [upSign, sub_eq_add_neg]
  have hline : ∀ (j s a : ℕ) (E : List (CodeArc Z.diagram)) (e : CodeArc Z.diagram) (i : Fin r)
      (up : Bool), j ≤ T.layers.length → (levelWord [] T.layers j)[s]? = some (some i, up) →
      (line j)[s]? = some E → E[a]? = some e → name e = (i, laneIndex (m i) up a) := by
    intro j s a E e i up _ hs hE he
    obtain rfl := Option.some_injective _ ((getElem?_levelArcs hs).symm.trans hE)
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 he
    rw [List.length_map, List.length_range] at ha
    rw [List.getElem_map, List.getElem_range]
    exact h2 (i, _) (laneIndex_lt up ha) _ (laneIndex_lt up ha) rfl _ (notMem_empty _)
      fun _ _ _ => S.le_abs_sub hδ.le hs
  have hfree : ∀ k, ∃ j ≤ T.layers.length, codeArc Z.diagram (.inr k) ∈ (line j).flatten := by
    intro k
    obtain ⟨⟨i, a⟩, ha, _, rfl, θ, hP⟩ := hcov (Z.link.curve (Z.drawing.freeCircle k).1 0)
      (mem_iUnion.2 ⟨_, 0, rfl⟩)
    obtain ⟨j, s, up, hj, hs⟩ := T.exists_place i
    have h3 : IsOver Z (.inr k) (planePoint (ribbonPoint D z i (lev i a) (S.place (j, s)))) :=
      isOver_freeCircle (isPreconnected_range
        (contDiff_ribbonPoint (h.contDiff i) (lev i a)).continuous) (by
          rintro _ ⟨u, rfl⟩
          exact h.mem i a ha u (notMem_empty u)) ⟨θ, hP⟩ ⟨_, rfl⟩
    refine ⟨j, hj, List.mem_of_getElem? ((getElem?_flatten_levelArcs hs ha).trans ?_)⟩
    exact congrArg some (arcOver_eq_codeArc h3)
  obtain ⟨R, rfl, hR, hR'⟩ := exists_wordReading_cable T m line (meetingAt S Z m lev) slot name h1
    (fun j _ => map_length_lineArcs) hlayer (h.namesCrossings S) hfree hline
  refine ⟨R, hslot, fun j s i up a hj hs ha q => ?_, fun j a b c p q y y' o hl hc => ?_⟩
  · obtain ⟨p, hp⟩ := exists_isOver (h.mem i a ha (S.place (j, s)) (notMem_empty _))
      (h.isSingle (h.abs_le i a ha) fun _ _ _ => S.le_abs_sub hδ.le hs)
    rw [← codeArc_eq_arcOver_iff hp]
    exact hR j _ _ hj (getElem?_flatten_levelArcs hs ha) q
  · exact hR' j a b c p y y' o q hl ((h.meetingAt_eq_some_iff S).2 hc)

end IsParallelPicture

end FoamCat

end
