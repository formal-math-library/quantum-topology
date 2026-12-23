/-
Readings of the words of cables with a turn as drawn links.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CablePicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FreeStrands
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedArcs
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedNames

/-!
# Drawn cables with a turn

A framed tangle diagram without ends is read off a plane diagram.  A drawn link along parallels of
the curves of this diagram, of which two turn back at a marked point, reads as the word of the cable
with a cap and a cup there.

## Main results

* `FoamCat.IsTurnedPicture.exists_wordReading`: the reading.
-/

noncomputable section

open Diagram Diagram.Layered Set KhRTwo

namespace FoamCat

/-- A list of values of which two neighbouring ones agree. -/
theorem map_range_eq_append {α : Type*} {f f' : ℕ → α} {q n : ℕ} (hq : q + 1 < n)
    (h : f (q + 1) = f q) (h' : ∀ a < n, a ≠ q → a ≠ q + 1 → f a = f' a) :
    (List.range n).map f = (List.range q).map f' ++ [f q, f q] ++
      (List.range (n - q - 2)).map fun a => f' (q + 2 + a) := by
  refine List.ext_getElem (by simp; omega) fun a h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  have ha : a < n := by simpa using h1
  rcases lt_trichotomy a q with h3 | rfl | h3
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using h3)]
    simpa using h' a ha (by omega) (by omega)
  · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  · obtain rfl | h4 : a = q + 1 ∨ q + 2 ≤ a := by omega
    · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simpa using h
    · rw [List.getElem_append_right (by simp; omega)]
      simpa [show q + 2 + (a - (q + 2)) = a by omega] using h' a ha (by omega) (by omega)

namespace IsTurnedPicture

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram}
  {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ} {S : StrandParameters T D δ}
  {i₀ : Fin r} {g : ℕ}

section

variable {P₁ : ℕ × ℕ} (h : IsTurnedPicture Z D z ε δ m lev i₀ g (S.place P₁))
include h

/-- The parameters of the strands are away from crossings. -/
theorem le_abs_turnPlace_sub
    {j s : ℕ} {i i' : Fin r} {c : Bool} (hs : (levelWord [] T.layers j)[s]? = some (some i, c))
    (b : Bool) {a a' : ℝ} (hab : D.IsCrossingParam i i' a a') :
    δ ≤ |turnPlace S P₁ b (j, s) - a| := by
  unfold turnPlace
  have hδ := h.grid.δ_pos
  split_ifs with hc
  · rcases S.clear j s i c hs i' a a' hab with h1 | h1
    · rw [abs_sub_comm]
      exact (by linarith : δ ≤ a - (S.place (j, s) - δ / 2)).trans (le_abs_self _)
    · exact (by linarith : δ ≤ (S.place (j, s) - δ / 2) - a).trans (le_abs_self _)
  · exact S.le_abs_sub hδ.le hs hab

variable (hP₁ : ∀ j a b, D.IsCrossingParam i₀ j a b → ∃ a', IsExit S i₀ a' P₁)
  {up : Bool} (hup : (levelWord [] T.layers P₁.1)[P₁.2]? = some (some i₀, up))
include hP₁ hup

/-- The parameters of the strands are not in the gap. -/
theorem turnPlace_notMem_turnGap {j s : ℕ} {i : Fin r} {c : Bool}
    (hs : (levelWord [] T.layers j)[s]? = some (some i, c)) (b : Bool) (n : ℕ) :
    turnPlace S P₁ b (j, s) ∉ turnGap i₀ g (S.place P₁) δ i n := by
  have hδ := h.δ_lt
  unfold turnPlace
  split_ifs with hc
  · rw [hc.1]
    intro hG
    refine notMem_turnGap (θ := S.place P₁ - δ / 2 + 2 * Real.pi) ⟨by linarith, le_rfl⟩
      (i := i) (n := n) ⟨hG.1, hG.2.1, ?_⟩
    obtain ⟨k, hk⟩ := hG.2.2
    exact ⟨k - 1, by
      push_cast
      rwa [show S.place P₁ - δ / 2 + 2 * Real.pi + (k - 1) * (2 * Real.pi) =
        S.place P₁ - δ / 2 + k * (2 * Real.pi) by ring]⟩
  · intro hG
    obtain rfl := hG.1
    by_cases hex : ∃ j a b, D.IsCrossingParam i j a b
    · obtain ⟨j', a, b', hab⟩ := hex
      obtain ⟨i₁, c, d, -, hcd, h1, h2, -⟩ := h.exists_of_mem_turnGap hP₁ hab hG
      rcases S.clear j s i _ hs _ _ _ hcd with h3 | h3 <;> linarith [h.grid.δ_pos]
    · push Not at hex
      rw [S.place_eq hex (P := (j, s)) hs hup] at hG
      exact notMem_turnGap ⟨le_rfl, by linarith⟩ hG

end

/-- **The word of a cable with a turn reads as a drawn link** whose parallels `g` and `g + 1` of the
component `i₀` turn back at the marked point. -/
theorem exists_wordReading {M : TangleMarking T}
    (h : IsTurnedPicture Z D z ε δ m lev i₀ g (S.place (M.point i₀)))
    (hM : ∀ j a b, D.IsCrossingParam i₀ j a b → ∃ a', IsExit S i₀ a' (M.point i₀)) {up : Bool}
    (hup : (levelWord [] T.layers (M.point i₀).1)[(M.point i₀).2]? = some (some i₀, up)) :
    let μ := segmentBase T.layers m
    let l₀ := cableLevel T.layers μ (M.point i₀).1
    let offset (j s : ℕ) := (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum
    let p₀ := offset (M.point i₀).1 (M.point i₀).2 + if up then g else m i₀ - 2 - g
    ∃ R : WordReading ((cableWord T.layers μ).take l₀ ++ [.cap p₀, .cup p₀] ++
        (cableWord T.layers μ).drop l₀) Z.diagram, (∀ c, IsMeetingSlot S Z z m lev c (R.slot c)) ∧
      (∀ (j s : ℕ) (i : Fin r) (b : Bool) (a : ℕ),
        (levelWord [] T.layers j)[s]? = some (some i, b) → a < m i → ∀ q,
          (j ≤ (M.point i₀).1 →
            (R.LiesOn (cableLevel T.layers μ j, offset j s + laneIndex (m i) b a) q ↔
              IsOver Z q (planePoint (ribbonPoint D z i (lev i a)
                (turnPlace S (M.point i₀) up (j, s)))))) ∧
          ((M.point i₀).1 ≤ j → j ≤ T.layers.length →
            (R.LiesOn (cableLevel T.layers μ j + 2, offset j s + laneIndex (m i) b a) q ↔
              IsOver Z q (planePoint (ribbonPoint D z i (lev i a)
                (turnPlace S (M.point i₀) (!up) (j, s))))))) ∧
      ∀ (j a b : ℕ) (c : Fin Z.diagram.numCrossings) (p q : List (TangleStrand r))
        (y y' : TangleStrand r) (o : Bool),
        T.layers[j]? = some (p, .inr (.inr (.inr (y, y', o))), q) → IsMeeting S Z m lev j a b c →
          R.piece c = cableLevel T.layers μ j + (if j < (M.point i₀).1 then 0 else 2) +
            (cableBase m y.1 - 1 - a) * cableBase m y'.1 + b := by
  have hg := h.lt
  have hne : Nonempty (CodeArc Z.diagram) := by
    obtain ⟨κ, u, -⟩ := mem_iUnion.1 (h.mem i₀ g (by omega) (S.place (M.point i₀))
      (notMem_turnGap ⟨le_rfl, by linarith [h.δ_lt]⟩))
    exact ⟨codeArc _ (pointAt Z κ u)⟩
  obtain ⟨name, h1, h2⟩ := h.exists_name
  choose slot hslot using h.exists_isMeetingSlot S
  set P₁ := M.point i₀ with hP₁
  let arcs : Bool → ℕ → List (List (CodeArc Z.diagram)) := fun b j =>
    levelArcs Z D z m lev (levelWord [] T.layers j) fun s => turnPlace S P₁ b (j, s)
  have hturn : ∀ b, ∃ e, (arcs b P₁.1)[P₁.2]? =
      some ((List.range (if up then g else m i₀ - 2 - g)).map (fun a =>
          parallelArc Z D z lev i₀ (S.place P₁) (laneIndex (m i₀) up a)) ++ [e, e] ++
        (List.range (m i₀ - (if up then g else m i₀ - 2 - g) - 2)).map fun a =>
          parallelArc Z D z lev i₀ (S.place P₁)
            (laneIndex (m i₀) up ((if up then g else m i₀ - 2 - g) + 2 + a))) := by
    intro b
    have hc : IsClear D δ i₀ (S.place P₁ - δ / 2) (S.place P₁) := by
      intro u hu j a a' hab
      rcases S.clear P₁.1 P₁.2 i₀ up hup j a a' hab with h3 | h3
      · rw [abs_sub_comm]
        exact (by linarith [hu.2] : δ ≤ a - u).trans (le_abs_self _)
      · exact (by linarith [hu.1] : δ ≤ u - a).trans (le_abs_self _)
    obtain ⟨h3, h4⟩ := h.parallelArc_turn hc
    have h5 := h3 (!b)
    have e : turnPlace S P₁ b P₁ = if !b then S.place P₁ else S.place P₁ - δ / 2 := by
      cases b <;> simp [turnPlace]
    refine ⟨_, (getElem?_levelArcs hup).trans (congrArg some
      (map_range_eq_append (by split_ifs <;> omega) ?_ fun a ha h6 h7 => ?_))⟩
    · rw [Prod.mk.eta, e]
      cases up
      · simpa [laneIndex, show m i₀ - 1 - (m i₀ - 2 - g) = g + 1 by omega,
          show m i₀ - 1 - (m i₀ - 2 - g + 1) = g by omega] using h5.symm
      · simpa [laneIndex] using h5
    · rw [Prod.mk.eta, e]
      cases b
      · rfl
      · refine h4 _ (laneIndex_lt up ha) (fun h8 => ?_) fun h8 => ?_ <;> cases up <;>
          simp [laneIndex] at h6 h7 h8 <;> omega
  have hfree : ∀ k, ∃ j ≤ T.layers.length,
      codeArc Z.diagram (.inr k) ∈ (arcs up j).flatten ++ (arcs (!up) j).flatten := by
    intro k
    have hmem : ∀ (j s : ℕ) (i : Fin r) (c b : Bool) (n : ℕ), n < m i →
        (levelWord [] T.layers j)[s]? = some (some i, c) → IsOver Z (.inr k)
          (planePoint (ribbonPoint D z i (lev i n) (turnPlace S P₁ b (j, s)))) →
        codeArc Z.diagram (.inr k) ∈ (arcs b j).flatten := fun j s i c b n hn hs h3 =>
      List.mem_of_getElem? ((getElem?_flatten_levelArcs hs hn).trans
        (congrArg some (arcOver_eq_codeArc h3)))
    rcases h.isOver_freeCircle k with ⟨i, n, hn, h3⟩ | ⟨b, n, hn, h3⟩
    · obtain ⟨j, s, c, hj, hs⟩ := T.exists_place i
      exact ⟨j, hj, List.mem_append_left _ (hmem j s i c up n hn hs (h3 _))⟩
    · obtain ⟨l, hl⟩ := FramedTangle.exists_layer_of_place hup
      refine ⟨P₁.1, (List.getElem?_eq_some_iff.1 hl).1.le, ?_⟩
      have h4 := hmem P₁.1 P₁.2 i₀ up (!b) n hn hup (by
        rw [Prod.mk.eta]
        convert h3 using 4
        cases b <;> simp [turnPlace])
      by_cases hb : (!b) = up
      · exact List.mem_append_left _ (hb ▸ h4)
      · exact List.mem_append_right _ (Bool.eq_not_of_ne hb ▸ h4)
  have hline : ∀ (j s a : ℕ) (E : List (CodeArc Z.diagram)) (e : CodeArc Z.diagram) (i : Fin r)
      (c : Bool), j ≤ T.layers.length → (levelWord [] T.layers j)[s]? = some (some i, c) →
      ((arcs up j)[s]? = some E ∨ (arcs (!up) j)[s]? = some E) → E[a]? = some e →
      name e = (i, if i = i₀ ∧ laneIndex (m i) c a = g + 1 then g else laneIndex (m i) c a) := by
    intro j s a E e i c _ hs hE he
    obtain ⟨b, hE⟩ : ∃ b, (arcs b j)[s]? = some E := hE.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain rfl := Option.some_injective _ ((getElem?_levelArcs hs).symm.trans hE)
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 he
    rw [List.length_map, List.length_range] at ha
    rw [List.getElem_map, List.getElem_range]
    exact h2 i _ (laneIndex_lt c ha) _ (h.turnPlace_notMem_turnGap hM hup hs b _)
      fun _ _ _ => h.le_abs_turnPlace_sub hs b
  obtain ⟨e, he⟩ := hturn up
  obtain ⟨e', he'⟩ := hturn (!up)
  have key := exists_wordReading_turned T m M i₀ g hg (arcs up) (arcs (!up)) (meetingAt S Z m lev)
    slot name h1 (fun j _ => ⟨map_length_lineArcs, map_length_lineArcs⟩)
    (fun j l hl => h.layerReads hM hup hslot hl)
    (fun j s hjs => by
      have hjs : (j, s) ≠ P₁ := hjs
      simp only [arcs, levelArcs, lineArcs, List.getElem?_mapIdx, turnPlace, hjs, false_and,
        if_false])
    up hup ⟨_, _, e, e', by simp, he, he'⟩ (h.namesCrossings S) hfree hline
  have hlen : ((arcs up P₁.1).take P₁.2).map List.length =
      ((levelWord [] T.layers P₁.1).take P₁.2).map fun x => cableBase m x.1 := by
    rw [List.map_take, List.map_take]
    exact congrArg (List.take P₁.2) map_length_lineArcs
  rw [← hP₁, hlen] at key
  obtain ⟨R, rfl, h3, h4, h5⟩ := key
  have hover : ∀ {j s : ℕ} {i : Fin r} {c : Bool} {a : ℕ} (b : Bool) {q},
      (levelWord [] T.layers j)[s]? = some (some i, c) → a < m i →
      (codeArc Z.diagram q = parallelArc Z D z lev i (turnPlace S P₁ b (j, s)) a ↔
        IsOver Z q (planePoint (ribbonPoint D z i (lev i a) (turnPlace S P₁ b (j, s))))) := by
    intro j s i c a b q hs ha
    obtain ⟨p, hp⟩ := exists_isOver (h.mem i a ha _ (h.turnPlace_notMem_turnGap hM hup hs b a))
      (h.isSingle (h.abs_le i a ha) fun _ _ _ => h.le_abs_turnPlace_sub hs b)
    exact codeArc_eq_arcOver_iff hp
  exact ⟨R, hslot, fun j s i b a hs ha q =>
    ⟨fun hj => (h3 j _ _ hj (getElem?_flatten_levelArcs hs ha) q).trans (hover up hs ha),
      fun hj hj' =>
        (h4 j _ _ hj hj' (getElem?_flatten_levelArcs hs ha) q).trans (hover (!up) hs ha)⟩,
    fun j a b c p q y y' o hl hc => h5 j a b c p y y' o q hl ((h.meetingAt_eq_some_iff S).2 hc)⟩

end IsTurnedPicture

end FoamCat

end
