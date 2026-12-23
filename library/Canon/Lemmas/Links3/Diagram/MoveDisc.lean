/-
The disc of a Reidemeister move contains no whole component of the diagram.
-/
import Canon.Lemmas.Diagram.MoveCrossings
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The disc of a Reidemeister move

A Reidemeister move changes a plane diagram inside a closed round disc.  No component of the diagram
lies in the disc: what the disc contains is one, two or three disjoint arcs of the circles, each of
them shorter than a full turn.

## Main results

* `Published3.MoveDisc.exists_notMem_closedBall_of_addsKink`,
  `Published3.MoveDisc.exists_notMem_closedBall_of_addsBigon` and
  `Published3.MoveDisc.exists_notMem_closedBall_of_slidesTriangle`: the three moves.
* `Published3.MoveDisc.exists_notMem_closedBall`: any Reidemeister move in the disc.
-/

open Diagram Diagram.PlaneDiagram Filter Set Topology

namespace Published3.MoveDisc

variable {n : ℕ}

/-- The parameters of a closed arc of a circle, and their translates by full turns, form a closed
set. -/
theorem isClosed_onArc (i l : Fin n) (a b : ℝ) : IsClosed {u | OnArc i a b l u} := by
  by_cases h : l = i
  · have h1 : {u | OnArc i a b l u} = ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹'
        (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc a b) := by
      ext u
      constructor
      · rintro ⟨-, k, hk⟩
        refine ⟨_, hk, ?_⟩
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        exact ⟨k, by rw [zsmul_eq_mul]; ring⟩
      · rintro ⟨v, hv, e⟩
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at e
        obtain ⟨k, hk⟩ := e
        rw [zsmul_eq_mul] at hk
        exact ⟨h, k, by rwa [hk, add_sub_cancel]⟩
    rw [h1]
    exact (isCompact_Icc.image (AddCircle.continuous_mk' _)).isClosed.preimage
      (AddCircle.continuous_mk' _)
  · convert isClosed_empty
    exact eq_empty_of_forall_notMem fun u hu => h hu.1

/-- An arc that is shorter than a full turn, and a closed set that does not contain its first point,
do not cover the circle. -/
theorem exists_not_onArc {i : Fin n} {a b : ℝ} (hab : b < a + 2 * Real.pi) {F : Set ℝ}
    (hF : IsClosed F) (ha : a ∉ F) : ∃ u, ¬ OnArc i a b i u ∧ u ∉ F := by
  have h1 : ∀ᶠ u in 𝓝[<] a, u ∉ F := nhdsWithin_le_nhds (hF.isOpen_compl.mem_nhds ha)
  have h2 : ∀ᶠ u in 𝓝[<] a, u ∈ Ioo (b - 2 * Real.pi) a := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨u, hu, hu1, hu2⟩ := (h1.and h2).exists
  refine ⟨u, fun ⟨_, k, hk1, hk2⟩ => ?_, hu⟩
  have h3 : 0 < k := by
    by_contra h
    have h4 : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    nlinarith [Real.pi_pos]
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h3
  nlinarith [Real.pi_pos]

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- No component of a diagram lies in the disc of a first Reidemeister move. -/
theorem exists_notMem_closedBall_of_addsKink {i : Fin n} {a b s t : ℝ}
    (h : AddsKink D D' c r i a b s t) (l : Fin n) :
    ∃ u, D l u ∉ Metric.closedBall c r ∧ D' l u ∉ Metric.closedBall c r := by
  simp only [h.1.2.1.1, h.1.2.2.1, and_self]
  by_cases hl : l = i
  · subst hl
    obtain ⟨u, hu, -⟩ := exists_not_onArc h.lt_add_two_pi isClosed_empty (notMem_empty a)
    exact ⟨u, hu⟩
  · exact ⟨0, fun h' => hl h'.1⟩

/-- No component of a diagram lies in the disc of a second Reidemeister move. -/
theorem exists_notMem_closedBall_of_addsBigon {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) (l : Fin n) :
    ∃ u, D l u ∉ Metric.closedBall c r ∧ D' l u ∉ Metric.closedBall c r := by
  simp only [h.1.2.1.1, h.1.2.2.1, and_self, not_or]
  by_cases hi : l = i
  · subst hi
    refine exists_not_onArc h.lt_add_two_pi (isClosed_onArc j l a' b') fun ha => ?_
    obtain ⟨v, hv, hs⟩ := OnArc.exists_sameParam ha
    exact h.not_sameParam ⟨le_rfl, h.fst_mem_arcMeet.1.1.trans h.fst_mem_arcMeet.1.2⟩ hv hs
  by_cases hj : l = j
  · subst hj
    obtain ⟨u, hu, -⟩ := exists_not_onArc h.lt_add_two_pi' isClosed_empty (notMem_empty a')
    exact ⟨u, fun h' => hi h'.1, hu⟩
  · exact ⟨0, fun h' => hi h'.1, fun h' => hj h'.1⟩

/-- No component of a diagram lies in the disc of a third Reidemeister move. -/
theorem exists_notMem_closedBall_of_slidesTriangle {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') (l : Fin n) :
    ∃ u, D l u ∉ Metric.closedBall c r ∧ D' l u ∉ Metric.closedBall c r := by
  simp only [h.changedInDisc.2.1.1, h.changedInDisc.2.2.1, and_self, not_or]
  have hx := h.2.1.mem_top_middle
  have hy := h.2.1.mem_top_bottom
  have hz := h.2.1.mem_middle_bottom
  by_cases hi : l = i
  · subst hi
    have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.1.trans hx.1.2⟩
    obtain ⟨u, hu, hu'⟩ := exists_not_onArc h.top_lt_add_two_pi
      ((isClosed_onArc j l a' b').union (isClosed_onArc k l a'' b'')) <| by
        rintro (h' | h') <;> obtain ⟨v, hv, hs⟩ := OnArc.exists_sameParam h'
        · have hm : (a, v) ∈ D.arcMeet l a b j a' b' := ⟨ha, hv, D.apply_eq_of_sameParam hs⟩
          rw [h.2.1.2.2.2.2.1, mem_singleton_iff] at hm
          exact h.not_sameParam_top_middle (hm ▸ hs)
        · have hm : (a, v) ∈ D.arcMeet l a b k a'' b'' := ⟨ha, hv, D.apply_eq_of_sameParam hs⟩
          rw [h.2.1.2.2.2.2.2.1, mem_singleton_iff] at hm
          exact h.not_sameParam_top_bottom (hm ▸ hs)
    exact ⟨u, hu, fun h' => hu' (.inl h'), fun h' => hu' (.inr h')⟩
  by_cases hj : l = j
  · subst hj
    have ha : a' ∈ Icc a' b' := ⟨le_rfl, hz.1.1.trans hz.1.2⟩
    obtain ⟨u, hu, hu'⟩ := exists_not_onArc h.middle_lt_add_two_pi
      (isClosed_onArc k l a'' b'') fun h' => by
        obtain ⟨v, hv, hs⟩ := OnArc.exists_sameParam h'
        have hm : (a', v) ∈ D.arcMeet l a' b' k a'' b'' := ⟨ha, hv, D.apply_eq_of_sameParam hs⟩
        rw [h.2.1.2.2.2.2.2.2.1, mem_singleton_iff] at hm
        exact h.not_sameParam_middle_bottom (hm ▸ hs)
    exact ⟨u, fun h' => hi h'.1, hu, hu'⟩
  by_cases hk : l = k
  · subst hk
    obtain ⟨u, hu, -⟩ := exists_not_onArc
      (lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1.2.2.2.1) isClosed_empty (notMem_empty a'')
    exact ⟨u, fun h' => hi h'.1, fun h' => hj h'.1, hu⟩
  · exact ⟨0, fun h' => hi h'.1, fun h' => hj h'.1, fun h' => hk h'.1⟩

/-- **No component of a diagram lies in the disc of a Reidemeister move.**  The move is a first or a
second one that adds or removes crossings, or a third one. -/
theorem exists_notMem_closedBall
    (h : (∃ i a b u v, D.AddsKink D' c r i a b u v ∨ D'.AddsKink D c r i a b u v) ∨
      (∃ i j a b a' b' p q, D.AddsBigon D' c r i j a b a' b' p q ∨
        D'.AddsBigon D c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z') (l : Fin n) :
    ∃ u, D l u ∉ Metric.closedBall c r ∧ D' l u ∉ Metric.closedBall c r := by
  rcases h with ⟨_, _, _, _, _, h | h⟩ | ⟨_, _, _, _, _, _, _, _, h | h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  · exact exists_notMem_closedBall_of_addsKink h l
  · simpa only [and_comm] using exists_notMem_closedBall_of_addsKink h l
  · exact exists_notMem_closedBall_of_addsBigon h l
  · simpa only [and_comm] using exists_notMem_closedBall_of_addsBigon h l
  · exact exists_notMem_closedBall_of_slidesTriangle h l

end Published3.MoveDisc
