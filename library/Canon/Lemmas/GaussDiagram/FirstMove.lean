/-
The first Reidemeister move on plane diagrams, read on Gauss diagrams.
-/
import Canon.Lemmas.GaussDiagram.PlaneChange

/-!
# The first Reidemeister move, from plane diagrams to Gauss diagrams  It proves that a kink added to a plane diagram changes each of its
Gauss diagrams by a first Reidemeister move on Gauss diagrams:
`Diagram.PlaneDiagram.AddsKink.isOmega1Move`.
-/

open Set

namespace Diagram

namespace PlaneDiagram

open GaussDiagramB

variable {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **The first Reidemeister move on Gauss diagrams.**  If the plane diagram `D'` is the plane
diagram `D` with a kink added, then every Gauss diagram of `D'` is obtained from every Gauss
diagram of `D` by a first Reidemeister move on Gauss diagrams: it has one more arrow, the arrow of
the crossing of the kink, and the two ends of this arrow are neighbours on their circle. -/
theorem AddsKink.isOmega1Move {i : Fin n} {a b s t : ℝ} (h : AddsKink D D' c r i a b s t)
    {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    VirtualEquiv.IsOmega1Move G G' := by
  obtain ⟨ends', θ', hc', hsort', hθ', harr', hsurj'⟩ := hG'
  simp only [] at harr' hsurj'
  obtain ⟨ι, hsub, hrange⟩ := h.1.exists_isSubdiagram
    (fun p hp hb => h.notMem_crossings_of_mem_closedBall hb hp) hG hc' hsort' hθ' harr' hsurj'
  have hab := h.lt_add_two_pi
  have hmem' : ∀ e : Fin G'.arrows × Bool, ∃ i₁, e ∈ ends' i₁ ∧ ∀ j, e ∈ ends' j → j = i₁ :=
    fun e => exists_unique_list_of_circle_eq G' hc' e
  -- the new crossing
  have hst : D' i s = D' i t := h.apply_eq
  have hs := h.mem_Ioo.1
  have ht := h.mem_Ioo.2
  have hne : ¬ SameParam i i s t := fun hsame =>
    h.lt.ne (eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      hsame)
  -- the over and the under parameter of the new crossing
  obtain ⟨so, su, hso, hsu, hou, hover, hunder, hcases⟩ : ∃ so su : ℝ, so ∈ Ioo a b ∧
      su ∈ Ioo a b ∧ D' i so = D' i su ∧ D'.IsOver i so ∧ ¬ D'.IsOver i su ∧
      ((so = s ∧ su = t) ∨ (so = t ∧ su = s)) := by
    by_cases ho : D'.IsOver i s
    · exact ⟨s, t, hs, ht, hst, ho, (D'.isOver_xor hst hne).1 ho, Or.inl ⟨rfl, rfl⟩⟩
    · have ho' : D'.IsOver i t := not_not.1 fun hu => ho ((D'.isOver_xor hst hne).2 hu)
      exact ⟨t, s, ht, hs, hst.symm, ho', ho, Or.inr ⟨rfl, rfl⟩⟩
  have hcr0 : D' i (circleRep so) = D' i (circleRep su) ∧ D'.IsOver i (circleRep so) ∧
      ¬ D'.IsOver i (circleRep su) := by
    rw [D'.apply_eq_of_sameParam (sameParam_circleRep i so),
      D'.apply_eq_of_sameParam (sameParam_circleRep i su),
      D'.over_iff_of_sameParam (sameParam_circleRep i so),
      D'.over_iff_of_sameParam (sameParam_circleRep i su)]
    exact ⟨hou, hover, hunder⟩
  -- the new arrow
  obtain ⟨a₀, ha₀t, ha₀h, hθt, hθh⟩ := hsurj' i _ i _ (circleRep_mem so).1 (circleRep_mem so).2
    (circleRep_mem su).1 (circleRep_mem su).2 hcr0
  refine ⟨a₀, ι, ?_, ?_, hsub⟩
  · -- the arrows of `G` are the arrows of `G'` other than the new one
    intro x
    obtain ⟨i₁, hi₁, -⟩ := hmem' (x, false)
    rw [hrange x i₁ hi₁]
    constructor
    · intro hnb hxa
      subst hxa
      have hi : i₁ = i := by
        obtain ⟨i₂, -, huniq⟩ := hmem' (x, false)
        rw [huniq i₁ hi₁, huniq i ha₀t]
      subst hi
      apply hnb
      rw [hθt, D'.apply_eq_of_sameParam (sameParam_circleRep i₁ so)]
      exact Metric.ball_subset_closedBall ((h.1.2.2.2 i₁ so).2 (inArc_of_mem hso))
    · intro hxa hb
      have hp : D' i₁ (θ' (x, false)) ∈ D'.crossings :=
        apply_mem_crossings_of_mem_ends hc' harr' hi₁
      rw [h.crossings_eq] at hp
      rcases hp with hp | hp
      · apply hxa
        refine arrow_eq_of_apply_eq hc' hsort' hθ' harr' hi₁ ha₀t ?_
        rw [hθt, D'.apply_eq_of_sameParam (sameParam_circleRep i so), hp]
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact hst
      · exact h.notMem_crossings_of_mem_closedBall hb hp
  · -- the two ends of the new arrow are neighbours: the ends at the parameters `s` and `t`
    obtain ⟨es, et, hes, het, hθs, hθt', hset⟩ : ∃ es et : Fin G'.arrows × Bool,
        es ∈ ends' i ∧ et ∈ ends' i ∧ θ' es = circleRep s ∧ θ' et = circleRep t ∧
          ((es = tail a₀ ∧ et = head a₀) ∨ (es = head a₀ ∧ et = tail a₀)) := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(a₀, false), (a₀, true), ha₀t, ha₀h, hθt, hθh, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(a₀, true), (a₀, false), ha₀h, ha₀t, hθh, hθt, Or.inr ⟨rfl, rfl⟩⟩
    have hnext : G'.next es = et := by
      refine next_eq_of_lift G' hc' hsort' hθ' hes het
        (by rw [hθs]; exact exists_circleRep_eq s) (by rw [hθt']; exact exists_circleRep_eq t)
        h.lt ?_
      rintro e he k ⟨hk1, hk2⟩
      -- a parameter `u` of an arrow end strictly between `s` and `t`
      obtain ⟨u, hu⟩ : ∃ u, u = θ' e + k * (2 * Real.pi) := ⟨_, rfl⟩
      rw [← hu] at hk1 hk2
      have huab : u ∈ Ioo a b := ⟨hs.1.trans hk1, hk2.trans ht.2⟩
      have hsame : SameParam i i (θ' e) u := ⟨rfl, -k, by rw [hu]; push_cast; ring⟩
      -- its image is a crossing of `D'` in the disc, so it is the crossing of the kink
      have hp : D' i u ∈ D'.crossings := by
        rw [← D'.apply_eq_of_sameParam hsame]
        exact apply_mem_crossings_of_mem_ends hc' harr' he
      rw [h.crossings_eq] at hp
      rcases hp with hp | hp
      · rcases D'.sameParam_or_sameParam hst hp hne with h4 | h4
        · exact hk1.ne' (eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self huab)
            (Ioo_subset_Icc_self hs) h4)
        · exact hk2.ne (eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self huab)
            (Ioo_subset_Icc_self ht) h4)
      · exact h.notMem_crossings_of_mem_closedBall
          (Metric.ball_subset_closedBall ((h.1.2.2.2 i u).2 (inArc_of_mem huab))) hp
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hnext
    · exact Or.inr hnext

end PlaneDiagram

end Diagram
