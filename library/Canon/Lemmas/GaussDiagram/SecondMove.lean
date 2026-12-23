/-
The second Reidemeister move on plane diagrams, read on Gauss diagrams.
-/
import Canon.Lemmas.GaussDiagram.PlaneChange
import Canon.Lemmas.Diagram.BigonSigns

/-!
# The second Reidemeister move, from plane diagrams to Gauss diagrams  It proves that a strand pushed over another strand of a plane diagram
changes each of its Gauss diagrams by a second Reidemeister move on Gauss diagrams:
`Diagram.PlaneDiagram.AddsBigon.isOmega2Move`.
-/

open Set

namespace Diagram

namespace PlaneDiagram

open GaussDiagramB

variable {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **The second Reidemeister move on Gauss diagrams.**  If the plane diagram `D'` is the plane
diagram `D` with one strand pushed over another, then every Gauss diagram of `D'` is obtained from
every Gauss diagram of `D` by a second Reidemeister move on Gauss diagrams: it has two more
arrows, the arrows of the two new crossings; they have opposite signs, their tails are neighbours
on the circle of the upper strand and their heads are neighbours on the circle of the lower
strand. -/
theorem AddsBigon.isOmega2Move {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) {G G' : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    VirtualEquiv.IsOmega2Move G G' := by
  obtain ⟨ends', θ', hc', hsort', hθ', harr', hsurj'⟩ := hG'
  simp only [] at harr' hsurj'
  obtain ⟨ι, hsub, hrange⟩ := h.1.exists_isSubdiagram
    (fun p hp hb => h.notMem_crossings_of_mem_closedBall hb hp) hG hc' hsort' hθ' harr' hsurj'
  have hmem' : ∀ e : Fin G'.arrows × Bool, ∃ i₁, e ∈ ends' i₁ ∧ ∀ j, e ∈ ends' j → j = i₁ :=
    fun e => exists_unique_list_of_circle_eq G' hc' e
  -- the two new crossings
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hpI := h.mem_Ioo hp
  have hqI := h.mem_Ioo hq
  have hcr : ∀ x : ℝ × ℝ, D' i x.1 = D' j x.2 → D'.IsOver i x.1 → ¬ D'.IsOver j x.2 →
      D' i (circleRep x.1) = D' j (circleRep x.2) ∧ D'.IsOver i (circleRep x.1) ∧
        ¬ D'.IsOver j (circleRep x.2) := by
    intro x h1 h2 h3
    rw [D'.apply_eq_of_sameParam (sameParam_circleRep i x.1),
      D'.apply_eq_of_sameParam (sameParam_circleRep j x.2),
      D'.over_iff_of_sameParam (sameParam_circleRep i x.1),
      D'.over_iff_of_sameParam (sameParam_circleRep j x.2)]
    exact ⟨h1, h2, h3⟩
  -- the two new arrows
  obtain ⟨a₁, ha₁t, ha₁h, hθ₁t, hθ₁h⟩ := hsurj' i _ j _ (circleRep_mem p.1).1
    (circleRep_mem p.1).2 (circleRep_mem p.2).1 (circleRep_mem p.2).2
    (hcr p hp.2.2 h.2.2.2.2.2.2.2.2.1 h.not_isOver_snd.1)
  obtain ⟨a₂, ha₂t, ha₂h, hθ₂t, hθ₂h⟩ := hsurj' i _ j _ (circleRep_mem q.1).1
    (circleRep_mem q.1).2 (circleRep_mem q.2).1 (circleRep_mem q.2).2
    (hcr q hq.2.2 h.2.2.2.2.2.2.2.2.2 h.not_isOver_snd.2)
  have hD₁ : D' i (θ' (a₁, false)) = D' i p.1 := by
    rw [hθ₁t, D'.apply_eq_of_sameParam (sameParam_circleRep i p.1)]
  have hD₂ : D' i (θ' (a₂, false)) = D' i q.1 := by
    rw [hθ₂t, D'.apply_eq_of_sameParam (sameParam_circleRep i q.1)]
  have hne : a₁ ≠ a₂ := by
    rintro rfl
    exact h.apply_ne (hD₁.symm.trans hD₂)
  have hk₁t : ∃ k : ℤ, θ' (a₁, false) = p.1 + k * (2 * Real.pi) := by
    rw [hθ₁t]
    exact exists_circleRep_eq p.1
  have hk₁h : ∃ k : ℤ, θ' (a₁, true) = p.2 + k * (2 * Real.pi) := by
    rw [hθ₁h]
    exact exists_circleRep_eq p.2
  have hk₂t : ∃ k : ℤ, θ' (a₂, false) = q.1 + k * (2 * Real.pi) := by
    rw [hθ₂t]
    exact exists_circleRep_eq q.1
  have hk₂h : ∃ k : ℤ, θ' (a₂, true) = q.2 + k * (2 * Real.pi) := by
    rw [hθ₂h]
    exact exists_circleRep_eq q.2
  -- every parameter of an arrow end of `G'` is a parameter of a crossing of `D'`
  have hcross : ∀ {l : Fin n} {e : Fin G'.arrows × Bool} {u : ℝ}, e ∈ ends' l →
      (∃ k : ℤ, u = θ' e + k * (2 * Real.pi)) → D' l u ∈ D'.crossings := by
    rintro l e u he ⟨k, hk⟩
    have hsame : SameParam l l (θ' e) u := ⟨rfl, -k, by rw [hk]; push_cast; ring⟩
    rw [← D'.apply_eq_of_sameParam hsame]
    exact apply_mem_crossings_of_mem_ends hc' harr' he
  refine ⟨a₁, a₂, ι, hne, ?_, ?_, ?_, ?_, hsub⟩
  · -- the arrows of `G` are the arrows of `G'` other than the two new ones
    intro x
    obtain ⟨i₁, hi₁, huniq⟩ := hmem' (x, false)
    rw [hrange x i₁ hi₁]
    constructor
    · intro hnb
      constructor
      · rintro rfl
        obtain rfl : i = i₁ := huniq i ha₁t
        apply hnb
        rw [hD₁]
        exact Metric.ball_subset_closedBall (h.apply_mem_ball hp)
      · rintro rfl
        obtain rfl : i = i₁ := huniq i ha₂t
        apply hnb
        rw [hD₂]
        exact Metric.ball_subset_closedBall (h.apply_mem_ball hq)
    · rintro ⟨hx1, hx2⟩ hb
      have hpc : D' i₁ (θ' (x, false)) ∈ D'.crossings :=
        apply_mem_crossings_of_mem_ends hc' harr' hi₁
      rw [h.crossings_eq] at hpc
      rcases hpc with e | e | e
      · exact hx1 (arrow_eq_of_apply_eq hc' hsort' hθ' harr' hi₁ ha₁t (e.trans hD₁.symm))
      · exact hx2 (arrow_eq_of_apply_eq hc' hsort' hθ' harr' hi₁ ha₂t (e.trans hD₂.symm))
      · exact h.notMem_crossings_of_mem_closedBall hb e
  · -- the two new arrows have opposite signs
    have hs₁ := (harr' a₁ i j ha₁t ha₁h).2
    have hs₂ := (harr' a₂ i j ha₂t ha₂h).2
    rw [hD₁] at hs₁
    rw [hD₂] at hs₂
    have hsum := h.localWrithe_add_localWrithe
    have hw₁ := D'.localWrithe_eq_one_or_neg_one (h.apply_mem_crossings hp)
    have hw₂ := D'.localWrithe_eq_one_or_neg_one (h.apply_mem_crossings hq)
    rcases Int.units_eq_one_or (G'.sign a₁) with e₁ | e₁ <;>
      rcases Int.units_eq_one_or (G'.sign a₂) with e₂ | e₂
    · have h1 := hs₁.1 e₁
      have h2 := hs₂.1 e₂
      omega
    · rw [e₁, e₂]
      decide
    · rw [e₁, e₂]
      decide
    · have h1 : D'.localWrithe (D' i p.1) ≠ 1 := fun e => by
        have h3 := hs₁.2 e
        rw [e₁] at h3
        exact absurd h3 (by decide)
      have h2 : D'.localWrithe (D' i q.1) ≠ 1 := fun e => by
        have h3 := hs₂.2 e
        rw [e₂] at h3
        exact absurd h3 (by decide)
      omega
  · -- the tails are neighbours on the circle of the upper strand
    refine Or.inl (next_eq_of_lift G' hc' hsort' hθ' ha₁t ha₂t hk₁t hk₂t h.fst_lt ?_)
    rintro e he k ⟨hk1, hk2⟩
    exact h.notMem_crossings_fst ⟨hpI.1.1.le.trans hk1.le, hk2.le.trans hqI.1.2.le⟩ hk1.ne'
      hk2.ne (hcross he ⟨k, rfl⟩)
  · -- the heads are neighbours on the circle of the lower strand, in one of the two orders
    rcases lt_or_gt_of_ne h.snd_ne with hlt | hlt
    · refine Or.inl (next_eq_of_lift G' hc' hsort' hθ' ha₁h ha₂h hk₁h hk₂h hlt ?_)
      rintro e he k ⟨hk1, hk2⟩
      exact h.notMem_crossings_snd ⟨hpI.2.1.le.trans hk1.le, hk2.le.trans hqI.2.2.le⟩ hk1.ne'
        hk2.ne (hcross he ⟨k, rfl⟩)
    · refine Or.inr (next_eq_of_lift G' hc' hsort' hθ' ha₂h ha₁h hk₂h hk₁h hlt ?_)
      rintro e he k ⟨hk1, hk2⟩
      exact h.notMem_crossings_snd ⟨hqI.2.1.le.trans hk1.le, hk2.le.trans hpI.2.2.le⟩ hk2.ne
        hk1.ne' (hcross he ⟨k, rfl⟩)

end PlaneDiagram

end Diagram
