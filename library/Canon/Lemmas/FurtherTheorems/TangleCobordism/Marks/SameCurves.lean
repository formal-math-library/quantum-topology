/-
Marked diagrams of tangles with the same curves.
-/
import Canon.Lemmas.Tangle.MarkingPoints
import Canon.FurtherTheorems.TangleMovie

/-!
# Marked diagrams of tangles with the same curves

Two tangles with the same curves differ by the numbers of their components.  They have the same
marked diagrams.

## Main definitions and results

* `FurtherTheorems.TangleCobordism.onTangle`: a frame on another tangle with the same curves.
* `FurtherTheorems.TangleCobordism.exists_equiv_of_curve_eq`: the arcs and the circles are the same.
* `FurtherTheorems.TangleCobordism.isPlaced_of_arc_eq`: so are the marked diagrams.
-/

open Set TangleB FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {k l k' l' a b : ℕ} {T : TangleB k l} {T' : TangleB k' l'}

/-- An arc is not a circle. -/
theorem arc_ne_circle' (T : TangleB k l) (T' : TangleB k' l') (i : Fin k) (j : Fin l') :
    T.arc i ≠ T'.circle j := fun h => by
  have h1 := T'.circle_periodic j 0
  rw [← h, zero_add] at h1
  exact one_ne_zero (T.arc_injective i i 1 (by simp) 0 (by simp) h1).2

/-- Two tangles with the same curves have the same arcs and the same circles. -/
theorem exists_equiv_of_curve_eq {e : Fin k ⊕ Fin l ≃ Fin k' ⊕ Fin l'}
    (he : ∀ x, T.curve x = T'.curve (e x)) : ∃ (e₁ : Fin k ≃ Fin k') (e₂ : Fin l ≃ Fin l'),
      (∀ i, T.arc i = T'.arc (e₁ i)) ∧ ∀ j, T.circle j = T'.circle (e₂ j) := by
  have h1 : ∀ i, ∃ i', e (.inl i) = .inl i' := fun i => by
    rcases h : e (.inl i) with i' | j
    · exact ⟨i', rfl⟩
    · exact absurd ((he (.inl i)).trans (congrArg _ h)) (arc_ne_circle' T T' i j)
  have h2 : ∀ j, ∃ j', e (.inr j) = .inr j' := fun j => by
    rcases h : e (.inr j) with i | j'
    · exact absurd ((he (.inr j)).trans (congrArg _ h)).symm (arc_ne_circle' T' T i j)
    · exact ⟨j', rfl⟩
  choose f hf using h1
  choose g hg using h2
  refine ⟨.ofBijective f ⟨fun i i' h => ?_, fun i' => ?_⟩,
    .ofBijective g ⟨fun j j' h => ?_, fun j' => ?_⟩, fun i => ?_, fun j => ?_⟩
  · exact Sum.inl.inj (e.injective ((hf i).trans ((congrArg _ h).trans (hf i').symm)))
  · obtain ⟨i | j, h⟩ := e.surjective (.inl i')
    · exact ⟨i, Sum.inl.inj ((hf i).symm.trans h)⟩
    · exact absurd ((hg j).symm.trans h) (by simp)
  · exact Sum.inr.inj (e.injective ((hg j).trans ((congrArg _ h).trans (hg j').symm)))
  · obtain ⟨i | j, h⟩ := e.surjective (.inr j')
    · exact absurd ((hf i).symm.trans h) (by simp)
    · exact ⟨j, Sum.inr.inj ((hg j).symm.trans h)⟩
  · exact (he (.inl i)).trans (congrArg _ (hf i))
  · exact (he (.inr j)).trans (congrArg _ (hg j))

section Same

variable {e₁ : Fin k ≃ Fin k'} {e₂ : Fin l ≃ Fin l'} (h₁ : ∀ i, T.arc i = T'.arc (e₁ i))
  (h₂ : ∀ j, T.circle j = T'.circle (e₂ j))
include h₁ h₂

/-- The curves of two tangles with the same arcs and the same circles. -/
theorem curve_sumCongr (x : Fin k ⊕ Fin l) : T'.curve (e₁.sumCongr e₂ x) = T.curve x := by
  rcases x with i | j
  · exact (h₁ i).symm
  · exact (h₂ j).symm

/-- Two tangles with the same arcs and the same circles have the same points. -/
theorem carrier_eq_of_arc_eq : T'.carrier = T.carrier := by
  rw [carrier, carrier, ← e₁.surjective.iUnion_comp, ← e₂.surjective.iUnion_comp]
  simp only [h₁, h₂]

/-- A code placed on a tangle is placed on every tangle with the same curves in the same box. -/
theorem isMarking_of_arc_eq (hh : T'.height = T.height) {P : PD a b} {o : P.Orientation}
    {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ} (h : P.IsMarking o T comp par) :
    P.IsMarking o T' (fun d => e₁.sumCongr e₂ (comp d)) par := by
  have hc : T'.crossings = T.crossings := by
    rw [crossings, crossings, carrier_eq_of_arc_eq h₁ h₂]
  have hs : ∀ x s t, SameParam (e₁.sumCongr e₂ x) s t ↔ SameParam x s t := by
    rintro (i | j) s t <;> rfl
  have hp : ∀ i u, T'.endPoint (e₁ i, u) = T.endPoint (i, u) := fun i u => by
    rw [endPoint, endPoint, h₁]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := h
  refine ⟨fun x => ⟨congrArg _ (g1 x).1, (g1 x).2⟩, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun d hd => ?_, ?_⟩
  · simpa only [curve_sumCongr h₁ h₂] using g3
  · simpa only [curve_sumCongr h₁ h₂] using g4
  · simpa only [curve_sumCongr h₁ h₂] using g5
  · simpa only [curve_sumCongr h₁ h₂, hc] using g6
  · intro i
    obtain ⟨e, h1, h2, h3, h4⟩ := g7 i
    exact ⟨(e₁ e.1, e.2), congrArg _ h1, h2, h3, by rw [hp]; exact h4⟩
  · simpa only [curve_sumCongr h₁ h₂] using g8
  · rintro ⟨i, u⟩ h
    obtain ⟨i, rfl⟩ := e₁.surjective i
    rw [hp] at h ⊢
    simpa only [curve_sumCongr h₁ h₂] using g9 _ h
  · intro i
    obtain ⟨e, h1, h2, h3, h4⟩ := g10 i
    exact ⟨(e₁ e.1, e.2), congrArg _ h1, h2, h3, by rw [hp, hh]; exact h4⟩
  · simpa only [curve_sumCongr h₁ h₂] using g11
  · rintro ⟨i, u⟩ h
    obtain ⟨i, rfl⟩ := e₁.surjective i
    rw [hp] at h ⊢
    rw [hh] at h
    simpa only [curve_sumCongr h₁ h₂] using g12 _ h
  · obtain ⟨δ, hδ, h1, h2, h3⟩ := g13 d hd
    exact ⟨δ, hδ, congrArg _ h1, (hs _ _ _).2 h2, by
      simpa only [curve_sumCongr h₁ h₂, hc] using h3⟩
  · rw [g14]
    exact Nat.card_congr (e₂.subtypeEquiv fun j => by rw [hc, h₂])

/-- Marked diagrams of a tangle are placed on every tangle with the same curves in the same box. -/
theorem isPlaced_of_arc_eq (hw : T'.width = T.width) (hh : T'.height = T.height)
    {ε : Fin a ⊕ Fin b → Bool} {D : MarkedCode ε} {place : D.Mark → ℝ × ℝ × ℝ}
    (h : IsPlaced T D place) : IsPlaced T' D place := by
  have hc : T'.crossings = T.crossings := by
    rw [crossings, crossings, carrier_eq_of_arc_eq h₁ h₂]
  have hj : T'.jets = T.jets := by
    simp only [jets, ← e₁.exists_congr_right, ← e₂.exists_congr_right, h₁, h₂]
  obtain ⟨⟨δ, hδ, h3⟩, h4, h5, comp, par, loop, h6, h7, h8, h9⟩ := h
  refine ⟨⟨δ, hδ, fun i s => ?_⟩, ?_, h5, fun d => e₁.sumCongr e₂ (comp d), par,
    loop.trans (e₂.subtypeEquiv fun j => by rw [hc, h₂]), isMarking_of_arc_eq h₁ h₂ hh h6, ?_, ?_,
    fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := e₁.surjective i
    rw [← h₁]
    exact h3 i s
  · rwa [HasGenericProjection, hj, carrier_eq_of_arc_eq h₁ h₂]
  · simpa only [curve_sumCongr h₁ h₂] using h7
  · simpa only [curve_sumCongr h₁ h₂, hc, hw, hh] using h8
  · obtain ⟨θ, g1, g2, g3⟩ := h9 j
    exact ⟨θ, g1, g2, fun r => (g3 r).trans (congrFun (h₂ _) _)⟩

end Same

variable {ε : Fin a ⊕ Fin b → Bool} {G G' : Frame ε}

/-- The marked diagram of a frame is one of every tangle with the same curves in the same box. -/
theorem isPlaced_of_isTangle (h : G.IsTangle T) (hw : T.width = G.tangle.width)
    (hh : T.height = G.tangle.height) : IsPlaced T G.diagram G.place := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e₁, e₂, h₁, h₂⟩ := exists_equiv_of_curve_eq (e := e.symm) (T := G.tangle) (T' := T)
    fun x => by rw [he, Equiv.apply_symm_apply]
  exact isPlaced_of_arc_eq h₁ h₂ hw hh G.isPlaced

/-- The frame `G`, on another tangle with the same curves in the same box. -/
abbrev onTangle (G : Frame ε) (T : TangleB k l)
    (h : G.IsTangle T ∧ T.width = G.tangle.width ∧ T.height = G.tangle.height) : Frame ε where
  numArcs := k
  numCircles := l
  tangle := T
  diagram := G.diagram
  place := G.place
  isPlaced := isPlaced_of_isTangle h.1 h.2.1 h.2.2
  loopDir_iff j r i hi := by
    obtain ⟨e, he⟩ := h.1
    obtain ⟨-, e₂, -, h₂⟩ := exists_equiv_of_curve_eq he
    rw [h₂] at hi ⊢
    exact G.loopDir_iff j r _ hi

/-- Tangles with the same curves have the same points. -/
theorem carrier_eq_of_isTangle (h : G'.IsTangle T) : G'.tangle.carrier = T.carrier := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e₁, e₂, h₁, h₂⟩ := exists_equiv_of_curve_eq he
  exact carrier_eq_of_arc_eq h₁ h₂

end FurtherTheorems.TangleCobordism
