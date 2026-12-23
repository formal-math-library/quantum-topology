import Canon.Lemmas.Links3.Proofs.Diagram.AbstractDiagrams
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Spliced
import Canon.Published3.Diagram.ConnectedSum

/-!
# Splices of codes and connected sums of abstract link diagrams

A splice of two codes cuts an edge of each and joins the loose ends crosswise.  With the codes read
as abstract link diagrams this is their connected sum at base points on the two edges.  A splice is
indifferent to the circles without crossings, whose number a connected sum adds up, and its base
points lie on no such circle.

## Main results

* `Published3.Links.ConnectedSum.isSpliceVia_iff`: a splice at given slots is the connected sum at
  the base points next to them, for a given renaming of the crossings.
* `Published3.Links.ConnectedSum.isSpliceVia_edge`, `isOutgoing_eq`: the slots of a splice can be
  taken to be outgoing, as base points are.
* `Published3.Links.ConnectedSum.isSplice_iff`: a code is a splice of two others exactly when it is
  a connected sum of them at base points on arcs, up to the number of circles without crossings.
* `Published3.Links.ConnectedSum.isSplice_iff_isConnectedSum`: for diagrams in which every curve has
  crossings, splices are connected sums.
-/

namespace Published3.Links.ConnectedSum

open AbstractDiagram Canon.LinkDiagram OrientedAbstractLinkDiagram

variable {D D₁ D₂ : Canon.LinkDiagram}
  {e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings}
  {x₁ : Fin D₁.numCrossings × Fin 4} {x₂ : Fin D₂.numCrossings × Fin 4}

/-- A slot of one of two codes as a slot of their splice. -/
def slot (e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings) :
    (Fin D₁.numCrossings × Fin 4) ⊕ (Fin D₂.numCrossings × Fin 4) → Fin D.numCrossings × Fin 4 :=
  Sum.elim (spliceSlot₁ e) (spliceSlot₂ e)

/-- The two edges of a splice that join the codes, from their other ends. -/
theorem edge_slot_edge (h : IsSpliceVia D D₁ D₂ e x₁ x₂) :
    D.edge (spliceSlot₁ e (D₁.edge x₁)) = spliceSlot₂ e x₂ ∧
      D.edge (spliceSlot₂ e (D₂.edge x₂)) = spliceSlot₁ e x₁ :=
  ⟨by rw [← h.edge₂, D.edge_edge], by rw [← h.edge₁, D.edge_edge]⟩

/-- A splice at two slots is a splice at the other ends of their edges. -/
theorem isSpliceVia_edge (h : IsSpliceVia D D₁ D₂ e x₁ x₂) :
    IsSpliceVia D D₁ D₂ e (D₁.edge x₁) (D₂.edge x₂) where
  isPositive₁ := h.isPositive₁
  isPositive₂ := h.isPositive₂
  edge₁ := by rw [D₂.edge_edge, (edge_slot_edge h).1]
  edge₂ := by rw [D₁.edge_edge, (edge_slot_edge h).2]
  edge_of_ne₁ x h1 h2 := h.edge_of_ne₁ x (by rwa [D₁.edge_edge] at h2) h1
  edge_of_ne₂ x h1 h2 := h.edge_of_ne₂ x (by rwa [D₂.edge_edge] at h2) h1

/-- The slots of a splice keep their directions. -/
theorem isOutgoing_slot (h : IsSpliceVia D D₁ D₂ e x₁ x₂) (x) :
    D.isOutgoing (slot e x) = Sum.elim D₁.isOutgoing D₂.isOutgoing x := by
  rcases x with x | x
  · simp [slot, spliceSlot₁, isOutgoing, h.isPositive₁]
  · simp [slot, spliceSlot₂, isOutgoing, h.isPositive₂]

/-- The slots of a splice are both outgoing or both incoming. -/
theorem isOutgoing_eq (h : IsSpliceVia D D₁ D₂ e x₁ x₂) :
    D₁.isOutgoing x₁ = D₂.isOutgoing x₂ := by
  have h1 := D.isOutgoing_edge (spliceSlot₁ e x₁)
  rw [h.edge₁] at h1
  have h2 := (isOutgoing_slot h (.inr (D₂.edge x₂))).symm.trans
    (h1.trans (congrArg (!·) (isOutgoing_slot h (.inl x₁))))
  simpa [D₂.isOutgoing_edge] using h2.symm

/-- The edges of a splice are those of the two codes after an exchange of the two slots. -/
theorem isSpliceVia_iff_swap :
    IsSpliceVia D D₁ D₂ e x₁ x₂ ↔ ∀ x,
      D.edge (slot e x) = slot e (Equiv.swap (.inl x₁) (.inr x₂)
        (Sum.map D₁.edge D₂.edge (Equiv.swap (.inl x₁) (.inr x₂) x))) ∧
      D.isOutgoing (slot e x) = Sum.elim D₁.isOutgoing D₂.isOutgoing x := by
  constructor
  · refine fun h x => ⟨?_, isOutgoing_slot h x⟩
    rcases x with x | x
    · by_cases h1 : x = x₁
      · subst h1
        simpa [slot, Equiv.swap_apply_of_ne_of_ne, D₂.edge_ne] using h.edge₁
      · by_cases h2 : x = D₁.edge x₁
        · subst h2
          simpa [slot, Equiv.swap_apply_of_ne_of_ne, h1, D₁.edge_edge] using (edge_slot_edge h).1
        · have h3 : D₁.edge x ≠ x₁ := fun h => h2 (by rw [← h, D₁.edge_edge])
          simpa [slot, Equiv.swap_apply_of_ne_of_ne, h1, h3] using h.edge_of_ne₁ x h1 h2
    · by_cases h1 : x = x₂
      · subst h1
        simpa [slot, Equiv.swap_apply_of_ne_of_ne, D₁.edge_ne] using h.edge₂
      · by_cases h2 : x = D₂.edge x₂
        · subst h2
          simpa [slot, Equiv.swap_apply_of_ne_of_ne, h1, D₂.edge_edge] using (edge_slot_edge h).2
        · have h3 : D₂.edge x ≠ x₂ := fun h => h2 (by rw [← h, D₂.edge_edge])
          simpa [slot, Equiv.swap_apply_of_ne_of_ne, h1, h3] using h.edge_of_ne₂ x h1 h2
  · refine fun h => ⟨fun c => (h (.inl (c, 1))).2, fun c => (h (.inr (c, 1))).2, ?_, ?_,
      fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
    · simpa [slot, Equiv.swap_apply_of_ne_of_ne, D₂.edge_ne] using (h (.inl x₁)).1
    · simpa [slot, Equiv.swap_apply_of_ne_of_ne, D₁.edge_ne] using (h (.inr x₂)).1
    · have h3 : D₁.edge x ≠ x₁ := fun h => h2 (by rw [← h, D₁.edge_edge])
      simpa [slot, Equiv.swap_apply_of_ne_of_ne, h1, h3] using (h (.inl x)).1
    · have h3 : D₂.edge x ≠ x₂ := fun h => h2 (by rw [← h, D₂.edge_edge])
      simpa [slot, Equiv.swap_apply_of_ne_of_ne, h1, h3] using (h (.inr x)).1

/-- The renaming `φ` of the crossings carries the arcs, the over strands and the directions of `X`
to those of `Y`. -/
def IsRenaming (X Y : OrientedAbstractLinkDiagram) (φ : Fin X.numCrossings ≃ Fin Y.numCrossings) :
    Prop :=
  ∀ d, Y.edge (φ d.1, d.2) = (φ (X.edge d).1, (X.edge d).2) ∧
    Y.isOver (φ d.1, d.2) = X.isOver d ∧ Y.out (φ d.1, d.2) = X.out d

/-- **A splice at outgoing slots is a connected sum** at the base points on the edges there.  The
two slots of a splice are both outgoing or both incoming, and in the second case the other ends of
their edges are outgoing and give the same splice. -/
theorem isSpliceVia_iff (h₁ : D₁.isOutgoing x₁ = true) (h₂ : D₂.isOutgoing x₂ = true) :
    IsSpliceVia D D₁ D₂ e x₁ x₂ ↔
      IsRenaming (connectedSum (ofOrientedCode D₁) (ofOrientedCode D₂) (.inl ⟨x₁, h₁⟩)
        (.inl ⟨x₂, h₂⟩)) (ofOrientedCode D) (finSumFinEquiv.symm.trans e) := by
  have hs : ∀ d, slot e (splitEnds _ _ d) = (finSumFinEquiv.symm.trans e d.1, d.2) := by
    rintro ⟨c, i⟩
    show slot e (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm c, i)) =
      (e (finSumFinEquiv.symm c), i)
    rcases finSumFinEquiv.symm c with c | c <;> rfl
  have ho : ∀ d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4,
      decide (d.2 = 1 ∨ d.2 = 3) = Sum.elim (ofOrientedCode D₁).isOver (ofOrientedCode D₂).isOver
        (splitEnds D₁.numCrossings D₂.numCrossings d) := by
    rintro ⟨c, i⟩
    show _ = Sum.elim _ _ (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm c, i))
    rcases finSumFinEquiv.symm c with c | c <;> rfl
  refine isSpliceVia_iff_swap.trans ⟨fun h d => ⟨?_, ho d, ?_⟩, fun h x => ?_⟩
  · refine (congrArg D.edge (hs d)).symm.trans ((h _).1.trans (Eq.trans ?_ (hs _)))
    exact congrArg (slot e) ((splitEnds _ _).apply_symm_apply _).symm
  · exact (congrArg D.isOutgoing (hs d)).symm.trans (h _).2
  · obtain ⟨d, rfl⟩ := (splitEnds D₁.numCrossings D₂.numCrossings).surjective x
    refine ⟨(congrArg D.edge (hs d)).trans ((h d).1.trans ((hs _).symm.trans ?_)),
      (congrArg D.isOutgoing (hs d)).trans (h d).2.2⟩
    exact congrArg (slot e) ((splitEnds _ _).apply_symm_apply _)

/-- **A code is a splice of two others exactly when it is a connected sum of them** at base points
on arcs, once its number of circles without crossings is made the sum of theirs. -/
theorem isSplice_iff :
    D.IsSplice D₁ D₂ ↔
      ∃ (p : {x // D₁.isOutgoing x = true}) (q : {x // D₂.isOutgoing x = true}),
        IsSame (connectedSum (ofOrientedCode D₁) (ofOrientedCode D₂) (.inl p) (.inl q))
          (ofOrientedCode
            { D with numFreeCircles := D₁.numFreeCircles + D₂.numFreeCircles }) := by
  have h0 : ∀ e x₁ x₂, IsSpliceVia D D₁ D₂ e x₁ x₂ → ∀ (h₁ : D₁.isOutgoing x₁ = true)
      (h₂ : D₂.isOutgoing x₂ = true), IsSame (connectedSum (ofOrientedCode D₁) (ofOrientedCode D₂)
        (.inl ⟨x₁, h₁⟩) (.inl ⟨x₂, h₂⟩)) (ofOrientedCode
          { D with numFreeCircles := D₁.numFreeCircles + D₂.numFreeCircles }) := by
    refine fun e x₁ x₂ h h₁ h₂ => ⟨rfl, finSumFinEquiv.symm.trans e, 0, fun d => ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact (isSpliceVia_iff h₁ h₂).1 h d
  constructor
  · rintro ⟨e, x₁, x₂, h⟩
    by_cases h₁ : D₁.isOutgoing x₁ = true
    · exact ⟨⟨x₁, h₁⟩, ⟨x₂, (isOutgoing_eq h).symm.trans h₁⟩, h0 e x₁ x₂ h _ _⟩
    · have h₁ : D₁.isOutgoing (D₁.edge x₁) = true := by simp [D₁.isOutgoing_edge, h₁]
      have h := isSpliceVia_edge h
      exact ⟨⟨_, h₁⟩, ⟨_, (isOutgoing_eq h).symm.trans h₁⟩, h0 e _ _ h _ _⟩
  · rintro ⟨p, q, -, φ, r, h⟩
    have hS : ∀ c, (connectedSum (ofOrientedCode D₁) (ofOrientedCode D₂) (.inl p)
          (.inl q)).isOver (c, 0) = false ∧
        (connectedSum (ofOrientedCode D₁) (ofOrientedCode D₂) (.inl p) (.inl q)).out (c, 0) =
          false := by
      intro c
      show Sum.elim _ _ (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm c, _)) = false ∧
        Sum.elim _ _ (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm c, _)) = false
      rcases finSumFinEquiv.symm c with c | c <;> exact ⟨rfl, rfl⟩
    obtain rfl : r = 0 := funext fun c => by
      have key : ∀ (p : Bool) (k : Fin 4), decide (0 + k = 1 ∨ 0 + k = 3) = false →
          (![false, p, true, !p] : Fin 4 → Bool) (0 + k) = false → k = 0 := by decide
      exact key _ (r c) ((h (c, 0)).2.1.trans (hS c).1) ((h (c, 0)).2.2.trans (hS c).2)
    simp only [Pi.zero_apply, add_zero] at h
    refine ⟨finSumFinEquiv.trans φ, p, q, (isSpliceVia_iff p.2 q.2).2
      ((congrArg (IsRenaming _ _) (Equiv.ext fun c => ?_)).mpr h)⟩
    exact congrArg φ (finSumFinEquiv.apply_symm_apply c)

/-- **A splice is a connected sum.**  If all curves of the diagrams of two codes have crossings, a
code without circles is a splice of them exactly when it is a connected sum of them. -/
theorem isSplice_iff_isConnectedSum (h : D.numFreeCircles = 0) (h₁ : D₁.numFreeCircles = 0)
    (h₂ : D₂.numFreeCircles = 0) : D.IsSplice D₁ D₂ ↔
      (ofOrientedCode D₁).IsConnectedSum (ofOrientedCode D₂) (ofOrientedCode D) := by
  have hD : { D with numFreeCircles := D₁.numFreeCircles + D₂.numFreeCircles } = D := by
    rw [show D₁.numFreeCircles + D₂.numFreeCircles = D.numFreeCircles by omega]
  rw [isSplice_iff, hD]
  refine ⟨fun ⟨p, q, hpq⟩ => ⟨.inl p, .inl q, hpq⟩, ?_⟩
  rintro ⟨p | p, q | q, hpq⟩
  · exact ⟨p, q, hpq⟩
  · exact absurd (q.2.trans_eq h₂) (Nat.not_lt_zero _)
  all_goals exact absurd (p.2.trans_eq h₁) (Nat.not_lt_zero _)

end Published3.Links.ConnectedSum
