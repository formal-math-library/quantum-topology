/-
The marks of a closed frame when a mark is erased.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Erased
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Matched

/-!
# Erasing a mark of a closed frame

Between two frames of a movie of tangles the tangle rests and a mark is erased.  If both frames are
closed by the mirror image of one frame and drawn on one link frame, a mark of the closed frame is
erased.

## Main results

* `FurtherTheorems.TangleCobordism.exists_erasesMark`.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

open TangleB (proj planeEquiv)

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}
  {X : Σ P : Diagram.PD, P.Orientation}

/-- The arcs of the inside are arcs of the closed diagram. -/
theorem ClosureDatum.mark₁_mem_linkArcs {D₀ D : MarkedCode ε} {m : LinkMarking X}
    (c : ClosureDatum D₀ D m) {y : D.Mark × D.Mark} (hy : y ∈ D.arcs) :
    (c.mark₁ y.1, c.mark₁ y.2) ∈ m.linkArcs := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hy
  have hk := c.kind₁ (.inr (.inl j))
  have he := c.ends₁ (.inr (.inl j))
  generalize c.factor.symm (.inr (.inr (.inl j))) = q at hk he
  rcases q with d | i | i
  · exact absurd hk Sum.inl_ne_inr
  · have h1 : m.ends (.inr (.inl i)) = [(m.linkArcs.get i).1, (m.linkArcs.get i).2] := rfl
    rw [h1] at he
    have h2 : m.linkArcs.get i = (c.mark₁ (D.arcs.get j).1, c.mark₁ (D.arcs.get j).2) :=
      Prod.ext (List.head_eq_of_cons_eq he) (List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq he))
    exact h2 ▸ List.get_mem _ i
  · exact absurd (Sum.inr.inj hk) Sum.inr_ne_inl

variable {K : Knot.Frame X} {ι ι' : Type*} [Finite ι] [Finite ι']
  {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K) ι'}
  {c : ClosureDatum F.diagram G.diagram M.linkMarking}
  {c' : ClosureDatum F.diagram H.diagram M'.linkMarking} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ}
  {R : G.diagram.Mark → H.diagram.Mark → Prop}

/-- **Erasing a mark** of a frame erases a mark of the closed frame. -/
theorem exists_erasesMark (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hR : IsErasure A G H r t R) : ∃ ρ x y, ErasesMark M M' ρ x y ∧
      ∀ z z', c.Related c' R z z' ↔ ρ z = z' := by
  obtain ⟨-, -, x, y, hxy, harc, h1, h2, h3, h4⟩ := hR
  have hb : ∀ q, y ≠ G.diagram.marking.boundaryMark _ q := by
    rintro q rfl
    obtain ⟨z, hz, h5⟩ := h4 (H.diagram.marking.boundaryMark _ q)
    exact hz (h.place_injective (h5.trans
      ((h'.place_boundaryMark q).trans (h.place_boundaryMark q).symm)))
  have h0 : ∀ z, c.mark₀ z ≠ c.mark₁ y := fun z hz => by
    obtain ⟨q, -, h5⟩ := (c.mark_eq_iff _ _).1 hz
    exact hb q h5
  -- the point of a related mark
  have key : ∀ {z z'}, z ≠ c.mark₁ y → c.Related c' R z z' →
      planePoint K (M'.mark (M'.linkIndex z')) = planePoint K (M.mark (M.linkIndex z)) := by
    rintro _ _ hz (⟨z, rfl, rfl⟩ | ⟨u, u', hu, rfl, rfl⟩)
    · rw [h.planePoint_mark₀, h'.planePoint_mark₀]
    · rw [h.planePoint_mark₁, h'.planePoint_mark₁, (h2 u (fun h5 => hz (h5 ▸ rfl)) u').1 hu]
  have hex : ∀ z, ∃ z', c.Related c' R z z' := by
    intro z
    rcases c.exists_mark z with ⟨z, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨_, Or.inl ⟨z, rfl, rfl⟩⟩
    · by_cases hu : u = y
      · obtain ⟨z', hz'⟩ := h3 x hxy
        exact ⟨_, Or.inr ⟨u, z', hu ▸ (h1 z').2 ((h2 x hxy z').2 hz'), rfl, rfl⟩⟩
      · obtain ⟨z', hz'⟩ := h3 u hu
        exact ⟨_, Or.inr ⟨u, z', (h2 u hu z').2 hz', rfl, rfl⟩⟩
  have huniq : ∀ {z z' z''}, z ≠ c.mark₁ y → c.Related c' R z z' → c.Related c' R z z'' →
      z' = z'' := fun hz h5 h6 =>
    planePoint_mark_injective M' ((key hz h5).trans (key hz h6).symm)
  have hx : c.mark₁ x ≠ c.mark₁ y := c.mark₁_injective.ne hxy
  have hyx : ∀ {z'}, c.Related c' R (c.mark₁ y) z' → c.Related c' R (c.mark₁ x) z' := by
    rintro _ (⟨z, h5, -⟩ | ⟨u, u', hu, h5, rfl⟩)
    · exact absurd h5 (h0 z)
    · exact Or.inr ⟨x, u', (h1 u').1 (c.mark₁_injective h5 ▸ hu), rfl, rfl⟩
  choose ρ hρ using hex
  have hiff : ∀ z z', c.Related c' R z z' ↔ ρ z = z' := by
    refine fun z z' => ⟨fun h5 => ?_, fun h5 => h5 ▸ hρ z⟩
    by_cases hz : z = c.mark₁ y
    · exact huniq hx (hyx (hz ▸ hρ z)) (hyx (hz ▸ h5))
    · exact huniq hz (hρ z) h5
  refine ⟨ρ, c.mark₁ x, c.mark₁ y, ⟨hx, harc.imp c.mark₁_mem_linkArcs c.mark₁_mem_linkArcs,
    huniq hx (hyx (hρ _)) (hρ _), fun z hz => ?_, fun z' => ?_⟩, hiff⟩
  · exact eq_of_planePoint_eq K (fun ⟨d, hd⟩ => M'.ne_dart _ d hd.symm) (key hz (hρ z))
  · rcases c'.exists_mark z' with ⟨z, rfl⟩ | ⟨u', rfl⟩
    · exact ⟨_, h0 z, (hiff _ _).1 (Or.inl ⟨z, rfl, rfl⟩)⟩
    · obtain ⟨u, hu, h5⟩ := h4 u'
      exact ⟨_, c.mark₁_injective.ne hu,
        (hiff _ _).1 (Or.inr ⟨u, u', (h2 u hu u').2 h5, rfl, rfl⟩)⟩

end FurtherTheorems.TangleCobordism
