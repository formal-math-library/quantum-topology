import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Erasure
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.OtherFrame
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.ErasedArc
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleArc
import Canon.Lemmas.FurtherTheorems.TangleCobordism.StepMap

/-!
# The diagram of a frame of which one mark is erased

Between two frames of a movie of tangles the tangle rests and a mark is erased.  Then the ends of
one arc become one mark, and all other tensor factors of the complex are kept.  This is seen on the
closed link, on which both frames are drawn.

## Main results

* `FurtherTheorems.TangleCobordism.exists_arc_of_isErasure`: there is such an arc.
* `FurtherTheorems.TangleCobordism.exists_erasedArc_of_isErasure`: the other factors are kept.
* `FurtherTheorems.TangleCobordism.ends_injective`: the marks at its ends determine a factor.
-/

open KhovanovRozansky FurtherTheorems.TangleMovie

noncomputable section

namespace FurtherTheorems.TangleCobordism

section Link

variable {X : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {ι ι' : Type*} [Finite ι]
  [Finite ι'] {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K) ι'}
  {ρ : M.linkMarking.MarkVar → M'.linkMarking.MarkVar} {x y : M.linkMarking.MarkVar}

section Positions

variable (h : ErasesMark M M' ρ x y) {i : Fin M.linkMarking.linkArcs.length}
  (hi : (M.linkMarking.linkArcs.get i).1 ≠ (M.linkMarking.linkArcs.get i).2)
  (hρ : ρ (M.linkMarking.linkArcs.get i).1 = ρ (M.linkMarking.linkArcs.get i).2)
include h hi hρ

/-- All other factors of the link diagram are kept. -/
theorem ErasesMark.exists_position (hM : ∀ l, 0 < M.linkMarking.loopMarks l)
    {r : M.linkMarking.Position} (hr : r ≠ .inr (.inl i)) :
    ∃ r', M'.linkMarking.kind r' = M.linkMarking.kind r ∧
      M'.linkMarking.ends r' = (M.linkMarking.ends r).map ρ := by
  rcases r with c | a | q
  · exact ⟨.inl c, rfl, h.ends_crossing c⟩
  · obtain ⟨a', ha'⟩ := h.exists_ends_eq hi hρ (a := a) fun e => hr (e ▸ rfl)
    exact ⟨_, rfl, ha'⟩
  · exact (LinkMarking.isEmpty_marklessLoops hM).elim q

/-- The link diagram has no new factors. -/
theorem ErasesMark.exists_position_eq (hM' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (r' : M'.linkMarking.Position) :
    ∃ r ≠ .inr (.inl i), M'.linkMarking.ends r' = (M.linkMarking.ends r).map ρ := by
  rcases r' with c | a' | q
  · exact ⟨.inl c, Sum.inl_ne_inr, h.ends_crossing c⟩
  · obtain ⟨q, hq, hqi, e⟩ := (h.mem_linkArcs_iff (List.get_mem _ i) hi hρ).1
      (List.get_mem M'.linkMarking.linkArcs a')
    obtain ⟨a, rfl⟩ := List.get_of_mem hq
    refine ⟨.inr (.inl a), fun e' => hqi (by rw [Sum.inl.inj (Sum.inr.inj e')]), ?_⟩
    show [(M'.linkMarking.linkArcs.get a').1, (M'.linkMarking.linkArcs.get a').2] = _
    rw [← e]
    rfl
  · exact (LinkMarking.isEmpty_marklessLoops hM').elim q

end Positions

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D₀ D D' : MarkedCode ε}
  {c : ClosureDatum D₀ D M.linkMarking} {c' : ClosureDatum D₀ D' M'.linkMarking}
  {μ : D.Mark → D'.Mark} {j : Fin D.arcs.length}

/-- Tensor factors with the same marks at their ends are the same. -/
theorem ClosureDatum.eq_of_ends_eq {m : LinkMarking X} (c : ClosureDatum D₀ D m)
    (h : ∀ l, 0 < D.marking.loopMarks l) {r s : D.Position} (e : D.ends r = D.ends s) : r = s :=
  Sum.inr_injective (c.factor.symm.injective (ends_injOn m (by rw [c.ends₁, c.ends₁, e])
    (by rw [c.ends₁]; exact List.map_eq_nil_iff.not.2 (ends_ne_nil h r))))

/-- **The factors of a tangle diagram when a mark is erased** are all but the arc between the two
marks that become one. -/
theorem ErasesMark.exists_factorEquiv (h : ErasesMark M M' ρ x y)
    (hM : ∀ l, 0 < M.linkMarking.loopMarks l) (hM' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (hD' : ∀ l, 0 < D'.marking.loopMarks l) (h₀ : ∀ z, ρ (c.mark₀ z) = c'.mark₀ z)
    (h₁ : ∀ z, ρ (c.mark₁ z) = c'.mark₁ (μ z)) (hj : (D.arcs.get j).1 ≠ (D.arcs.get j).2)
    (hμ : μ (D.arcs.get j).1 = μ (D.arcs.get j).2) :
    ∃ e : {r : D.Position // r ≠ .inr (.inl j)} ≃ D'.Position,
      ∀ r, D'.kind (e r) = D.kind r ∧ D'.ends (e r) = (D.ends r).map μ := by
  obtain ⟨i, hij, hi⟩ := c.exists_linkArc j
  have hi₁ : (M.linkMarking.linkArcs.get i).1 ≠ (M.linkMarking.linkArcs.get i).2 := by
    rw [hi]
    exact fun e => hj (c.mark₁_injective e)
  have hi₂ : ρ (M.linkMarking.linkArcs.get i).1 = ρ (M.linkMarking.linkArcs.get i).2 := by
    rw [hi, h₁, h₁, hμ]
  have hne : ∀ r, r ≠ .inr (.inl j) → c.factor.symm (.inr r) ≠ .inr (.inl i) := fun r hr e =>
    hr (Sum.inr_injective (c.factor.symm.injective (e.trans hij.symm)))
  have hout : ∀ s, M'.linkMarking.ends (c'.factor.symm (.inl s)) =
      (M.linkMarking.ends (c.factor.symm (.inl s))).map ρ := fun s => by
    rw [c.ends₀, c'.ends₀, List.map_reverse, List.map_map]
    exact congrArg _ (List.map_congr_left fun z _ => (h₀ z).symm)
  have hin : ∀ r s, M'.linkMarking.ends (c'.factor.symm (.inr s)) =
      (M.linkMarking.ends (c.factor.symm (.inr r))).map ρ ↔ D'.ends s = (D.ends r).map μ :=
    fun r s => by
      rw [c.ends₁, c'.ends₁, List.map_map, show ρ ∘ c.mark₁ = c'.mark₁ ∘ μ from funext h₁,
        ← List.map_map, (List.map_injective_iff.2 c'.mark₁_injective).eq_iff]
  have hex : ∀ r : {r : D.Position // r ≠ .inr (.inl j)},
      ∃ s, D'.kind s = D.kind r ∧ D'.ends s = (D.ends r).map μ := by
    rintro ⟨r, hr⟩
    obtain ⟨p, hk, hp⟩ := h.exists_position hi₁ hi₂ hM (hne r hr)
    obtain ⟨s | s, rfl⟩ := c'.factor.symm.surjective p
    · refine absurd (c.factor.symm.injective (h.eq_of_map_ends_eq hi₁ hi₂ hM (fun e => ?_)
        (hne r hr) ((hout s).symm.trans hp))) Sum.inl_ne_inr
      exact Sum.inl_ne_inr (c.factor.symm.injective (e.trans hij.symm))
    · exact ⟨s, (c'.kind₁ s).symm.trans (hk.trans (c.kind₁ r)), (hin r s).1 hp⟩
  choose e he using hex
  refine ⟨Equiv.ofBijective e ⟨fun r r' hr => Subtype.ext ?_, fun s => ?_⟩, he⟩
  · refine Sum.inr_injective (c.factor.symm.injective
      (h.eq_of_map_ends_eq hi₁ hi₂ hM (hne r r.2) (hne r' r'.2) ?_))
    rw [← (hin r (e r)).2 (he r).2, hr, ← (hin r' (e r')).2 (he r').2]
  · obtain ⟨p, hp, h₂⟩ := h.exists_position_eq hi₁ hi₂ hM' (c'.factor.symm (.inr s))
    obtain ⟨r | r, rfl⟩ := c.factor.symm.surjective p
    · refine absurd (c'.factor.symm.injective (ends_injOn _ (h₂.trans (hout r).symm) ?_))
        Sum.inr_ne_inl
      rw [c'.ends₁]
      exact List.map_eq_nil_iff.not.2 (ends_ne_nil hD' s)
    · exact ⟨⟨r, fun e => hp (e ▸ hij)⟩, c'.eq_of_ends_eq hD'
        ((he ⟨r, _⟩).2.trans ((hin r s).1 h₂).symm)⟩

end Link

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {G H : Frame ε} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ}
  {R : G.diagram.Mark → H.diagram.Mark → Prop}

/-- A tangle is closed by its own mirror image. -/
theorem endsAgree_refl (H : Frame ε) :
    EndsAgree H.tangle H.tangle (Equiv.refl _) (Equiv.refl _) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The marks at its ends determine a tensor factor of the diagram of a frame. -/
theorem ends_injective (H : Frame ε) : Function.Injective H.diagram.ends := by
  obtain ⟨_, c, -⟩ := exists_isClosedMarks (endsAgree_refl H)
  exact fun _ _ => c.eq_of_ends_eq H.isPlaced.2.2.1

/-- When a mark is erased, the ends of some arc become one mark. -/
theorem exists_arc_of_isErasure (hR : IsErasure A G H r t R) : ∃ j : Fin G.diagram.arcs.length,
    (G.diagram.arcs.get j).1 ≠ (G.diagram.arcs.get j).2 ∧
      ∃ y, R (G.diagram.arcs.get j).1 y ∧ R (G.diagram.arcs.get j).2 y := by
  obtain ⟨-, -, x, y, hxy, harc, h1, h2, h3, -⟩ := hR
  obtain ⟨z, hz⟩ := h3 x hxy
  have hx := (h2 x hxy z).2 hz
  rcases harc with h | h <;> obtain ⟨j, hj⟩ := List.get_of_mem h <;> refine ⟨j, ?_⟩ <;> rw [hj]
  exacts [⟨hxy, z, hx, (h1 z).2 hx⟩, ⟨hxy.symm, z, (h1 z).2 hx, hx⟩]

/-- **Erasing a mark** of a frame identifies the ends of an arc and keeps all other tensor
factors. -/
theorem exists_erasedArc_of_isErasure (hw : H.tangle.width = G.tangle.width)
    (hh : H.tangle.height = G.tangle.height) (hR : IsErasure A G H r t R)
    {j : Fin G.diagram.arcs.length} (hj : (G.diagram.arcs.get j).1 ≠ (G.diagram.arcs.get j).2)
    (hj' : ∃ y, R (G.diagram.arcs.get j).1 y ∧ R (G.diagram.arcs.get j).2 y) :
    ∃ E : ErasedArc G.diagram H.diagram, E.arc = j ∧ ∀ x y, R x y ↔ E.mark x = y := by
  obtain ⟨M, c, h⟩ := exists_isClosedMarks_of_isTangle (endsAgree_refl H) hR.2.1 hw hh
  obtain ⟨M', c', h'⟩ := exists_isClosedMarks (endsAgree_refl H)
  obtain ⟨ρ, x, y, hρ, hρ'⟩ := exists_erasesMark h h' hR
  obtain ⟨-, -, x₀, y₀, hxy, -, h1, h2, h3, h4⟩ := hR
  have hex : ∀ z, ∃ z', R z z' := fun z => by
    by_cases hz : z = y₀
    · obtain ⟨z', hz'⟩ := h3 x₀ hxy
      exact ⟨z', hz ▸ (h1 z').2 ((h2 x₀ hxy z').2 hz')⟩
    · obtain ⟨z', hz'⟩ := h3 z hz
      exact ⟨z', (h2 z hz z').2 hz'⟩
  choose μ hμ using hex
  have h₀ : ∀ z, ρ (c.mark₀ z) = c'.mark₀ z := fun z => (hρ' _ _).1 (.inl ⟨z, rfl, rfl⟩)
  have h₁ : ∀ z, ρ (c.mark₁ z) = c'.mark₁ (μ z) := fun z =>
    (hρ' _ _).1 (.inr ⟨z, _, hμ z, rfl, rfl⟩)
  have hμ' : ∀ z z', R z z' ↔ μ z = z' := fun z z' => ⟨fun hz => c'.mark₁_injective
    ((h₁ z).symm.trans ((hρ' _ _).1 (.inr ⟨z, z', hz, rfl, rfl⟩))), fun hz => hz ▸ hμ z⟩
  have hj₂ : μ (G.diagram.arcs.get j).1 = μ (G.diagram.arcs.get j).2 := by
    obtain ⟨z, hz, hz'⟩ := hj'
    rw [(hμ' _ _).1 hz, (hμ' _ _).1 hz']
  have hu : ∀ {z w}, z ≠ w → μ z = μ w →
      c.mark₁ z = x ∧ c.mark₁ w = y ∨ c.mark₁ z = y ∧ c.mark₁ w = x := fun h5 h6 =>
    hρ.eq_or_eq (c.mark₁_injective.ne h5) (by rw [h₁, h₁, h6])
  obtain ⟨e, he⟩ := hρ.exists_factorEquiv h.loopMarks_pos h'.loopMarks_pos H.isPlaced.2.2.1 h₀ h₁ hj
    hj₂
  let f : G.diagram.Position ≃ Unit ⊕ H.diagram.Position :=
    (Equiv.sumCompl fun r => r = .inr (.inl j)).symm.trans ((Equiv.ofUnique _ _).sumCongr e)
  have hf : ∀ r, f.symm (.inr r) = (e.symm r).1 := fun r => rfl
  refine ⟨⟨μ, j, hj, hj₂, fun z w h5 h6 => ?_, fun z' => ?_, fun p => c'.mark₁_injective ?_, f,
    f.eq_symm_apply.1 rfl, fun r => ?_, fun r => ?_⟩, rfl, hμ'⟩
  · rcases hu h6 h5 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rcases hu hj hj₂ with ⟨h9, h10⟩ | ⟨h9, h10⟩
    · exact .inl (Prod.ext (c.mark₁_injective (h7.trans h9.symm))
        (c.mark₁_injective (h8.trans h10.symm)))
    · exact .inr (Prod.ext (c.mark₁_injective (h8.trans h9.symm))
        (c.mark₁_injective (h7.trans h10.symm)))
    · exact .inr (Prod.ext (c.mark₁_injective (h8.trans h9.symm))
        (c.mark₁_injective (h7.trans h10.symm)))
    · exact .inl (Prod.ext (c.mark₁_injective (h7.trans h9.symm))
        (c.mark₁_injective (h8.trans h10.symm)))
  · obtain ⟨z, hz, h5⟩ := h4 z'
    exact ⟨z, (hμ' _ _).1 ((h2 z hz z').2 h5)⟩
  · rw [← h₁, ← c.mark₀_boundaryMark, ← c'.mark₀_boundaryMark, h₀]
  · rw [hf, ← (he _).1, Equiv.apply_symm_apply]
  · rw [hf, ← (he _).2, Equiv.apply_symm_apply]

end FurtherTheorems.TangleCobordism
