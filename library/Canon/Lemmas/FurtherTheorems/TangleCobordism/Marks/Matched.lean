/-
The matching of the marks of two closed frames, where the frames agree.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMatching
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Disc
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.ClosedMarks

/-!
# The marks of two closed frames

Two frames of a movie of tangles agree off a region of the plane, where a relation matches their
marks.  If both are closed by the mirror image of one frame, the closed frames agree off this region
too, and their marks are matched there.

## Main results

* `FurtherTheorems.TangleCobordism.marksMatchedOff`: the closed frames have the same marks off the
  region.
* `FurtherTheorems.TangleCobordism.marksAgreeOff`: and few marks in it.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

open TangleB (proj familyDomain toDiagramSpace planeEquiv)

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G G' : Frame ε}
  {X Y : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {K' : Knot.Frame Y} {ι ι' : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement K) ι}
  {M' : PlacedMarks (framePlacement K') ι'} {c : ClosureDatum F.diagram G.diagram M.linkMarking}
  {c' : ClosureDatum F.diagram G'.diagram M'.linkMarking}

/-- Different marks are drawn at different points. -/
theorem planePoint_mark_injective (M : PlacedMarks (framePlacement K) ι) :
    Function.Injective fun x => planePoint K (M.mark (M.linkIndex x)) := fun x _ h =>
  M.linkIndex.injective (M.injective (eq_of_planePoint_eq K
    (fun ⟨d, hd⟩ => M.ne_dart (M.linkIndex x) d hd.symm) h))

namespace IsClosedMarks

/-- A mark of the inside is drawn at its place. -/
theorem planePoint_mark₁ (h : IsClosedMarks M c) (y : G.diagram.Mark) :
    planePoint K (M.mark (M.linkIndex (c.mark₁ y))) = planeEquiv (proj (G.place y)) := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (M.mark (M.linkIndex (c.mark₁ y)))
  rw [← hi, planePoint_circlePoint, K.isProjectionOf.1, h.link_mark₁ y i θ hi.symm,
    TangleB.vertProj_toDiagramSpace]

/-- A mark of the mirror image is drawn at its place. -/
theorem planePoint_mark₀ (h : IsClosedMarks M c) (z : F.diagram.Mark) :
    planePoint K (M.mark (M.linkIndex (c.mark₀ z))) = planeEquiv (proj (mirrorPlace F z)) := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (M.mark (M.linkIndex (c.mark₀ z)))
  rw [← hi, planePoint_circlePoint, K.isProjectionOf.1, h.link_mark₀ z i θ hi.symm,
    TangleB.vertProj_toDiagramSpace]

/-- The end points are at the same places as in the frame outside. -/
theorem place_boundaryMark (h : IsClosedMarks M c) (q : Fin a ⊕ Fin b) :
    G.place (G.diagram.marking.boundaryMark _ q) =
      F.place (F.diagram.marking.boundaryMark _ q) := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq
    (M.mark (M.linkIndex (c.mark₁ (G.diagram.marking.boundaryMark _ q))))
  have h1 := h.link_mark₁ _ i θ hi.symm
  rw [← c.mark₀_boundaryMark] at hi
  exact TangleB.toDiagramSpace_injective (h1.symm.trans (h.link_mark₀ _ i θ hi.symm))

end IsClosedMarks

/-- The mirror image lies outside the box. -/
theorem proj_mirrorPlace_notMem (F : Frame ε) (z : F.diagram.Mark) :
    proj (mirrorPlace F z) ∉ F.rectangle := by
  obtain ⟨comp, par, loop, hM, hb, h⟩ := exists_placement F.isPlaced
  rcases z with q | z
  · have hM' : TangleB.RawPD.IsMarking F.diagram.code.toRaw F.diagram.orientation.toRaw F.tangle
      comp par := hM
    obtain ⟨e, -, -, -, h1, h2⟩ := hM'.exists_endPoint q
    have h3 : mirrorPlace F (.inl q) = F.tangle.endPoint e := (hb q).trans h1
    rw [h3]
    rintro ⟨-, h4, h5⟩
    have h4 : 0 < (F.tangle.endPoint e).2.2 := h4
    have h5 : (F.tangle.endPoint e).2.2 < F.tangle.height := h5
    rcases q with i | i <;> rw [h2] at h4 h5
    · exact lt_irrefl _ h4
    · exact lt_irrefl _ h5
  · obtain ⟨p, -, h1⟩ := h (innerCoordinates (Equiv.refl _) (Equiv.refl _) F.numCircles 0)
    obtain ⟨x, s, hs, h2, -⟩ := h1 (.inr z)
    have h3 : 0 < (F.place (.inr z)).1 ∧ 0 ≤ (F.place (.inr z)).2.2 ∧
        (F.place (.inr z)).2.2 ≤ F.tangle.height := by
      rw [← h2]
      rcases x with i | j
      · exact arc_mem_box F.tangle i hs
      · have h4 := F.tangle.circle_mem_openBox j s
        exact ⟨h4.1, h4.2.2.2.2.1.le, h4.2.2.2.2.2.le⟩
    rw [mirrorPlace, proj_outerSpace, outer_of_mem_Icc
      (by show _ ≤ (F.place (.inr z)).2.2; linarith)
      (by show (F.place (.inr z)).2.2 ≤ _; linarith)]
    rintro ⟨⟨h4, -⟩, -⟩
    have h4 : 0 < -(F.place (.inr z)).1 := h4
    linarith

/-- Different marks are at different places. -/
theorem IsClosedMarks.place_injective (h : IsClosedMarks M c) : Function.Injective G.place :=
  fun y y' e => c.mark₁_injective (planePoint_mark_injective M (by
    simp only [h.planePoint_mark₁, e]))

section Agree

variable {R : G.diagram.Mark → G'.diagram.Mark → Prop} {U V : Set (ℝ × ℝ)}

/-- Where two frames agree, their marks are matched. -/
theorem isMarkMatching_of_agreeOff (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hV : V ⊆ F.rectangle) (hR : AgreeOff G G' R U V) : IsMarkMatching R where
  right_unique y z z' h1 h2 :=
    h'.place_injective (((hR.1 _ _).1 h1).1.symm.trans ((hR.1 _ _).1 h2).1)
  left_unique y y' z h1 h2 :=
    h.place_injective (((hR.1 _ _).1 h1).1.trans ((hR.1 _ _).1 h2).1.symm)
  boundary q := (hR.1 _ _).2 ⟨(h.place_boundaryMark q).trans (h'.place_boundaryMark q).symm,
    fun h1 => proj_mirrorPlace_notMem F (.inl q) (hV (by rwa [h.place_boundaryMark] at h1))⟩

/-- Where two frames agree, the closed frames have the same marks. -/
theorem marksMatchedOff (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hV : V ⊆ F.rectangle) (hR : AgreeOff G G' R U V) (hR' : IsMarkMatching R) :
    MarksMatchedOff M M' (c.matchMarks c' hR') (planeEquiv '' V) := by
  have h0 : ∀ p, planeEquiv p ∈ planeEquiv '' V ↔ p ∈ V := fun p =>
    planeEquiv.injective.mem_set_image
  have h1 : ∀ x, planePoint K (M.mark (M.linkIndex x)) ∉ planeEquiv '' V →
      ∃ x', c.Related c' R x x' ∧ planePoint K (M.mark (M.linkIndex x)) =
        planePoint K' (M'.mark (M'.linkIndex x')) := by
    intro x hx
    rcases c.exists_mark x with ⟨z, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨c'.mark₀ z, Or.inl ⟨z, rfl, rfl⟩, by rw [h.planePoint_mark₀, h'.planePoint_mark₀]⟩
    · rw [h.planePoint_mark₁, h0] at hx
      obtain ⟨y', hy⟩ := hR.2.1 y hx
      exact ⟨c'.mark₁ y', Or.inr ⟨y, y', hy, rfl, rfl⟩, by
        rw [h.planePoint_mark₁, h'.planePoint_mark₁, ((hR.1 _ _).1 hy).1]⟩
  refine ⟨fun x x' => ?_, fun x hx => ?_, fun x' hx => ?_⟩
  · rw [ClosureDatum.mem_matchMarks]
    constructor
    · rintro (⟨z, rfl, rfl⟩ | ⟨y, y', hy, rfl, rfl⟩)
      · rw [h.planePoint_mark₀, h'.planePoint_mark₀, h0]
        exact ⟨rfl, fun hz => proj_mirrorPlace_notMem F z (hV hz)⟩
      · rw [h.planePoint_mark₁, h'.planePoint_mark₁, h0]
        exact ⟨by rw [((hR.1 _ _).1 hy).1], ((hR.1 _ _).1 hy).2⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨x'', h4, h5⟩ := h1 x h3
      rwa [planePoint_mark_injective M' (h2.symm.trans h5)]
  · obtain ⟨x', h2, -⟩ := h1 x hx
    exact ⟨x', ClosureDatum.mem_matchMarks.2 h2⟩
  · rcases c'.exists_mark x' with ⟨z, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨c.mark₀ z, ClosureDatum.mem_matchMarks.2 (Or.inl ⟨z, rfl, rfl⟩)⟩
    · rw [h'.planePoint_mark₁, h0] at hx
      obtain ⟨x, hy⟩ := hR.2.2.1 y hx
      exact ⟨c.mark₁ x, ClosureDatum.mem_matchMarks.2 (Or.inr ⟨x, y, hy, rfl, rfl⟩)⟩

/-- If a frame has few marks over a region, so has the closed frame. -/
theorem IsClosedMarks.notMem_of_hasFewMarks (h : IsClosedMarks M c) (hV : V ⊆ F.rectangle)
    (hG : G.HasFewMarks V) {x : M.linkMarking.MarkVar × M.linkMarking.MarkVar}
    (hx : x ∈ M.linkMarking.linkArcs) :
    planePoint K (M.mark (M.linkIndex x.1)) ∉ planeEquiv '' V ∧
      planePoint K (M.mark (M.linkIndex x.2)) ∉ planeEquiv '' V := by
  rcases c.exists_arc hx with ⟨y, -, rfl⟩ | ⟨y, hy, rfl⟩
  · simp only [h.planePoint_mark₀, planeEquiv.injective.mem_set_image]
    exact ⟨fun hz => proj_mirrorPlace_notMem F _ (hV hz),
      fun hz => proj_mirrorPlace_notMem F _ (hV hz)⟩
  · simp only [h.planePoint_mark₁, planeEquiv.injective.mem_set_image]
    exact hG y hy

/-- Where two frames agree, the closed frames agree. -/
theorem marksAgreeOff (h : IsClosedMarks M c) (h' : IsClosedMarks M' c') (hU : U ⊆ F.rectangle)
    (hV : V ⊆ U) (hR : AgreeOff G G' R U V) (hR' : IsMarkMatching R) (hG : G.HasFewMarks V)
    (hG' : G'.HasFewMarks V) :
    MarksAgreeOff M M' (c.matchMarks c' hR') (planeEquiv '' U) (planeEquiv '' V) where
  toMarksMatchedOff := marksMatchedOff h h' (hV.trans hU) hR hR'
  exists_mark i θ hi := by
    obtain ⟨p, hp, e⟩ : K.link i θ ∈ toDiagramSpace '' (G.tangle.carrier ∪ exterior F.tangle) :=
      h.carrier_eq ▸ mem_iUnion.2 ⟨i, θ, rfl⟩
    have e1 : K.diagram i θ = planeEquiv (proj p) := by
      rw [K.isProjectionOf.1, ← e, TangleB.vertProj_toDiagramSpace]
    rw [e1, ← image_sdiff planeEquiv.injective, planeEquiv.injective.mem_set_image] at hi
    have hp' : p ∈ G.tangle.carrier := by
      refine hp.resolve_right fun hp => ?_
      obtain ⟨h1, h2⟩ := hU hi.1
      rcases exterior_notMem (hasRays F.isPlaced.1) hp h1.1.le with h3 | h3
      · exact absurd h2.1 h3.not_gt
      · exact absurd h2.2 h3.not_gt
    obtain ⟨y, hy⟩ := hR.2.2.2 p hp' hi
    refine ⟨M.linkIndex (c.mark₁ y), eq_of_planePoint_eq K
      (fun ⟨d, hd⟩ => M.ne_dart _ d hd.symm) ?_⟩
    rw [h.planePoint_mark₁, hy, planePoint_circlePoint, e1]
  notMem _ := h.notMem_of_hasFewMarks (hV.trans hU) hG
  notMem' _ := h'.notMem_of_hasFewMarks (hV.trans hU) hG'

/-- If a frame has one mark over a region, so has the closed frame. -/
theorem IsClosedMarks.existsUnique_mark (h : IsClosedMarks M c) (hV : V ⊆ F.rectangle)
    (hG : ∃! y, proj (G.place y) ∈ V) :
    ∃! x, planePoint K (M.mark (M.linkIndex x)) ∈ planeEquiv '' V := by
  obtain ⟨y, hy, hy'⟩ := hG
  refine ⟨c.mark₁ y, ?_, fun x hx => ?_⟩
  · simpa only [h.planePoint_mark₁, planeEquiv.injective.mem_set_image] using hy
  · rcases c.exists_mark x with ⟨z, rfl⟩ | ⟨y', rfl⟩
    · rw [h.planePoint_mark₀, planeEquiv.injective.mem_set_image] at hx
      exact absurd (hV hx) (proj_mirrorPlace_notMem F z)
    · rw [h.planePoint_mark₁, planeEquiv.injective.mem_set_image] at hx
      rw [hy' y' hx]

end Agree

end FurtherTheorems.TangleCobordism
