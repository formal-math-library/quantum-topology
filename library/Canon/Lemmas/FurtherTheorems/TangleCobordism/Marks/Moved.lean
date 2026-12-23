/-
The matching of the marks of two closed frames that a map of the plane moves into each other.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Matched

/-!
# The marks of a closed frame that is moved in the plane

An injective map of the plane that fixes the points outside the rectangle of a frame moves the marks
of a second frame to those of a third one.  If both are closed by the mirror image of the first
frame, it moves the marks of the closed frames.

## Main results

* `FurtherTheorems.TangleCobordism.isMarkMatching_of_moved`: the marks are matched.
* `FurtherTheorems.TangleCobordism.mem_matchMarks_iff_of_moved`: so are the marks of the closed frames.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

open TangleB (proj planeEquiv)

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G G' : Frame ε}
  {X Y : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {K' : Knot.Frame Y} {ι ι' : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement K) ι}
  {M' : PlacedMarks (framePlacement K') ι'} {c : ClosureDatum F.diagram G.diagram M.linkMarking}
  {c' : ClosureDatum F.diagram G'.diagram M'.linkMarking}
  {R : G.diagram.Mark → G'.diagram.Mark → Prop} {g : ℝ × ℝ → ℝ × ℝ}

/-- Different marks are drawn at different places. -/
theorem IsClosedMarks.proj_place_injective (h : IsClosedMarks M c) :
    Function.Injective fun y => proj (G.place y) := fun y y' e =>
  c.mark₁_injective (planePoint_mark_injective M (by
    simp only [h.planePoint_mark₁]
    exact congrArg planeEquiv e))

variable (h : IsClosedMarks M c) (h' : IsClosedMarks M' c') (hF : ∀ p ∉ F.rectangle, g p = p)
  (hR : ∀ y y', R y y' ↔ proj (G'.place y') = g (proj (G.place y)))
include h h' hF hR

/-- An injective map of the plane matches the marks that it moves. -/
theorem isMarkMatching_of_moved (hg : Function.Injective g) : IsMarkMatching R where
  right_unique y z z' h1 h2 :=
    h'.proj_place_injective (((hR _ _).1 h1).trans ((hR _ _).1 h2).symm)
  left_unique y y' z h1 h2 :=
    h.proj_place_injective (hg (((hR _ _).1 h1).symm.trans ((hR _ _).1 h2)))
  boundary q := by
    rw [hR, h.place_boundaryMark, h'.place_boundaryMark]
    exact (hF _ (proj_mirrorPlace_notMem F (.inl q))).symm

/-- The marks of the closed frames are matched when the map moves one to the other. -/
theorem mem_matchMarks_iff_of_moved (hR' : IsMarkMatching R) (h₁ : ∀ y, ∃ y', R y y')
    {x : M.linkMarking.MarkVar} {x' : M'.linkMarking.MarkVar} :
    x' ∈ c.matchMarks c' hR' x ↔ planePoint K' (M'.mark (M'.linkIndex x')) =
      planeEquiv (g (planeEquiv.symm (planePoint K (M.mark (M.linkIndex x))))) := by
  have key : ∀ x, ∃ x', c.Related c' R x x' ∧ planePoint K' (M'.mark (M'.linkIndex x')) =
      planeEquiv (g (planeEquiv.symm (planePoint K (M.mark (M.linkIndex x))))) := by
    intro x
    rcases c.exists_mark x with ⟨z, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨c'.mark₀ z, Or.inl ⟨z, rfl, rfl⟩, by
        rw [h.planePoint_mark₀, h'.planePoint_mark₀, ContinuousLinearEquiv.symm_apply_apply,
          hF _ (proj_mirrorPlace_notMem F z)]⟩
    · obtain ⟨y', hy⟩ := h₁ y
      exact ⟨c'.mark₁ y', Or.inr ⟨y, y', hy, rfl, rfl⟩, by
        rw [h.planePoint_mark₁, h'.planePoint_mark₁, ContinuousLinearEquiv.symm_apply_apply,
          (hR _ _).1 hy]⟩
  obtain ⟨x'', h2, h3⟩ := key x
  rw [ClosureDatum.mem_matchMarks, ← h3]
  constructor
  · intro h4
    rw [h4.right_unique hR' h2]
  · intro h4
    rwa [planePoint_mark_injective M' h4]

omit h h' hF hR in
/-- If every mark of a frame is matched, so is every mark of the closed frame. -/
theorem exists_mem_matchMarks (hR' : IsMarkMatching R) (h₁ : ∀ y, ∃ y', R y y')
    (x : M.linkMarking.MarkVar) : ∃ x', x' ∈ c.matchMarks c' hR' x := by
  rcases c.exists_mark x with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨c'.mark₀ z, ClosureDatum.mem_matchMarks.2 (Or.inl ⟨z, rfl, rfl⟩)⟩
  · obtain ⟨y', hy⟩ := h₁ y
    exact ⟨c'.mark₁ y', ClosureDatum.mem_matchMarks.2 (Or.inr ⟨y, y', hy, rfl, rfl⟩)⟩

omit h h' hF hR in
/-- If every mark of the second frame is matched, so is every mark of the second closed frame. -/
theorem exists_mem_matchMarks' (hR' : IsMarkMatching R) (h₁ : ∀ y', ∃ y, R y y')
    (x' : M'.linkMarking.MarkVar) : ∃ x, x' ∈ c.matchMarks c' hR' x := by
  rcases c'.exists_mark x' with ⟨z, rfl⟩ | ⟨y', rfl⟩
  · exact ⟨c.mark₀ z, ClosureDatum.mem_matchMarks.2 (Or.inl ⟨z, rfl, rfl⟩)⟩
  · obtain ⟨y, hy⟩ := h₁ y'
    exact ⟨c.mark₁ y, ClosureDatum.mem_matchMarks.2 (Or.inr ⟨y, y', hy, rfl, rfl⟩)⟩

end FurtherTheorems.TangleCobordism
