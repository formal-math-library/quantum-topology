/-
Cutting a marked link diagram into a tangle diagram and the mirror image of another one.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Closure
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame

/-!
# Cutting a marked link diagram

The link of a frame is the union of a tangle and the mirror image of another one, run backwards.
Marks on the two tangles, the end points in common, are marks on the link, and the marked link
diagram is the union of the two marked tangle diagrams.

## Main definitions

* `FurtherTheorems.TangleCobordism.CutFrame`: a frame cut into two tangle diagrams.
* `FurtherTheorems.TangleCobordism.CutFrame.marks`: the marks of the two tangles on the link.
* `FurtherTheorems.TangleCobordism.CutFrame.closureDarts`: the marked link diagram is the union of the
  marked tangle diagrams.
-/

open KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X : Σ P : Diagram.PD, P.Orientation}

/-- The frame `F` of a link is cut into a tangle diagram and the mirror image of another one.  Both
are placed on the link, the mirror image backwards, at disjoint sets of points.  From the end points
of the one at which it ends one comes to those of the other, and back at the others. -/
structure CutFrame (F : Knot.Frame X) (D₀ D₁ : MarkedCode ε) where
  /-- The two codes form that of the link. -/
  code : ClosureCode D₀.orientation D₁.orientation X
  /-- The mirror image on the link. -/
  outer : Placement D₀.orientation (Backwards (CirclePoint F.n))
  /-- The inside on the link. -/
  inner : Placement D₁.orientation (CirclePoint F.n)
  dart_outer : ∀ x, dartPoint F (.inl (code.dart₀ x)) = outer.dart (.inl x)
  dart_inner : ∀ x, dartPoint F (.inl (code.dart₁ x)) = inner.dart (.inl x)
  disjoint : ∀ x ∈ inner.points, x ∉ outer.points
  /-- Every component of the link has a point on one of the two diagrams. -/
  exists_point : ∀ i, ∃ θ, circlePoint i θ ∈ inner.points ∨ circlePoint i θ ∈ outer.points
  runs_end : ∀ q, D₁.orientation.out (.inr q) = false →
    Runs (inner.points ∪ outer.points) (inner.dart (.inr q)) (outer.dart (.inr q))
  runs_start : ∀ q, D₁.orientation.out (.inr q) = true →
    Runs (inner.points ∪ outer.points) (outer.dart (.inr q)) (inner.dart (.inr q))

/-- The marks of a marked diagram other than its end points. -/
abbrev InnerMark (D : MarkedCode ε) : Type :=
  (Σ e : {d : D.code.Dart // D.orientation.out d = true}, Fin (D.marking.marks e.1)) ⊕
    (Σ l : Fin D.code.loops, Fin (D.marking.loopMarks l))

namespace CutFrame

variable {F : Knot.Frame X} {D₀ D₁ : MarkedCode ε} (T : CutFrame F D₀ D₁)
  {p₀ : D₀.Mark → Backwards (CirclePoint F.n)} {p₁ : D₁.Mark → CirclePoint F.n}

/-- The places of the marks of the two diagrams on the link. -/
def place (p₀ : D₀.Mark → Backwards (CirclePoint F.n)) (p₁ : D₁.Mark → CirclePoint F.n) :
    D₁.Mark ⊕ InnerMark D₀ → CirclePoint F.n :=
  Sum.elim p₁ fun z => p₀ (.inr z)

/-- The points at which one stops on the link: the crossings and the marks. -/
def stops (p₀ : D₀.Mark → Backwards (CirclePoint F.n)) (p₁ : D₁.Mark → CirclePoint F.n) :
    Set (CirclePoint F.n) :=
  Set.range (dartPoint F) ∪ Set.range (place p₀ p₁)

/-- The crossings of the link are those of the two diagrams. -/
theorem mem_range_dartPoint {x : CirclePoint F.n} (hx : x ∈ Set.range (dartPoint F)) :
    (∃ y, T.inner.dart (.inl y) = x) ∨ ∃ y, T.outer.dart (.inl y) = x := by
  obtain ⟨d | q, rfl⟩ := hx
  · obtain ⟨y | y, rfl⟩ := T.code.bijective.2 d
    · exact Or.inr ⟨y, (T.dart_outer y).symm⟩
    · exact Or.inl ⟨y, (T.dart_inner y).symm⟩
  · exact isEmptyElim q

section Marks

variable (h₀ : T.outer.HasMarksAt D₀.marking p₀) (h₁ : T.inner.HasMarksAt D₁.marking p₁)
include h₀ h₁

/-- A stop is a point of one of the diagrams. -/
theorem stops_subset : stops p₀ p₁ ⊆ T.inner.points ∪ T.outer.points := by
  rintro x (hx | ⟨y | z, rfl⟩)
  · rcases T.mem_range_dartPoint hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inl (h₁.mem_points y)
  · exact Or.inr (h₀.mem_points _)

omit h₁ in
/-- On the inside one stops at its marks only. -/
theorem stops_inter_inner : stops p₀ p₁ ∩ T.inner.inside ⊆ Set.range p₁ := by
  rintro x ⟨hx | ⟨y | z, rfl⟩, hx'⟩
  · rcases T.mem_range_dartPoint hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact absurd ⟨_, rfl⟩ hx'.1
    · exact absurd (Or.inl ⟨_, rfl⟩) (T.disjoint _ (Or.inr hx'))
  · exact ⟨y, rfl⟩
  · exact absurd (h₀.mem_points _) (T.disjoint _ (Or.inr hx'))

omit h₀ in
/-- On the mirror image one stops at its marks only. -/
theorem stops_inter_outer : stops p₀ p₁ ∩ T.outer.inside ⊆ Set.range p₀ := by
  rintro x ⟨hx | ⟨y | z, rfl⟩, hx'⟩
  · rcases T.mem_range_dartPoint hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact absurd (Or.inr hx') (T.disjoint _ (Or.inl ⟨_, rfl⟩))
    · exact absurd ⟨_, rfl⟩ hx'.1
  · exact absurd (Or.inr hx') (T.disjoint _ (h₁.mem_points y))
  · exact ⟨_, rfl⟩

/-- One does not stop at the end points of the mirror image. -/
theorem outer_dart_notMem (q : Fin a ⊕ Fin b) : T.outer.dart (.inr q) ∉ stops p₀ p₁ := by
  rintro (hx | ⟨y | z, hx⟩)
  · rcases T.mem_range_dartPoint hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact T.disjoint _ (Or.inl ⟨_, hy⟩) (Or.inl ⟨_, rfl⟩)
    · simpa using T.outer.dart_boundary q _ hy
  · exact T.disjoint _ (h₁.mem_points y) (Or.inl ⟨_, hx.symm⟩)
  · exact (h₀.mem_inside z).1 ⟨_, hx.symm⟩

omit h₀ h₁ in
/-- The place on the link of a mark of the mirror image; its end points are those of the inside. -/
def outerPlace (T : CutFrame F D₀ D₁) (p₀ : D₀.Mark → Backwards (CirclePoint F.n)) :
    D₀.Mark → CirclePoint F.n :=
  Sum.elim (fun q => T.inner.dart (.inr q)) fun z => p₀ (.inr z)

/-- If one runs on from a mark of the mirror image, one also does so from its place on the link. -/
theorem runs_outerPlace_left {y : D₀.Mark} {w : CirclePoint F.n}
    (hy : ∀ q, y = D₀.marking.boundaryMark _ q → D₀.orientation.out (.inr q) = false)
    (h : Runs (stops p₀ p₁) (p₀ y) w) : Runs (stops p₀ p₁) (T.outerPlace p₀ y) w := by
  rcases y with q | z
  · have h1 := hy q rfl
    rw [out_boundary_eq D₀ D₁] at h1
    rw [show p₀ (.inl q) = _ from h₀.boundary q] at h
    exact ((T.runs_end q h1).mono (T.stops_subset h₀ h₁)).trans (T.outer_dart_notMem h₀ h₁ q) h
  · exact h

/-- If one comes to a mark of the mirror image, one also comes to its place on the link. -/
theorem runs_outerPlace_right {y : D₀.Mark} {w : CirclePoint F.n}
    (hy : ∀ q, y = D₀.marking.boundaryMark _ q → D₀.orientation.out (.inr q) = true)
    (h : Runs (stops p₀ p₁) w (p₀ y)) : Runs (stops p₀ p₁) w (T.outerPlace p₀ y) := by
  rcases y with q | z
  · have h1 := hy q rfl
    rw [out_boundary_eq D₀ D₁] at h1
    rw [show p₀ (.inl q) = _ from h₀.boundary q] at h
    exact h.trans (T.outer_dart_notMem h₀ h₁ q) ((T.runs_start q h1).mono (T.stops_subset h₀ h₁))
  · exact h

/-- On the mirror image a strand that leaves a crossing arrives at it on the link, from the mark
next to it. -/
theorem runs_outer_of_out {x : D₀.code.Crossing × ZMod 4}
    (hx : D₀.orientation.out (.inl x) = true) :
    Runs (stops p₀ p₁) (T.outerPlace p₀ (D₀.marking.nearMark _ (.inl x)))
      (T.outer.dart (.inl x)) := by
  refine T.runs_outerPlace_left h₀ h₁ (fun q hq => ?_)
    (runs_backwards_iff.1 (h₀.runs_nearMark_of_out (T.stops_inter_outer h₁) hx))
  rw [out_of_nearMark_eq D₀.marking D₀.orientation hq, hx]
  rfl

/-- On the mirror image a strand that arrives at a crossing leaves it on the link, to the mark next
to it. -/
theorem runs_outer_of_not_out {x : D₀.code.Crossing × ZMod 4}
    (hx : D₀.orientation.out (.inl x) = false) :
    Runs (stops p₀ p₁) (T.outer.dart (.inl x))
      (T.outerPlace p₀ (D₀.marking.nearMark _ (.inl x))) := by
  refine T.runs_outerPlace_right h₀ h₁ (fun q hq => ?_)
    (runs_backwards_iff.1 (h₀.runs_nearMark_of_not_out (T.stops_inter_outer h₁) hx))
  rw [out_of_nearMark_eq D₀.marking D₀.orientation hq, hx]
  rfl

/-- The arcs of the mirror image are run backwards on the link. -/
theorem runs_outer_of_mem_arcs {y z : D₀.Mark} (h : (y, z) ∈ D₀.arcs) :
    Runs (stops p₀ p₁) (T.outerPlace p₀ z) (T.outerPlace p₀ y) := by
  refine T.runs_outerPlace_left h₀ h₁ ?_ (T.runs_outerPlace_right h₀ h₁ ?_
    (runs_backwards_iff.1 (h₀.runs_of_mem_arcs (T.stops_inter_outer h₁) h)))
  · rintro q rfl
    exact out_of_mem_arcs_right D₀.marking D₀.orientation h
  · rintro q rfl
    exact out_of_mem_arcs D₀.marking D₀.orientation h

omit h₀ in
/-- The place on the link of a mark of the mirror image is that of a mark. -/
theorem exists_place_eq (y : D₀.Mark) : ∃ i, place p₀ p₁ i = T.outerPlace p₀ y := by
  rcases y with q | z
  · exact ⟨.inl (D₁.marking.boundaryMark _ q), h₁.boundary q⟩
  · exact ⟨.inr z, rfl⟩

omit h₁ in
/-- The place on the link of a mark of the mirror image lies on the same component. -/
theorem outerPlace_fst (y : D₀.Mark) :
    (T.outerPlace p₀ y).1 = (show CirclePoint F.n from p₀ y).1 := by
  rcases y with q | z
  · rw [show p₀ (.inl q) = _ from h₀.boundary q]
    rcases h : D₁.orientation.out (.inr q) with _ | _
    · obtain ⟨δ, -, e, -⟩ := T.runs_end q h
      rw [← e]
      rfl
    · obtain ⟨δ, -, e, -⟩ := T.runs_start q h
      exact (congrArg Sigma.fst e).symm
  · rfl

/-- The marks of the two diagrams, placed on the link. -/
noncomputable def marks : PlacedMarks (framePlacement F) (D₁.Mark ⊕ InnerMark D₀) :=
  frameMarks F (place p₀ p₁)
    (by
      rintro (y | z) (y' | z') h
      · exact congrArg Sum.inl (h₁.injective h)
      · have h : p₁ y = p₀ (.inr z') := h
        exact absurd (h ▸ h₀.mem_points _) (T.disjoint _ (h₁.mem_points y))
      · have h : p₀ (.inr z) = p₁ y' := h
        exact absurd (h ▸ h₀.mem_points (.inr z)) (T.disjoint _ (h₁.mem_points y'))
      · exact congrArg Sum.inr (Sum.inr.inj (h₀.injective h)))
    (fun i hi => by
      rcases T.mem_range_dartPoint hi with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases i with y | z
      · exact h₁.ne_dart y x hx.symm
      · exact T.disjoint _ (Or.inl ⟨_, hx⟩) (h₀.mem_points (.inr z))
      · exact T.disjoint _ (h₁.mem_points y) (Or.inl ⟨_, hx⟩)
      · exact h₀.ne_dart _ x hx.symm)
    (fun d hd => by
      have hS : Set.range (dartPoint F) ⊆ stops p₀ p₁ := Set.subset_union_left
      obtain ⟨x | x, rfl⟩ := T.code.bijective.2 d
      · have hx : D₀.orientation.out (.inl x) = false := by
          have h1 := (T.code.out₀ x).symm.trans hd
          simpa using h1
        obtain ⟨i, hi⟩ := T.exists_place_eq h₁ (D₀.marking.nearMark _ (.inl x))
        refine ⟨i, ?_⟩
        rw [hi]
        have h1 := (T.runs_outer_of_not_out h₀ h₁ hx).mono hS
        rwa [← T.dart_outer] at h1
      · have hx : D₁.orientation.out (.inl x) = true := (T.code.out₁ x).symm.trans hd
        refine ⟨.inl (D₁.marking.nearMark _ (.inl x)), ?_⟩
        have h1 := (h₁.runs_nearMark_of_out (T.stops_inter_inner h₀) hx).mono hS
        rwa [← T.dart_inner] at h1)

/-- A mark of the inside on the link. -/
noncomputable def mark₁ (y : D₁.Mark) : (T.marks h₀ h₁).linkMarking.MarkVar :=
  (T.marks h₀ h₁).linkIndex.symm (.inl y)

/-- A mark of the mirror image on the link. -/
noncomputable def mark₀ (y : D₀.Mark) : (T.marks h₀ h₁).linkMarking.MarkVar :=
  (T.marks h₀ h₁).linkIndex.symm (Sum.elim (fun q => .inl (D₁.marking.boundaryMark _ q)) .inr y)

/-- The place of a mark of the inside. -/
theorem mark_linkIndex_mark₁ (y : D₁.Mark) :
    (T.marks h₀ h₁).mark ((T.marks h₀ h₁).linkIndex (T.mark₁ h₀ h₁ y)) = p₁ y := by
  rw [mark₁, Equiv.apply_symm_apply]
  rfl

/-- The place of a mark of the mirror image. -/
theorem mark_linkIndex_mark₀ (y : D₀.Mark) :
    (T.marks h₀ h₁).mark ((T.marks h₀ h₁).linkIndex (T.mark₀ h₀ h₁ y)) = T.outerPlace p₀ y := by
  rw [mark₀, Equiv.apply_symm_apply]
  rcases y with q | z
  · exact h₁.boundary q
  · rfl

/-- The marked link diagram is the union of the marked tangle diagram inside and the mirror image of
the one outside. -/
noncomputable def closureDarts (hl₀ : ∀ l, 0 < D₀.marking.loopMarks l)
    (hl₁ : ∀ l, 0 < D₁.marking.loopMarks l) :
    ClosureDarts D₀ D₁ (T.marks h₀ h₁).linkMarking where
  toClosureCode := T.code
  mark₀ := T.mark₀ h₀ h₁
  mark₁ := T.mark₁ h₀ h₁
  mark₀_injective y y' h := by
    have h1 := (T.marks h₀ h₁).linkIndex.symm.injective h
    rcases y with q | z <;> rcases y' with q' | z'
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h1))
    · simp at h1
    · simp at h1
    · exact congrArg Sum.inr (Sum.inr.inj h1)
  mark₁_injective y y' h := Sum.inl.inj ((T.marks h₀ h₁).linkIndex.symm.injective h)
  exists_mark x := by
    rcases h : (T.marks h₀ h₁).linkIndex x with y | z
    · exact Or.inr ⟨y, ((T.marks h₀ h₁).linkIndex.symm_apply_eq).2 h.symm⟩
    · exact Or.inl ⟨.inr z, ((T.marks h₀ h₁).linkIndex.symm_apply_eq).2 h.symm⟩
  mark_eq_iff x y := by
    refine (T.marks h₀ h₁).linkIndex.symm.injective.eq_iff.trans ?_
    rcases x with q | z
    · constructor
      · exact fun h => ⟨q, rfl, (Sum.inl.inj h).symm⟩
      · rintro ⟨q', h, rfl⟩
        rw [Sum.inl.inj h]
        rfl
    · constructor
      · exact fun h => by simp at h
      · rintro ⟨q', h, rfl⟩
        simp [Marking.boundaryMark] at h
  markAt₀ x := by
    refine (T.marks h₀ h₁).linkIndex.injective ?_
    rcases hx : D₀.orientation.out (.inl x) with _ | _
    · have hd : X.2.out (T.code.dart₀ x) = true := (T.code.out₀ x).trans (by rw [hx]; rfl)
      rw [PlacedMarks.linkIndex_markAt_eq_iff_of_out _ hd, mark_linkIndex_mark₀, T.dart_outer]
      exact T.runs_outer_of_not_out h₀ h₁ hx
    · have hd : X.2.out (T.code.dart₀ x) = false := (T.code.out₀ x).trans (by rw [hx]; rfl)
      rw [PlacedMarks.linkIndex_markAt_eq_iff_of_not_out _ hd, mark_linkIndex_mark₀, T.dart_outer]
      exact T.runs_outer_of_out h₀ h₁ hx
  markAt₁ x := by
    refine (T.marks h₀ h₁).linkIndex.injective ?_
    rcases hx : D₁.orientation.out (.inl x) with _ | _
    · rw [PlacedMarks.linkIndex_markAt_eq_iff_of_not_out _ ((T.code.out₁ x).trans hx),
        mark_linkIndex_mark₁, T.dart_inner]
      exact h₁.runs_nearMark_of_not_out (T.stops_inter_inner h₀) hx
    · rw [PlacedMarks.linkIndex_markAt_eq_iff_of_out _ ((T.code.out₁ x).trans hx),
        mark_linkIndex_mark₁, T.dart_inner]
      exact h₁.runs_nearMark_of_out (T.stops_inter_inner h₀) hx
  arc₀ y z h := by
    rw [PlacedMarks.mem_linkArcs_iff_runs, mark_linkIndex_mark₀, mark_linkIndex_mark₀]
    exact T.runs_outer_of_mem_arcs h₀ h₁ h
  arc₁ y z h := by
    rw [PlacedMarks.mem_linkArcs_iff_runs, mark_linkIndex_mark₁, mark_linkIndex_mark₁]
    exact h₁.runs_of_mem_arcs (T.stops_inter_inner h₀) h
  marked₀ := hl₀
  marked₁ := hl₁
  marked l := by
    obtain ⟨i, hi⟩ : ∃ i, (place p₀ p₁ i).1 = F.loop l := by
      have hcr : ∀ {x : CirclePoint F.n} {d}, x.1 = F.loop l → x ≠ dartPoint F (.inl d) := by
        rintro x d hx rfl
        obtain ⟨i, θ, h1⟩ := exists_circlePoint_eq (dartPoint F (.inl d))
        rw [← h1] at hx
        obtain rfl : i = F.loop l := hx
        exact (F.loop l).2 θ ((circlePoint_mem_range_iff F).1 ⟨_, h1.symm⟩)
      obtain ⟨θ, h | h⟩ := T.exists_point (F.loop l)
      · obtain ⟨θ', ⟨y, hy⟩ | ⟨c, hc⟩⟩ := h₁.exists_vadd hl₁ h
        · exact ⟨.inl y, (congrArg Sigma.fst hy).symm⟩
        · rw [← T.dart_inner] at hc
          exact absurd hc (hcr rfl)
      · obtain ⟨θ', ⟨y, hy⟩ | ⟨c, hc⟩⟩ := h₀.exists_vadd hl₀ h
        · obtain ⟨i, hi⟩ := T.exists_place_eq (p₀ := p₀) h₁ y
          exact ⟨i, by rw [hi, T.outerPlace_fst h₀, ← hy]; rfl⟩
        · rw [← T.dart_outer] at hc
          exact absurd hc (hcr rfl)
    exact PlacedMarks.linkMarking_loopMarks_pos _ hi

end Marks

end CutFrame

end FurtherTheorems.TangleCobordism
