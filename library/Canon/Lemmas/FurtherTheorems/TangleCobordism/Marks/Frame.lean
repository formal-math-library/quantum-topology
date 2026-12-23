/-
Marks placed on the link of a frame.
-/
import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.GaussDiagram.Parity
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Placed
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Marks placed on the link of a frame

A frame places an oriented code on the components of a link.  Marks placed on these components away
from the crossings give a marking of the code.

## Main definitions

* `FurtherTheorems.TangleCobordism.linkPoint`: the points of the components of a link.
* `FurtherTheorems.TangleCobordism.framePlacement`: the code of a frame placed on them.
-/

open KhovanovRozansky Diagram

namespace FurtherTheorems.TangleCobordism

/-- The points of `n` circles of length `2π`. -/
abbrev CirclePoint (n : ℕ) : Type := Σ _ : Fin n, AddCircle (2 * Real.pi)

/-- The point of parameter `θ` of the circle with the number `i`. -/
noncomputable def circlePoint {n : ℕ} (i : Fin n) (θ : ℝ) : CirclePoint n := ⟨i, θ⟩

/-- Points of the circles are equal when their parameters differ by full turns. -/
theorem circlePoint_eq_iff {n : ℕ} {i j : Fin n} {s t : ℝ} :
    circlePoint i s = circlePoint j t ↔ SameParam i j s t := by
  simp only [circlePoint, Sigma.mk.injEq, SameParam]
  refine and_congr_right fun h => ?_
  subst h
  rw [heq_iff_eq, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- Running along a circle. -/
theorem vadd_circlePoint {n : ℕ} (i : Fin n) (θ s : ℝ) :
    θ +ᵥ circlePoint i s = circlePoint i (s + θ) := by
  rw [add_comm]
  rfl

/-- Every point of the circles has a parameter. -/
theorem exists_circlePoint_eq {n : ℕ} (x : CirclePoint n) : ∃ i θ, circlePoint i θ = x := by
  obtain ⟨i, u⟩ := x
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨i, θ, rfl⟩

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)

/-- The place of a dart of the code of a frame. -/
noncomputable def dartPoint : (TangleB.PD.ofLinkCode X.1).Dart → CirclePoint F.n
  | .inl d => circlePoint (F.comp d) (F.par d)
  | .inr p => isEmptyElim p

/-- The places of the darts are the points of the link over the crossings. -/
theorem circlePoint_mem_range_iff {i : Fin F.n} {θ : ℝ} :
    circlePoint i θ ∈ Set.range (dartPoint F) ↔ F.diagram i θ ∈ F.diagram.crossings := by
  constructor
  · rintro ⟨d | p, h⟩
    · rw [← F.diagram.apply_eq_of_sameParam (circlePoint_eq_iff.1 h)]
      exact F.isMarking.apply_mem_crossings d
    · exact isEmptyElim p
  · intro h
    obtain ⟨d, rfl, h1, -⟩ := F.isMarking.exists_out_dart h
    exact ⟨.inl d, circlePoint_eq_iff.2 ⟨rfl, h1⟩⟩

/-- The code of a frame placed on the components of its link. -/
noncomputable def framePlacement : Placement (linkOrientation X.1 X.2) (CirclePoint F.n) where
  dart := dartPoint F
  dart_inj := by
    rintro (d | p) (d' | p') hd hd' h
    · exact congrArg _ (PD.marking_injective F.isMarking.1 F.isMarking.2.1 F.isMarking.bijOn
        (circlePoint_eq_iff.1 h) (hd.trans hd'.symm))
    all_goals first | exact isEmptyElim p | exact isEmptyElim p'
  dart_boundary p := isEmptyElim p
  runs := by
    rintro (d | p) hd
    · obtain ⟨δ, hδ, h1, h2⟩ := F.isMarking.2.2.2.2.2.1 d hd
      refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
      · exact (vadd_circlePoint _ _ _).trans (circlePoint_eq_iff.2 h1.symm)
      · show θ +ᵥ circlePoint _ _ ∉ _
        rw [vadd_circlePoint, circlePoint_mem_range_iff]
        exact h2 θ hθ
    · exact isEmptyElim p
  loop l := circlePoint (F.loop l) 0
  period _ := 2 * Real.pi
  period_pos _ := Real.two_pi_pos
  vadd_loop_iff l l' θ := by
    rw [vadd_circlePoint, circlePoint_eq_iff, SameParam, zero_add, sub_zero]
    refine and_congr_left fun _ => ?_
    rw [← Subtype.ext_iff, F.loop.injective.eq_iff]
  vadd_loop_ne l θ d h := by
    rw [vadd_circlePoint] at h
    exact (F.loop l).2 _ ((circlePoint_mem_range_iff F).1 ⟨d, h.symm⟩)

/-- A point of the link of a frame is met on the way from a crossing to the next one, or it lies on
a component without crossings. -/
theorem exists_runs_dartPoint (i : Fin F.n) (θ : ℝ) :
    (∃ d, X.2.out d = true ∧
      Runs (Set.range (dartPoint F)) (dartPoint F (.inl d)) (circlePoint i θ)) ∨
        ∃ l, (F.loop l : Fin F.n) = i := by
  by_cases hi : ∀ t, F.diagram i t ∉ F.diagram.crossings
  · exact Or.inr ⟨F.loop.symm ⟨i, hi⟩, by simp⟩
  · left
    push Not at hi
    obtain ⟨t, ht⟩ := hi
    obtain ⟨d₀, h₀, -, h₀'⟩ := F.isMarking.exists_out_dart ht
    have := Fact.mk Real.two_pi_pos
    let f (d : X.1.Dart) : ℝ :=
      AddCircle.equivIoc (2 * Real.pi) 0 ((θ - F.par d : ℝ) : AddCircle (2 * Real.pi))
    have hf : ∀ d, f d ∈ Set.Ioc 0 (0 + 2 * Real.pi) := fun d =>
      (AddCircle.equivIoc (2 * Real.pi) 0 ((θ - F.par d : ℝ) : AddCircle (2 * Real.pi))).2
    obtain ⟨d, ⟨hd, hd'⟩, hmin⟩ := Set.exists_min_image {d | F.comp d = i ∧ X.2.out d = true} f
      (Set.toFinite _) ⟨d₀, h₀, h₀'⟩
    subst hd
    have h0 : (f d : AddCircle (2 * Real.pi)) = ((θ - F.par d : ℝ) : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_equivIoc
    refine ⟨d, hd', f d, (hf d).1, ?_, fun s hs h => ?_⟩
    · show f d +ᵥ circlePoint _ _ = _
      rw [vadd_circlePoint]
      show (⟨_, _⟩ : CirclePoint F.n) = ⟨_, _⟩
      rw [AddCircle.coe_add, h0, ← AddCircle.coe_add, add_sub_cancel]
    · change s +ᵥ circlePoint _ _ ∈ _ at h
      rw [vadd_circlePoint, circlePoint_mem_range_iff] at h
      obtain ⟨d', h1, ⟨z, h2⟩, h3⟩ := F.isMarking.exists_out_dart h
      refine absurd (hmin d' ⟨h1, h3⟩) (not_le.2 ?_)
      have h4 : ((θ - F.par d' : ℝ) : AddCircle (2 * Real.pi)) = ((f d - s : ℝ) : AddCircle _) := by
        rw [AddCircle.coe_sub _ (f d), h0, ← AddCircle.coe_sub, ← sub_eq_zero, ← AddCircle.coe_sub,
          AddCircle.coe_eq_zero_iff]
        exact ⟨-z, by rw [zsmul_eq_mul]; push_cast; linarith⟩
      show (AddCircle.equivIoc (2 * Real.pi) 0 _ : ℝ) < f d
      rw [h4, AddCircle.equivIoc_coe_of_mem]
      · linarith [hs.1]
      · exact ⟨by linarith [hs.2], by linarith [hs.1, (hf d).2]⟩

/-- Marks on the link of a frame, different and away from the crossings, with at least one mark on
the way from each crossing to the next one. -/
def frameMarks {ι : Type*} (mark : ι → CirclePoint F.n) (hinj : Function.Injective mark)
    (hcr : ∀ i, mark i ∉ Set.range (dartPoint F))
    (hseg : ∀ d, X.2.out d = true →
      ∃ i, Runs (Set.range (dartPoint F)) (dartPoint F (.inl d)) (mark i)) :
    PlacedMarks (framePlacement F) ι where
  mark := mark
  injective := hinj
  ne_dart i d h := hcr i ⟨d, h.symm⟩
  exists_place i := by
    obtain ⟨k, θ, h⟩ := exists_circlePoint_eq (mark i)
    rw [← h]
    rcases exists_runs_dartPoint F k θ with ⟨d, hd, h1⟩ | ⟨l, rfl⟩
    · exact Or.inl ⟨.inl d, hd, h1⟩
    · exact Or.inr ⟨l, θ, (vadd_circlePoint _ _ _).trans (by rw [zero_add])⟩
  exists_mark := by
    rintro (d | p) hd - -
    · exact hseg d hd
    · exact isEmptyElim p

variable {F} {ι : Type*} [Finite ι] (M : PlacedMarks (framePlacement F) ι)

namespace PlacedMarks

/-- The marking of an oriented link code given by marks on the link of a frame. -/
noncomputable def linkMarking : LinkMarking X := M.marking

/-- Its marks are the given ones. -/
noncomputable def linkIndex : M.linkMarking.MarkVar ≃ ι := M.index.trans (Equiv.emptySum _ _)

/-- A mark of the marking is a given one, as there are no end points. -/
theorem linkIndex_eq_iff {y : M.linkMarking.MarkVar} {i : ι} :
    M.linkIndex y = i ↔ M.index y = Sum.inr i := by
  show Equiv.emptySum _ _ (M.index y) = i ↔ _
  generalize M.index y = x
  rcases x with p | j
  · exact isEmptyElim p
  · simp

/-- The mark next to a dart along which the link leaves a crossing is the one to which one comes
first. -/
theorem linkIndex_markAt_eq_iff_of_out {d : X.1.Dart} (hd : X.2.out d = true) {i : ι} :
    M.linkIndex (M.linkMarking.markAt d) = i ↔
      Runs M.stops (dartPoint F (.inl d)) (M.mark i) :=
  M.linkIndex_eq_iff.trans (M.index_nearMark_eq_iff_of_out hd)

/-- The mark next to a dart along which the link arrives at a crossing is the one from which one
comes first to that crossing. -/
theorem linkIndex_markAt_eq_iff_of_not_out {d : X.1.Dart} (hd : X.2.out d = false) {i : ι} :
    M.linkIndex (M.linkMarking.markAt d) = i ↔
      Runs M.stops (M.mark i) (dartPoint F (.inl d)) :=
  M.linkIndex_eq_iff.trans (M.index_nearMark_eq_iff_of_not_out hd)

/-- The arcs lead from each mark to the one to which one comes first. -/
theorem mem_linkArcs_iff_runs {y z : M.linkMarking.MarkVar} : (y, z) ∈ M.linkMarking.linkArcs ↔
    Runs M.stops (M.mark (M.linkIndex y)) (M.mark (M.linkIndex z)) := by
  refine M.mem_arcs_iff_runs.trans ((and_iff_left fun p => isEmptyElim p).trans ?_)
  rw [M.linkIndex_eq_iff.1 (rfl : M.linkIndex y = _),
    M.linkIndex_eq_iff.1 (rfl : M.linkIndex z = _)]
  rfl

/-- The place of a mark of the marking is that of the given mark. -/
theorem markLocation_eq (y : M.linkMarking.MarkVar) :
    M.linkMarking.markLocation y = Sum.map
      (fun e => e.1.elim id fun p => isEmptyElim p) id (M.places.loc (M.linkIndex y)) := by
  rcases y with p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩
  · exact isEmptyElim p
  · have h : M.linkIndex (.inr (.inl ⟨⟨.inl d, hd⟩, r⟩)) = M.places.segmentEquiv ⟨.inl d, hd⟩ r :=
      rfl
    rw [h, (M.places.segmentEquiv ⟨.inl d, hd⟩ r).2]
    rfl
  · exact (IsEmpty.false p).elim
  · have h : M.linkIndex (.inr (.inr ⟨l, r⟩)) = M.places.loopEquiv l r := rfl
    rw [h, (M.places.loopEquiv l r).2]
    rfl

/-- A mark is placed on the segment that starts at a dart when one meets it on the way from that
crossing to the next one. -/
theorem markLocation_eq_inl_iff {y : M.linkMarking.MarkVar} {d : X.1.Dart} :
    M.linkMarking.markLocation y = .inl d ↔ X.2.out d = true ∧
      Runs (Set.range (dartPoint F)) (dartPoint F (.inl d)) (M.mark (M.linkIndex y)) := by
  rw [M.markLocation_eq]
  constructor
  · intro h
    rcases h1 : M.places.loc (M.linkIndex y) with ⟨d' | p, hd⟩ | l
    · rw [h1] at h
      obtain rfl : d' = d := Sum.inl.inj h
      exact ⟨hd, M.loc_eq_inl_iff.1 h1⟩
    · exact isEmptyElim p
    · rw [h1] at h
      simp at h
  · rintro ⟨hd, h⟩
    rw [(M.loc_eq_inl_iff (e := ⟨.inl d, hd⟩)).2 h]
    rfl

/-- A mark is placed on a component without crossings when it is a point of that component. -/
theorem markLocation_eq_inr_iff {y : M.linkMarking.MarkVar} {l : Fin X.1.loops} :
    M.linkMarking.markLocation y = .inr l ↔ (M.mark (M.linkIndex y)).1 = F.loop l := by
  have h2 : M.places.loc (M.linkIndex y) = .inr l ↔ (M.mark (M.linkIndex y)).1 = F.loop l := by
    rw [M.loc_eq_inr_iff]
    constructor
    · rintro ⟨θ, h⟩
      rw [← h]
      rfl
    · intro h
      obtain ⟨k, θ, h1⟩ := exists_circlePoint_eq (M.mark (M.linkIndex y))
      rw [← h1] at h ⊢
      obtain rfl : k = F.loop l := h
      exact ⟨θ, (vadd_circlePoint _ _ _).trans (by rw [zero_add])⟩
  rw [M.markLocation_eq, ← h2]
  rcases M.places.loc (M.linkIndex y) with e | l' <;> simp

/-- A component without crossings on which a mark is placed is marked. -/
theorem linkMarking_loopMarks_pos {i : ι} {l : Fin X.1.loops} (h : (M.mark i).1 = F.loop l) :
    0 < M.linkMarking.loopMarks l := by
  obtain ⟨k, θ, h1⟩ := exists_circlePoint_eq (M.mark i)
  rw [← h1] at h
  obtain rfl : k = F.loop l := h
  exact M.loopMarks_pos (θ := θ) (((vadd_circlePoint _ _ _).trans (by rw [zero_add])).trans h1)

end PlacedMarks

end FurtherTheorems.TangleCobordism
