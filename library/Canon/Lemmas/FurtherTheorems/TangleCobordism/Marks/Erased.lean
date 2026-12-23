/-
Marks on the link of a frame of which one is erased.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame

/-!
# Erasing a mark on the link of a frame

A mark on the link of a frame is erased, next to another mark with no crossing between them.  The
marking of the code of the frame changes accordingly: the erased mark is identified with its
neighbour, and an arc between them disappears.

## Main definitions

* `FurtherTheorems.TangleCobordism.ErasesMark`: one mark is erased.

## Main results

* `FurtherTheorems.TangleCobordism.ErasesMark.markLocation_apply`: the marks stay where they are.
* `FurtherTheorems.TangleCobordism.ErasesMark.apply_markAt`: the marks next to the crossings.
* `FurtherTheorems.TangleCobordism.ErasesMark.mem_linkArcs_iff`: the arcs that remain.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

/-- Running on without a stop one comes to the next point directly or over the former stop. -/
theorem Runs.of_sdiff {Q : Type*} [AddAction ℝ Q] {S : Set Q} {e p q : Q}
    (h : Runs (S \ {e}) p q) (hp : p ∈ S \ {e}) : Runs S p q ∨ Runs S p e ∧ Runs S e q := by
  obtain ⟨δ, hδ, hq, h⟩ := h
  have key : ∀ {s t : ℝ}, s < t → t - s < δ → s +ᵥ p ≠ t +ᵥ p := fun hst ht he =>
    h _ ⟨sub_pos.2 hst, ht⟩ ((sub_vadd_of_eq he.symm).symm ▸ hp)
  by_cases he : ∃ θ ∈ Set.Ioo 0 δ, θ +ᵥ p = e
  · obtain ⟨θ, hθ, rfl⟩ := he
    refine Or.inr ⟨⟨θ, hθ.1, rfl, fun s hs h1 => ?_⟩, hq ▸ runs_of_lt hθ.2 fun s hs h1 => ?_⟩
    · exact h s ⟨hs.1, hs.2.trans hθ.2⟩ ⟨h1, key hs.2 (by linarith [hs.1, hθ.2])⟩
    · exact h s ⟨hθ.1.trans hs.1, hs.2⟩ ⟨h1, (key hs.1 (by linarith [hs.2, hθ.1])).symm⟩
  · exact Or.inl ⟨δ, hδ, hq, fun s hs h1 => h s hs ⟨h1, fun h2 => he ⟨s, hs, h2⟩⟩⟩

variable {X : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {ι ι' : Type*} [Finite ι]
  [Finite ι']

/-- Consecutive marks lie on one segment or component. -/
theorem markLocation_eq_of_mem_linkArcs (M : PlacedMarks (framePlacement K) ι)
    {x y : M.linkMarking.MarkVar} (h : (x, y) ∈ M.linkMarking.linkArcs) :
    M.linkMarking.markLocation y = M.linkMarking.markLocation x := by
  have h1 := M.mem_linkArcs_iff_runs.1 h
  rcases h2 : M.linkMarking.markLocation x with d | l
  · obtain ⟨hd, h3⟩ := M.markLocation_eq_inl_iff.1 h2
    exact M.markLocation_eq_inl_iff.2 ⟨hd, h3.trans (fun ⟨e, he⟩ => M.ne_dart _ e he.symm)
      (h1.mono Set.subset_union_left)⟩
  · obtain ⟨δ, -, h3, -⟩ := h1
    refine M.markLocation_eq_inr_iff.2 (Eq.trans ?_ (M.markLocation_eq_inr_iff.1 h2))
    rw [← h3]
    rfl

/-- A mark is the first one of one arc at most. -/
theorem eq_of_mem_linkArcs_left (M : PlacedMarks (framePlacement K) ι)
    {x y y' : M.linkMarking.MarkVar} (h : (x, y) ∈ M.linkMarking.linkArcs)
    (h' : (x, y') ∈ M.linkMarking.linkArcs) : y = y' :=
  M.linkIndex.injective (M.injective ((M.mem_linkArcs_iff_runs.1 h).right_unique
    (M.mem_linkArcs_iff_runs.1 h') (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)))

/-- A mark is the last one of one arc at most. -/
theorem eq_of_mem_linkArcs_right (M : PlacedMarks (framePlacement K) ι)
    {x x' y : M.linkMarking.MarkVar} (h : (x, y) ∈ M.linkMarking.linkArcs)
    (h' : (x', y) ∈ M.linkMarking.linkArcs) : x = x' :=
  M.linkIndex.injective (M.injective ((M.mem_linkArcs_iff_runs.1 h).left_unique
    (M.mem_linkArcs_iff_runs.1 h') (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)))

/-- The marks `M'` on the link of a frame are the marks `M` without the mark `y`, which is next to
the mark `x` with no crossing between them.  The map `ρ` sends `y` to `x` and keeps the other
marks. -/
structure ErasesMark (M : PlacedMarks (framePlacement K) ι) (M' : PlacedMarks (framePlacement K) ι')
    (ρ : M.linkMarking.MarkVar → M'.linkMarking.MarkVar) (x y : M.linkMarking.MarkVar) : Prop where
  ne : x ≠ y
  arc : (x, y) ∈ M.linkMarking.linkArcs ∨ (y, x) ∈ M.linkMarking.linkArcs
  apply_eq : ρ y = ρ x
  mark_apply : ∀ z ≠ y, M'.mark (M'.linkIndex (ρ z)) = M.mark (M.linkIndex z)
  exists_apply_eq : ∀ z', ∃ z ≠ y, ρ z = z'

namespace ErasesMark

variable {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K) ι'}
  {ρ : M.linkMarking.MarkVar → M'.linkMarking.MarkVar} {x y : M.linkMarking.MarkVar}
  (h : ErasesMark M M' ρ x y)
include h

/-- The other marks and the crossings remain. -/
theorem stops_eq : M'.stops = M.stops \ {M.mark (M.linkIndex y)} := by
  ext p
  constructor
  · rintro (⟨d, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Or.inl ⟨d, rfl⟩, fun h1 => M.ne_dart _ d h1.symm⟩
    · obtain ⟨z', rfl⟩ := M'.linkIndex.surjective i
      obtain ⟨z, hz, rfl⟩ := h.exists_apply_eq z'
      rw [h.mark_apply z hz]
      exact ⟨Or.inr ⟨_, rfl⟩, fun h1 => hz (M.linkIndex.injective (M.injective h1))⟩
  · rintro ⟨⟨d, rfl⟩ | ⟨i, rfl⟩, h1⟩
    · exact Or.inl ⟨d, rfl⟩
    · obtain ⟨z, rfl⟩ := M.linkIndex.surjective i
      have hz : z ≠ y := fun h2 => h1 (congrArg (fun z => M.mark (M.linkIndex z)) h2)
      exact Or.inr ⟨_, h.mark_apply z hz⟩

/-- Running on without the erased mark. -/
theorem runs {p q : CirclePoint K.n} (h1 : Runs M.stops p q) : Runs M'.stops p q :=
  h1.mono (h.stops_eq ▸ Set.sdiff_subset)

/-- The erased mark is no stop any more. -/
theorem notMem_stops : M.mark (M.linkIndex y) ∉ M'.stops := by
  rw [h.stops_eq]
  exact fun h1 => h1.2 rfl

/-- Every mark stays on its segment or component. -/
theorem markLocation_apply (z : M.linkMarking.MarkVar) :
    M'.linkMarking.markLocation (ρ z) = M.linkMarking.markLocation z := by
  have key : ∀ z ≠ y, M'.linkMarking.markLocation (ρ z) = M.linkMarking.markLocation z := by
    intro z hz
    rcases h1 : M.linkMarking.markLocation z with d | l
    · rw [M'.markLocation_eq_inl_iff, h.mark_apply z hz]
      exact M.markLocation_eq_inl_iff.1 h1
    · rw [M'.markLocation_eq_inr_iff, h.mark_apply z hz]
      exact M.markLocation_eq_inr_iff.1 h1
  by_cases hz : z = y
  · rw [hz, h.apply_eq, key x h.ne]
    exact h.arc.elim (fun h1 => (markLocation_eq_of_mem_linkArcs M h1).symm)
      (markLocation_eq_of_mem_linkArcs M)
  · exact key z hz

/-- The marks next to the crossings. -/
theorem apply_markAt (d : X.1.Dart) : ρ (M.linkMarking.markAt d) = M'.linkMarking.markAt d := by
  apply M'.linkIndex.injective
  rcases hd : X.2.out d with _ | _
  · symm
    rw [M'.linkIndex_markAt_eq_iff_of_not_out hd]
    have h1 := (M.linkIndex_markAt_eq_iff_of_not_out hd).1 rfl
    by_cases hz : M.linkMarking.markAt d = y
    · rw [hz] at h1 ⊢
      rw [h.apply_eq, h.mark_apply x h.ne]
      rcases h.arc with h2 | h2
      · exact (h.runs (M.mem_linkArcs_iff_runs.1 h2)).trans h.notMem_stops (h.runs h1)
      · exact absurd ((M.mem_linkArcs_iff_runs.1 h2).right_unique h1 (Or.inr ⟨_, rfl⟩)
          (Or.inl ⟨.inl d, rfl⟩)) (M.ne_dart _ (.inl d))
    · rw [h.mark_apply _ hz]
      exact h.runs h1
  · symm
    rw [M'.linkIndex_markAt_eq_iff_of_out hd]
    have h1 := (M.linkIndex_markAt_eq_iff_of_out hd).1 rfl
    by_cases hz : M.linkMarking.markAt d = y
    · rw [hz] at h1 ⊢
      rw [h.apply_eq, h.mark_apply x h.ne]
      rcases h.arc with h2 | h2
      · exact absurd ((M.mem_linkArcs_iff_runs.1 h2).left_unique h1 (Or.inr ⟨_, rfl⟩)
          (Or.inl ⟨.inl d, rfl⟩)) (M.ne_dart _ (.inl d))
      · exact (h.runs h1).trans h.notMem_stops (h.runs (M.mem_linkArcs_iff_runs.1 h2))
    · rw [h.mark_apply _ hz]
      exact h.runs h1

/-- An arc between marks that become one is one of the two arcs between `x` and `y`. -/
theorem eq_or_eq {z w : M.linkMarking.MarkVar} (hzw : z ≠ w) (h1 : ρ z = ρ w) :
    z = x ∧ w = y ∨ z = y ∧ w = x := by
  have key : ∀ {z w}, z ≠ y → w ≠ y → ρ z = ρ w → z = w := fun hz hw h2 =>
    M.linkIndex.injective (M.injective (by rw [← h.mark_apply _ hz, ← h.mark_apply _ hw, h2]))
  by_cases hz : z = y
  · subst hz
    exact Or.inr ⟨rfl, key hzw.symm h.ne (h1.symm.trans h.apply_eq)⟩
  · by_cases hw : w = y
    · subst hw
      exact Or.inl ⟨key hz h.ne (h1.trans h.apply_eq), rfl⟩
    · exact absurd (key hz hw h1) hzw

variable {j : M.linkMarking.MarkVar × M.linkMarking.MarkVar} (hj : j ∈ M.linkMarking.linkArcs)
  (hj₁ : j.1 ≠ j.2) (hj₂ : ρ j.1 = ρ j.2)
include hj hj₁ hj₂

/-- The arcs that remain are those without the arc `j` between marks that become one. -/
theorem mem_linkArcs_iff {p : M'.linkMarking.MarkVar × M'.linkMarking.MarkVar} :
    p ∈ M'.linkMarking.linkArcs ↔
      ∃ q ∈ M.linkMarking.linkArcs, q ≠ j ∧ (ρ q.1, ρ q.2) = p := by
  obtain ⟨j₁, j₂⟩ := j
  constructor
  · intro hp
    obtain ⟨u', v'⟩ := p
    obtain ⟨u, hu, rfl⟩ := h.exists_apply_eq u'
    obtain ⟨v, hv, rfl⟩ := h.exists_apply_eq v'
    have h1 := M'.mem_linkArcs_iff_runs.1 hp
    rw [h.mark_apply u hu, h.mark_apply v hv, h.stops_eq] at h1
    rcases h1.of_sdiff ⟨Or.inr ⟨_, rfl⟩, fun h2 => hu (M.linkIndex.injective (M.injective h2))⟩
      with h2 | ⟨h2, h3⟩
    · refine ⟨(u, v), M.mem_linkArcs_iff_runs.2 h2, ?_, rfl⟩
      rintro ⟨⟩
      rcases h.eq_or_eq hj₁ hj₂ with ⟨-, h3⟩ | ⟨h3, -⟩
      exacts [hv h3, hu h3]
    · have h2 := M.mem_linkArcs_iff_runs.2 h2
      have h3 := M.mem_linkArcs_iff_runs.2 h3
      rcases h.eq_or_eq hj₁ hj₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨_, h3, fun h4 => hj₁ (congrArg Prod.fst h4).symm, ?_⟩
        rw [h.apply_eq, eq_of_mem_linkArcs_right M hj h2]
      · refine ⟨_, h2, fun h4 => hu (congrArg Prod.fst h4), ?_⟩
        rw [h.apply_eq, eq_of_mem_linkArcs_left M hj h3]
  · rintro ⟨⟨u, v⟩, hq, hqj, rfl⟩
    have h1 := M.mem_linkArcs_iff_runs.1 hq
    have hj' := M.mem_linkArcs_iff_runs.1 hj
    rw [M'.mem_linkArcs_iff_runs]
    by_cases hu : u = y <;> by_cases hv : v = y
    · subst hu
      subst hv
      rcases h.eq_or_eq hj₁ hj₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (eq_of_mem_linkArcs_right M hj hq) h.ne
      · exact absurd (eq_of_mem_linkArcs_left M hj hq) h.ne
    · subst hu
      rw [h.apply_eq, h.mark_apply x h.ne, h.mark_apply v hv]
      rcases h.eq_or_eq hj₁ hj₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (h.runs hj').trans h.notMem_stops (h.runs h1)
      · exact absurd (by rw [eq_of_mem_linkArcs_left M hj hq]) hqj
    · subst hv
      rw [h.apply_eq, h.mark_apply x h.ne, h.mark_apply u hu]
      rcases h.eq_or_eq hj₁ hj₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by rw [eq_of_mem_linkArcs_right M hj hq]) hqj
      · exact (h.runs h1).trans h.notMem_stops (h.runs hj')
    · rw [h.mark_apply u hu, h.mark_apply v hv]
      exact h.runs h1

/-- Different arcs remain different. -/
theorem eq_of_apply_fst_eq {q q' : M.linkMarking.MarkVar × M.linkMarking.MarkVar}
    (hq : q ∈ M.linkMarking.linkArcs) (hq' : q' ∈ M.linkMarking.linkArcs) (hqj : q ≠ j)
    (hqj' : q' ≠ j) (h1 : ρ q.1 = ρ q'.1) : q = q' := by
  have key : q.1 = q'.1 := by
    by_contra h2
    rcases h.eq_or_eq hj₁ hj₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases h.eq_or_eq h2 h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact hqj (Prod.ext (h5.trans h3.symm) (eq_of_mem_linkArcs_left M hq (h5.trans h3.symm ▸ hj)))
    · exact hqj' (Prod.ext (h6.trans h3.symm)
        (eq_of_mem_linkArcs_left M hq' (h6.trans h3.symm ▸ hj)))
    · exact hqj' (Prod.ext (h6.trans h3.symm)
        (eq_of_mem_linkArcs_left M hq' (h6.trans h3.symm ▸ hj)))
    · exact hqj (Prod.ext (h5.trans h3.symm) (eq_of_mem_linkArcs_left M hq (h5.trans h3.symm ▸ hj)))
  exact Prod.ext key (eq_of_mem_linkArcs_left M hq (key ▸ hq'))

end ErasesMark

end FurtherTheorems.TangleCobordism
