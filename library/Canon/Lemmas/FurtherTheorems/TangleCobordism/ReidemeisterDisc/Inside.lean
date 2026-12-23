/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Transport

/-!
# Marks in a region between crossings

Two marked links agree off a region of the plane, and over the interior of the region there are only
the marks that must be.  Each of these is then alone on its way from one crossing in the region to
the next one.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsAloneOver`: a mark is alone between two crossings in a region.

## Main results

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.exists_dart_of_mem`,
  `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.isAloneOver`: the way between the two crossings.
* `FurtherTheorems.TangleCobordism.PlacedMarks.eq_of_markLocation_eq`: there is no other mark.
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}

/-- The marks that are not matched are those over the region. -/
theorem MarksMatchedOff.eq_none_iff [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
    {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
    {V : Set (EuclideanSpace ℝ (Fin 2))} (h : MarksMatchedOff M M' τ V)
    {x : M.linkMarking.MarkVar} : τ x = none ↔ planePoint F (M.mark (M.linkIndex x)) ∈ V := by
  constructor
  · intro hx
    by_contra hV
    obtain ⟨y, hy⟩ := h.exists_mem x hV
    rw [hx] at hy
    exact Option.not_mem_none _ hy
  · exact fun hV => Option.eq_none_iff_forall_not_mem.2 fun y hy => ((h.mem_iff x y).1 hy).2 hV

/-- If a mark is both the first and the last one on the way from a crossing to the next one, there
is no other mark on this way. -/
theorem PlacedMarks.eq_of_markLocation_eq [Finite ι] (M : PlacedMarks (framePlacement F) ι)
    {d : X.1.Dart} {x w : M.linkMarking.MarkVar} (hd : X.2.out d = true)
    (h : M.linkMarking.markAt d = w) (h' : M.linkMarking.markAt (X.1.edge d) = w)
    (hx : M.linkMarking.markLocation x = .inl d) : x = w := by
  obtain ⟨-, δ, hδ, ex, hr⟩ := M.markLocation_eq_inl_iff.1 hx
  obtain ⟨δ₁, hδ₁, e₁, hr₁⟩ := (M.linkIndex_markAt_eq_iff_of_out hd).1 (congrArg M.linkIndex h)
  obtain ⟨δ₂, hδ₂, e₂, hr₂⟩ := (M.linkIndex_markAt_eq_iff_of_not_out
    (show X.2.out (X.1.edge d) = false by rw [X.2.out_edge, hd]; rfl)).1 (congrArg M.linkIndex h')
  have hmem : M.mark (M.linkIndex x) ∈ M.stops := Or.inr ⟨_, rfl⟩
  rcases lt_trichotomy δ δ₁ with hlt | rfl | hlt
  · exact absurd hmem (ex ▸ hr₁ δ ⟨hδ, hlt⟩)
  · exact M.linkIndex.injective (M.injective (ex.symm.trans e₁))
  · have ew : (δ - δ₁) +ᵥ M.mark (M.linkIndex w) = M.mark (M.linkIndex x) := by
      rw [← e₁, vadd_vadd, sub_add_cancel, ex]
    rcases lt_trichotomy (δ - δ₁) δ₂ with h1 | rfl | h1
    · exact absurd hmem (ew ▸ hr₂ _ ⟨by linarith, h1⟩)
    · exact absurd (ew.symm.trans e₂) (M.ne_dart _ (.inl (X.1.edge d)))
    · refine absurd ⟨.inl (X.1.edge d), ?_⟩ (hr (δ₂ + δ₁) ⟨by linarith, by linarith⟩)
      rw [← vadd_vadd, e₁, e₂]

/-- If one stays over a region of the plane on the way from a crossing to the next one, the strand
of the diagram between them is in the region. -/
theorem strand_subset {V : Set (EuclideanSpace ℝ (Fin 2))} {d : X.1.Dart} (hd : X.2.out d = true)
    (h : F.dartPoint d ∈ V) (h' : F.dartPoint (X.1.edge d) ∈ V)
    (hr : Runs (planePoint F ⁻¹' V)ᶜ (dartPoint F (.inl d)) (dartPoint F (.inl (X.1.edge d)))) :
    F.strand d ⊆ V := by
  have key : ∀ θ : ℝ, planePoint F (θ +ᵥ dartPoint F (.inl d)) =
      F.diagram (F.comp d) (F.par d + θ) := fun θ =>
    (congrArg _ (vadd_circlePoint _ _ _)).trans (planePoint_circlePoint F _ _)
  obtain ⟨δ, hδ, e, hr⟩ := hr
  rintro _ ⟨θ, hθ, rfl, hc⟩
  rw [if_pos hd, ← key]
  rcases hθ.eq_or_lt with rfl | hθ
  · rwa [zero_vadd, planePoint_dartPoint]
  · rcases lt_trichotomy θ δ with hlt | rfl | hlt
    · exact not_not.1 (hr θ ⟨hθ, hlt⟩)
    · rwa [e, planePoint_dartPoint]
    · refine absurd ?_ (hc δ ⟨hδ, hlt⟩)
      rw [if_pos hd, ← key, e, planePoint_dartPoint]
      exact F.isMarking.apply_mem_crossings _

/-- The mark is the only one on the way from some crossing to the next one, and this way lies over
the region `B` of the plane. -/
def IsAloneOver (F : Knot.Frame X) (m : LinkMarking X) (B : Set (EuclideanSpace ℝ (Fin 2)))
    (w : m.MarkVar) : Prop :=
  ∃ d, m.markLocation w = .inl d ∧ F.dartPoint d ∈ B ∧ F.strand d ⊆ B ∧
    ∀ v, m.markLocation v = .inl d → v = w

namespace MarkedLinksAgreeOff

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- A stop is a point at which one enters or leaves the region. -/
theorem mem_stops_of_mem (h : MarkedLinksAgreeOff M M' τ U V) (x : CirclePoint F.n)
    (hx : planePoint F x ∈ U \ V) : x ∈ M.stops := Or.inr (h.exists_mark x hx)

/-- Running from one stop to the next one inside the region. -/
theorem runs_of_mem (h : MarkedLinksAgreeOff M M' τ U V) {x y : CirclePoint F.n}
    (hxy : Runs M.stops x y) (hV : planePoint F x ∈ V ∨ planePoint F y ∈ V) :
    Runs (planePoint F ⁻¹' V)ᶜ x y ∧ planePoint F x ∈ U ∧ planePoint F y ∈ U :=
  ((hxy.off_or_inside h.isClosed h.isOpen h.subset h.mem_stops_of_mem).resolve_left
    fun h1 => hV.elim h1.2.1 h1.2.2).imp_left fun h1 => h1.mono subset_union_left

/-- A crossing that is drawn over the region is drawn over its interior. -/
theorem dartPoint_mem (h : MarkedLinksAgreeOff M M' τ U V) {d : X.1.Dart}
    (hd : planePoint F (dartPoint F (.inl d)) ∈ U) : F.dartPoint d ∈ V := by
  by_contra hV
  exact h.dartPoint_notMem hV (planePoint_dartPoint F d ▸ hd)

/-- A mark over the interior of the region at which no arc ends is the only one on the way from a
crossing to the next one, and on this way one stays over the interior of the region. -/
theorem exists_dart_of_mem (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) {w : M.linkMarking.MarkVar}
    (hw : planePoint F (M.mark (M.linkIndex w)) ∈ V) : ∃ d, X.2.out d = true ∧
      M.linkMarking.markAt d = w ∧ M.linkMarking.markAt (X.1.edge d) = w ∧ F.dartPoint d ∈ V ∧
      F.strand d ⊆ V := by
  obtain ⟨d, hd, h1⟩ : ∃ d, X.2.out d = true ∧ M.linkMarking.markAt d = w := by
    rcases exists_mem_arcs_right M.linkMarking (linkOrientation X.1 X.2) w with
      ⟨z, hz⟩ | h1 | ⟨p, -⟩
    · exact absurd hw (ha _ hz).2
    · exact h1
    · exact isEmptyElim p
  obtain ⟨e, he, h2⟩ : ∃ e, X.2.out e = false ∧ M.linkMarking.markAt e = w := by
    rcases exists_mem_arcs M.linkMarking (linkOrientation X.1 X.2) w with
      ⟨z, hz⟩ | h1 | ⟨p, -⟩
    · exact absurd hw (ha _ hz).1
    · exact h1
    · exact isEmptyElim p
  have r1 := (M.linkIndex_markAt_eq_iff_of_out hd).1 (congrArg M.linkIndex h1)
  have r2 := (M.linkIndex_markAt_eq_iff_of_not_out he).1 (congrArg M.linkIndex h2)
  have ho : X.2.out (X.1.edge d) = false := by
    rw [X.2.out_edge, hd]
    rfl
  obtain rfl : e = X.1.edge d := by
    refine dart_ext F (Runs.right_unique (S := range (dartPoint F))
      ((r1.mono subset_union_left).trans ?_ (r2.mono subset_union_left))
      ((framePlacement F).runs (.inl d) hd) ⟨_, rfl⟩ ⟨_, rfl⟩) (he.trans ho.symm)
    rintro ⟨q, hq⟩
    exact M.ne_dart _ q hq.symm
  obtain ⟨s1, u1, -⟩ := h.runs_of_mem r1 (Or.inr hw)
  obtain ⟨s2, -, u2⟩ := h.runs_of_mem r2 (Or.inl hw)
  exact ⟨d, hd, h1, h2, h.dartPoint_mem u1, strand_subset hd (h.dartPoint_mem u1)
    (h.dartPoint_mem u2) (s1.trans (not_not.2 hw) s2)⟩

/-- The marks that are not matched are alone on their ways between crossings, over the interior of
the region. -/
theorem isAloneOver (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) {w : M.linkMarking.MarkVar} (hw : τ w = none) :
    IsAloneOver F M.linkMarking V w := by
  obtain ⟨d, hd, h1, h2, h3, h4⟩ := h.exists_dart_of_mem ha (h.eq_none_iff.1 hw)
  exact ⟨d, M.markLocation_eq_inl_iff.2 ⟨hd, ((M.linkIndex_markAt_eq_iff_of_out hd).1
    (congrArg M.linkIndex h1)).mono subset_union_left⟩, h3, h4,
    fun v hv => M.eq_of_markLocation_eq hd h1 h2 hv⟩

end MarkedLinksAgreeOff

end FurtherTheorems.TangleCobordism
