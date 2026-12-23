/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Paths
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.RoundCircle

/-!
# Exchanged arcs in a region of the plane

Two marked links agree off a region of the plane.  In the region each of them consists of two arcs
without marks and crossings, which join four marks on the boundary in pairs, the second link in
other pairs than the first.  Since both links run through the four marks in the same direction, the
ends of the two arcs of the first link are exchanged.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsArcPair`: two arcs in a region.

## Main results

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.exists_isArcPair`: the arcs are exchanged.
* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.hasInside_two`: nothing but the arcs of the
  first link is not matched.
-/

open Set Function Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}

/-- If all crossings and marks are matched, and all arcs but two, which have four different marks at
their ends, two arcs are inside. -/
theorem hasInside_two {m : LinkMarking X} {m' : LinkMarking Y} {τ : m.MarkVar ≃. m'.MarkVar}
    {x : Fin 4 → m.MarkVar} (hx : Injective x) (hc : ∀ c, matchEnds τ (Sum.inl c) ≠ none)
    (hm : ∀ y, τ y ≠ none) (h3 : (x 3, x 0) ∈ m.linkArcs) (h1 : (x 1, x 2) ∈ m.linkArcs)
    (h : ∀ a, matchEnds τ (Sum.inr (Sum.inl a)) = none ↔
      m.linkArcs.get a = (x 3, x 0) ∨ m.linkArcs.get a = (x 1, x 2)) :
    (ofMarks τ).HasInside 0 2 0 ∧ (ofMarks τ).HasDistinctBoundary := by
  have hinj := List.nodup_iff_injective_get.1
    (List.Nodup.of_map _ (nodup_map_fst_arcs m (linkOrientation X.1 X.2)))
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 h3
  obtain ⟨b, hb⟩ := List.mem_iff_get.1 h1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun c => hc c.1 c.2⟩)
  · refine Nat.card_eq_two_iff.2 ⟨⟨a, (h a).2 (Or.inl ha)⟩, ⟨b, (h b).2 (Or.inr hb)⟩, fun hab => ?_,
      eq_univ_of_forall fun c => ((h c.1).1 c.2).imp
        (fun hc => Subtype.ext (hinj (hc.trans ha.symm)))
        fun hc => Subtype.ext (hinj (hc.trans hb.symm))⟩
    obtain rfl : a = b := congrArg Subtype.val hab
    exact hx.ne (by decide) (congrArg Prod.fst (ha.symm.trans hb))
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun y => hm y.1 y.2⟩)
  · have key : ∀ y r, matchEnds τ r = none → ∀ i : ℕ, (m.ends r)[i]? = some y → ∃ j, x j = y ∧
        r = Sum.inr (Sum.inl (![a, b, b, a] j)) ∧ i = ![1, 0, 1, 0] j := by
      rintro y (c | c | k) hr i hi
      · exact absurd hr (hc c)
      · have hi : ([(m.linkArcs.get c).1, (m.linkArcs.get c).2] : List m.MarkVar)[i]? = some y := hi
        rcases (h c).1 hr with hc | hc <;> rw [hc] at hi <;> rcases i with _ | _ | i
        · exact ⟨3, by simpa using hi, by rw [← hinj (hc.trans ha.symm)]; rfl, rfl⟩
        · exact ⟨0, by simpa using hi, by rw [← hinj (hc.trans ha.symm)]; rfl, rfl⟩
        · simp at hi
        · exact ⟨1, by simpa using hi, by rw [← hinj (hc.trans hb.symm)]; rfl, rfl⟩
        · exact ⟨2, by simpa using hi, by rw [← hinj (hc.trans hb.symm)]; rfl, rfl⟩
        · simp at hi
      · simp [LinkMarking.ends] at hi
    intro y _ r r' hr hr' i i' hi hi'
    obtain ⟨j, hj, rfl, rfl⟩ := key y r hr i hi
    obtain ⟨j', hj', rfl, rfl⟩ := key y r' hr' i' hi'
    obtain rfl := hx (hj.trans hj'.symm)
    exact ⟨rfl, rfl⟩

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- There is a stop from which one comes next to a given mark. -/
theorem exists_runs_mark (M : PlacedMarks (framePlacement F) ι) (x : M.linkMarking.MarkVar) :
    ∃ z ∈ M.stops, Runs M.stops z (M.mark (M.linkIndex x)) := by
  rcases exists_mem_arcs_right M.linkMarking (linkOrientation X.1 X.2) x with
    ⟨z, hz⟩ | ⟨d, hd, h⟩ | ⟨p, -⟩
  · exact ⟨_, Or.inr ⟨_, rfl⟩, M.mem_linkArcs_iff_runs.1 hz⟩
  · exact ⟨_, Or.inl ⟨.inl d, rfl⟩, (M.linkIndex_markAt_eq_iff_of_out hd).1 (congrArg _ h)⟩
  · exact isEmptyElim p

/-- If a link crosses the boundary of a region in marks, has no crossings over the region, and no
arc between consecutive marks has an end inside, there are no marks inside. -/
theorem stops_subset_of_notMem (hU : IsClosed U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hM : ∀ x, planePoint F x ∈ U \ V → x ∈ range M.mark) (hc : ∀ d, F.dartPoint d ∉ U)
    (h : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) : M.stops ⊆ planePoint F ⁻¹' Vᶜ := by
  have hd : ∀ d, planePoint F (dartPoint F d) ∉ U := by
    rintro (d | p)
    · exact planePoint_dartPoint F d ▸ hc d
    · exact isEmptyElim p
  rintro _ (⟨d, rfl⟩ | ⟨k, rfl⟩)
  · exact fun h1 => hd d (hVU h1)
  · obtain ⟨x, rfl⟩ := M.linkIndex.surjective k
    obtain ⟨z, ⟨d, rfl⟩ | ⟨k, rfl⟩, hz⟩ := exists_runs_mark M x
    · exact ((hz.off_or_inside hU hV hVU fun x hx => Or.inr (hM x hx)).resolve_right
        fun h1 => hd d h1.2.1).2.2
    · obtain ⟨y, rfl⟩ := M.linkIndex.surjective k
      exact (h _ (M.mem_linkArcs_iff_runs.2 hz)).2

/-- Over the region `V` of the plane the marked link consists of two arcs, from the mark `a` to `b`
and from `c` to `d`. -/
def IsArcPair (M : PlacedMarks (framePlacement F) ι) (V : Set (EuclideanSpace ℝ (Fin 2)))
    (a b c d : M.linkMarking.MarkVar) : Prop :=
  AreArcs (planePoint F ⁻¹' Vᶜ) (M.mark (M.linkIndex a)) (M.mark (M.linkIndex b))
    (M.mark (M.linkIndex c)) (M.mark (M.linkIndex d))

/-- If there are no marks and crossings over the region, these are arcs between consecutive
marks. -/
theorem IsArcPair.mem_linkArcs {a b c d : M.linkMarking.MarkVar} (h : IsArcPair M V a b c d)
    (hF : M.stops ⊆ planePoint F ⁻¹' Vᶜ) :
    (a, b) ∈ M.linkMarking.linkArcs ∧ (c, d) ∈ M.linkMarking.linkArcs :=
  ⟨M.mem_linkArcs_iff_runs.2 (h.1.mono hF), M.mem_linkArcs_iff_runs.2 (h.2.1.mono hF)⟩

namespace MarkedLinksAgreeOff

variable (h : MarkedLinksAgreeOff M M' τ U V) (hF : M.stops ⊆ planePoint F ⁻¹' Vᶜ)
include h hF

/-- A mark at which an arc of the first link starts is not the end of an arc of the second one. -/
theorem not_runs_of_isArcPair {a b c d : M.linkMarking.MarkVar} (h1 : IsArcPair M V a b c d)
    (hab : a ≠ b) (had : a ≠ d) {a' : M'.linkMarking.MarkVar} (ha : a' ∈ τ a)
    {u : CirclePoint G.n} : ¬ Runs (planePoint G ⁻¹' Vᶜ) u (M'.mark (M'.linkIndex a')) := by
  intro hu
  have hm : ∀ y, M.mark (M.linkIndex y) ∈ planePoint F ⁻¹' Vᶜ := fun y => hF (Or.inr ⟨_, rfl⟩)
  obtain ⟨z, hz, hr⟩ := exists_runs_mark M a
  rcases hr.off_or_inside h.isClosed h.isOpen h.subset fun x hx => Or.inr (h.exists_mark x hx)
    with ⟨hr, -, -⟩ | ⟨hr, -, -⟩
  · obtain ⟨x', y', -, hy, hr'⟩ := h.links.exists_runs (S' := ∅) (fun _ _ _ _ h => h.elim) hr
    obtain ⟨w, hw, rfl⟩ := h.exists_mem_mark (hm a) hy
    obtain rfl := Option.mem_unique ha hw
    obtain ⟨v, hv, hv'⟩ := hr'.exists_notMem hu
    exact hv' fun hV => hv (Or.inl (h.subset hV))
  · rcases h1.2.2 z (hF hz) _ (hm a) (hr.mono subset_union_left) with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hab (M.linkIndex.injective (M.injective h2))
    · exact had (M.linkIndex.injective (M.injective h2))

/-- Two links that agree off a region and join four marks on its boundary in different pairs have
exchanged arcs in the region. -/
theorem exists_isArcPair (hG : M'.stops ⊆ planePoint G ⁻¹' Vᶜ) {y : Fin 4 → M.linkMarking.MarkVar}
    {y' : Fin 4 → M'.linkMarking.MarkVar} (hy : ∀ i, y' i ∈ τ (y i)) (hi : Injective y)
    (h1 : HasArcs (planePoint F ⁻¹' Vᶜ) fun i => M.mark (M.linkIndex (y i)))
    (h2 : HasArcs (planePoint G ⁻¹' Vᶜ) fun i => M'.mark (M'.linkIndex (y' (i + 1)))) :
    ∃ (x : Fin 4 → M.linkMarking.MarkVar) (x' : Fin 4 → M'.linkMarking.MarkVar),
      (∀ i, x' i ∈ τ (x i)) ∧ Injective x ∧ IsArcPair M V (x 3) (x 0) (x 1) (x 2) ∧
        IsArcPair M' V (x' 1) (x' 0) (x' 3) (x' 2) := by
  suffices ∃ σ : Fin 4 → Fin 4, Injective σ ∧
      IsArcPair M V (y (σ 3)) (y (σ 0)) (y (σ 1)) (y (σ 2)) ∧
        IsArcPair M' V (y' (σ 1)) (y' (σ 0)) (y' (σ 3)) (y' (σ 2)) by
    obtain ⟨σ, hσ, h3⟩ := this
    exact ⟨y ∘ σ, y' ∘ σ, fun i => hy _, hi.comp hσ, h3⟩
  have key : ∀ {a b c d a' b' c' d' : Fin 4}, IsArcPair M V (y a) (y b) (y c) (y d) →
      IsArcPair M' V (y' a') (y' b') (y' c') (y' d') → a ≠ b → a ≠ d → c ≠ b → c ≠ d →
        (a ≠ b' ∧ a ≠ d') ∧ c ≠ b' ∧ c ≠ d' := by
    intro a b c d a' b' c' d' h3 h4 hab had hcb hcd
    have h5 : ∀ {u}, ¬ Runs (planePoint G ⁻¹' Vᶜ) u (M'.mark (M'.linkIndex (y' a))) :=
      h.not_runs_of_isArcPair hF h3 (hi.ne hab) (hi.ne had) (hy a)
    have h6 : ∀ {u}, ¬ Runs (planePoint G ⁻¹' Vᶜ) u (M'.mark (M'.linkIndex (y' c))) :=
      h.not_runs_of_isArcPair hF h3.symm (hi.ne hcd) (hi.ne hcb) (hy c)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro rfl
      exact h5 h4.1
    · rintro rfl
      exact h5 h4.2.1
    · rintro rfl
      exact h6 h4.1
    · rintro rfl
      exact h6 h4.2.1
  rcases h1.areArcs (fun i => hF (Or.inr ⟨_, rfl⟩)) with (h3 | h3) | h3 | h3 <;>
    rcases h2.areArcs (fun i => hG (Or.inr ⟨_, rfl⟩)) with (h4 | h4) | h4 | h4 <;>
      first
      | exact ⟨![1, 2, 3, 0], by decide, h3, h4⟩
      | exact ⟨![0, 3, 2, 1], by decide, h3, h4.symm⟩
      | exact absurd (key h3 h4 (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- If the arcs in the region are exchanged, nothing but the arcs of the first link there is not
matched. -/
theorem hasInside_two (hG : M'.stops ⊆ planePoint G ⁻¹' Vᶜ) {x : Fin 4 → M.linkMarking.MarkVar}
    {x' : Fin 4 → M'.linkMarking.MarkVar} (hx : ∀ i, x' i ∈ τ (x i)) (hi : Injective x)
    (h1 : IsArcPair M V (x 3) (x 0) (x 1) (x 2))
    (h2 : IsArcPair M' V (x' 1) (x' 0) (x' 3) (x' 2)) :
    (ofMarks τ).HasInside 0 2 0 ∧ (ofMarks τ).HasDistinctBoundary := by
  have hm : ∀ y, M.mark (M.linkIndex y) ∈ planePoint F ⁻¹' Vᶜ := fun y => hF (Or.inr ⟨_, rfl⟩)
  have hinj : ∀ {y z}, M.mark (M.linkIndex y) = M.mark (M.linkIndex z) → y = z := fun h =>
    M.linkIndex.injective (M.injective h)
  obtain ⟨h3, h4⟩ := h1.mem_linkArcs hF
  obtain ⟨h5, h6⟩ := h2.mem_linkArcs hG
  -- an arc is not matched if the second link has another one from its start
  have key : ∀ i j k, j ≠ k → (x' i, x' k) ∈ M'.linkMarking.linkArcs → ∀ a,
      M.linkMarking.linkArcs.get a = (x i, x j) → matchEnds τ (Sum.inr (Sum.inl a)) = none := by
    intro i j k hjk hik a ha
    refine Option.eq_none_iff_forall_not_mem.2 fun r hr => ?_
    have h7 : List.Forall₂ (fun y y' => y' ∈ τ y) [_, _] (M'.linkMarking.ends r) :=
      (mem_matchEnds.1 hr).1
    rw [ha] at h7
    rcases r with c | b | k
    · simpa [LinkMarking.ends] using h7.length_eq
    · obtain ⟨h8, h9⟩ := List.forall₂_cons.1 h7
      have h10 := M'.mem_linkArcs_iff_runs.1 (List.get_mem M'.linkMarking.linkArcs b)
      rw [← Option.mem_unique (hx i) h8,
        ← Option.mem_unique (hx j) (List.forall₂_cons.1 h9).1] at h10
      have h11 := M'.linkIndex.injective (M'.injective (h10.right_unique
        (M'.mem_linkArcs_iff_runs.1 hik) (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)))
      exact hjk (hi (τ.inj (hx j) (h11 ▸ hx k)))
    · simpa [LinkMarking.ends] using h7.length_eq
  refine TangleCobordism.hasInside_two hi
    (h.matchEnds_inl_ne_none fun d hd => hF (Or.inl ⟨.inl d, rfl⟩) ?_) (fun y => ?_) h3 h4
      fun a => ⟨fun ha => ?_, fun ha => ha.elim (key 3 0 2 (by decide) h6 a)
        (key 1 2 0 (by decide) h5 a)⟩
  · exact (planePoint_dartPoint F d).symm ▸ hd
  · obtain ⟨y', hy'⟩ := h.exists_mem y (hm y)
    rw [Option.mem_def.1 hy']
    exact Option.some_ne_none _
  · exact (h1.2.2 _ (hm _) _ (hm _) ((h.runs_of_eq_none ha).1.mono subset_union_left)).imp
      (fun h => Prod.ext (hinj h.1) (hinj h.2)) fun h => Prod.ext (hinj h.1) (hinj h.2)

end MarkedLinksAgreeOff

end FurtherTheorems.TangleCobordism
