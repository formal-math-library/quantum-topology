import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Lemmas.SharedLemmasB.Proofs.RenormalizedValue
import Canon.Lemmas.FurtherTheory.SphereLinkCut
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledLinkInvariant

/-!
# Renormalised values at typical colours

`Canon.UnrolledWeightModule.IsTypicalRenormalizedValue` cuts a closed sliced diagram at an edge
coloured by a module isomorphic to `V_α`, `α` in `(ℂ ∖ ℤ) ∪ rℤ`.  `CGP.IsRenormalizedValue` is the
invariant `F'` of a closed ribbon graph of the cube, which may be cut at any projective colour.  On
the graphs with a ribbon of typical colour the two agree; on the others there is no typical value.

## Main results

* `Published3.Links.TypicalValue.isTypicalRenormalizedValue_iff`: the agreement.
* `Published3.Links.TypicalValue.exists_isPresentedBy`: it covers every closed sliced diagram.
* `Published3.Links.TypicalValue.hasEdge_iff_of_equivalent`: isotopic closed sliced diagrams have
  the same colours of edges.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published3.Links.TypicalValue

open Canon Canon.SlicedTangle Canon.RenormalizedInvariant

section Edges

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {I : ObjectProperty C} {d d' : ClosedRibbonGraphDiagram C}

/-- The ends on a line of a closed diagram are ends of edges. -/
theorem hasEdge_of_line {p q : List (Slice C (CouponColour C))} {s : List (TangleEnd C)}
    (hp : IsPath [] p s) (hd : d.slices = p ++ q) (hs : ∃ a ∈ s, I a.1) :
    HasEdgeColouredIn d I := by
  obtain ⟨a, ha, hI⟩ := hs
  rcases hp.eq_or_exists_tgt with rfl | ⟨x, hx, rfl⟩
  · simp at ha
  · exact ⟨x, by simp [hd, hx], a, by simp [ha], hI⟩

/-- If two closed diagrams differ in a middle part between two lines, on which every colour of the
middle part of the first one appears, then the second one has all colours of the first. -/
theorem hasEdge_of_middle {b a w w' : List (Slice C (CouponColour C))}
    {l r s t : List (TangleEnd C)} (hc : ColoursFrom s t w) (hw : IsPath s w t)
    (hw' : IsPath s w' t) (hb : IsPath [] b (l ++ (s ++ r)))
    (hd : d.slices = b ++ (w.map (Slice.whisker · l r) ++ a))
    (hd' : d'.slices = b ++ (w'.map (Slice.whisker · l r) ++ a)) (h : HasEdgeColouredIn d I) :
    HasEdgeColouredIn d' I := by
  obtain ⟨x, hx, e, he, hI⟩ := h
  rw [hd, List.mem_append, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · exact ⟨x, by simp [hd', hx], e, he, hI⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have key : e.1 ∈ (l ++ (s ++ r)).map Prod.fst ∨ e.1 ∈ (l ++ (t ++ r)).map Prod.fst := by
      have htgt : ∀ z ∈ w, ∀ c ∈ z.tgt, c.1 ∈ s.map Prod.fst ∨ c.1 ∈ t.map Prod.fst :=
        fun z hz c hc' => by simpa [List.map_append, List.mem_append] using hc z hz c hc'
      have hsrc : ∀ c ∈ y.src, c.1 ∈ s.map Prod.fst ∨ c.1 ∈ t.map Prod.fst := by
        obtain ⟨p, q, rfl⟩ := List.append_of_mem hy
        obtain ⟨u, hp, hu, -⟩ := isPath_append_iff.1 hw
        intro c hc'
        rw [hu] at hc'
        rcases hp.eq_or_exists_tgt with rfl | ⟨z, hz, rfl⟩
        · exact Or.inl (List.mem_map_of_mem hc')
        · exact htgt z (by simp [hz]) c hc'
      simp only [List.map_append, List.mem_append, Slice.src_whisker, Slice.tgt_whisker] at he ⊢
      have h1 := hsrc e
      have h2 := htgt y hy e
      have h3 : ∀ {m : List (TangleEnd C)}, e ∈ m → e.1 ∈ m.map Prod.fst := List.mem_map_of_mem
      rcases he with (h | h | h) | h | h | h
      · exact Or.inl (Or.inl (h3 h))
      · exact (h1 h).imp (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr (h3 h)))
      · exact Or.inl (Or.inl (h3 h))
      · exact (h2 h).imp (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr (h3 h)))
    have hI' : ∀ {m : List (TangleEnd C)}, e.1 ∈ m.map Prod.fst → ∃ c ∈ m, I c.1 := fun h => by
      obtain ⟨c, hc', hce⟩ := List.mem_map.1 h
      exact ⟨c, hc', hce ▸ hI⟩
    rcases key with h | h
    · exact hasEdge_of_line hb hd' (hI' h)
    · exact hasEdge_of_line (hb.append (hw'.whisker l r)) (hd'.trans (List.append_assoc _ _ _).symm)
        (hI' h)
  · exact ⟨x, by simp [hd', hx], e, he, hI⟩

variable [BraidedCategory C] [RibbonCategory C]

/-- A move keeps the colours of the edges. -/
theorem hasEdge_iff_of_step (h : Step IsotopyMove d d') :
    HasEdgeColouredIn d I ↔ HasEdgeColouredIn d' I := by
  obtain ⟨b, a, w, w', l, r, m, hd, hd'⟩ := h
  obtain ⟨s, t, h₀, h₀', -⟩ := m.elim (evalEq_of_move _root_.id couponColour)
    (respectsCouponMoves (_root_.id : C → C) couponColour w w')
  have hc := coloursFrom_of_isotopyMove m h₀
  have p : IsPath [] (b ++ (w.map (Slice.whisker · l r) ++ a)) [] := hd ▸ d.isPath
  obtain ⟨u, hb, hwa⟩ := isPath_append_iff.1 p
  obtain ⟨v, hwv, ha⟩ := isPath_append_iff.1 hwa
  have p' : IsPath [] (b ++ (w'.map (Slice.whisker · l r) ++ a)) [] := hd' ▸ d'.isPath
  obtain ⟨u', hb', hwa'⟩ := isPath_append_iff.1 p'
  obtain ⟨v', hwv', -⟩ := isPath_append_iff.1 hwa'
  obtain rfl := hb.tgt_unique hb'
  obtain rfl : u = l ++ (s ++ r) := by
    refine IsPath.src_unique ?_ hwv (h₀.whisker l r)
    rcases m with m | m
    · cases m <;> simp
    · obtain ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ := m <;> simp
  exact ⟨hasEdge_of_middle (fun z hz => hc z (List.mem_append_left _ hz)) h₀ h₀' hb hd hd',
    hasEdge_of_middle (fun z hz => hc z (List.mem_append_right _ hz)) h₀' h₀ hb hd' hd⟩

/-- Isotopic closed diagrams have the same colours of edges. -/
theorem hasEdge_iff_of_equivalent (h : SlicedTangle.Equivalent d d') :
    HasEdgeColouredIn d I ↔ HasEdgeColouredIn d' I := by
  induction h with
  | rel _ _ h => exact hasEdge_iff_of_step h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Edges

section Expressions

open RibbonDiagramB RibbonDiagramB.OtherBridge SharedLemmasB DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {I : ObjectProperty C}

/-- The edges of a closed sliced diagram have the colours of the strands of its expressions. -/
theorem hasEdge_iff_strandColours {d : ClosedRibbonGraphDiagram C}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E) :
    HasEdgeColouredIn d I ↔ ∃ V ∈ strandColours E, I V := by
  constructor
  · intro h
    obtain ⟨V, hV, T', hT'⟩ := exists_isCuttingPresentation d h
    obtain ⟨T, hT⟩ := exists_sliced_eq T'
    have e : IsotopicB (closure T) E :=
      sliced_eq_iff.1 ((sliced_closure T T' hT).trans (Eq.trans (Quotient.sound hT') hd))
    exact ⟨V, e.strandColours_eq ▸ mem_strandColours_closure T, hV⟩
  · rintro ⟨V, hV, hI⟩
    obtain ⟨W, hW, T, hT⟩ := FurtherTheory.exists_closure_isotopic_of_mem_strandColours E hV hI
    obtain ⟨T', hT'⟩ : ∃ T' : SlicedTangle C (CouponColour C) [(W, true)] [(W, true)],
        homMk (X := line (.of (W, true))) (Y := line (.of (W, true))) T' = sliced T :=
      Quotient.exists_rep (sliced T)
    have e : SlicedTangle.Equivalent T'.closeUp d := Quotient.exact
      ((sliced_closure T T' hT').symm.trans ((sliced_eq_of_isotopic hT).trans hd.symm))
    refine (hasEdge_iff_of_equivalent e).1 ⟨_, List.mem_cons_self, (W, true), ?_, hW⟩
    simp [Slice.tgt, Generator.tgt]

end Expressions

section Cube

open QuantumGroup UnrolledSl2 CGP CGP.Bridge RibbonGraphB RibbonDiagramB
open RibbonDiagramB.OtherBridge (sliced)
open SlicedTangle.DiagramCategory (homMk)

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- The weight modules isomorphic to `V_α` for some `α` in `(ℂ ∖ ℤ) ∪ rℤ`. -/
abbrev isTypical : ObjectProperty (WeightModuleB r) := fun V =>
  ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧ Nonempty (V ≅ typicalModule r α)

/-- The typical modules correspond. -/
theorem isTypical_toOtherObj_iff (V : WeightModuleB r) :
    UnrolledWeightModule.isTypical r (toOtherObj V) ↔ isTypical r V := by
  refine exists_congr fun α => and_congr Iff.rfl ?_
  rw [← toOtherObj_typicalModule]
  exact ⟨fun ⟨e⟩ => ⟨(toOtherModule r).preimageIso e⟩, fun ⟨e⟩ => ⟨(toOtherModule r).mapIso e⟩⟩

/-- The translation of a sliced diagram has an edge of typical colour exactly when the diagram has
one. -/
theorem hasEdge_mapDiagram_iff (d : ClosedRibbonGraphDiagram (WeightModuleB r)) :
    HasEdgeColouredIn ((transfer r).mapDiagram d) (UnrolledWeightModule.isTypical r) ↔
      HasEdgeColouredIn d (isTypical r) := by
  constructor
  · rintro ⟨y, hy, a, ha, hI⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [Slice.src_mapColours, Slice.tgt_mapColours, ← List.map_append] at ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    exact ⟨x, hx, a, ha', (isTypical_toOtherObj_iff _).1 hI⟩
  · rintro ⟨x, hx, a, ha, hI⟩
    refine ⟨_, List.mem_map_of_mem hx, Prod.map (toOtherModule r).obj _root_.id a, ?_,
      (isTypical_toOtherObj_iff _).2 hI⟩
    rw [Slice.src_mapColours, Slice.tgt_mapColours, ← List.map_append]
    exact List.mem_map_of_mem ha

/-- A closed sliced diagram with an edge of typical colour has a number that is both a typical
renormalised value of its translation and a value of `F'` on every ribbon graph of the cube that it
draws. -/
theorem exists_common_value
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {d : ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E) (h : HasEdgeColouredIn d (isTypical r)) :
    ∃ x : ℂ, UnrolledWeightModule.IsTypicalRenormalizedValue r ((transfer r).mapDiagram d) x ∧
      CGP.IsRenormalizedValue r Λ x := by
  obtain ⟨V, hV, T, hT⟩ := exists_isCuttingPresentation d h
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have hproj' : ∀ W, UnrolledWeightModule.isTypical r W → Projective W := fun W ⟨_, hα, ⟨e⟩⟩ =>
    UnrolledWeightModule.projective_of_iso_typical hα e
  have hproj : ∀ W, isTypical r W → Projective W := fun W hW =>
    (projective_toOtherObj_iff W).1 (hproj' _ ((isTypical_toOtherObj_iff W).2 hW))
  refine ⟨t ⟨V, hproj V hV⟩ (cutEndomorphism T), ?_,
    (SharedLemmasB.isRenormalizedValue_cube_iff hE hd ht).2 ⟨V, hproj V hV, T, hT, rfl⟩⟩
  obtain ⟨V', ⟨α, hα, ⟨e⟩⟩, T', hT', hx⟩ := (transfer r).isRenormalizedValue_mapDiagram
    (I := isTypical r) (I' := UnrolledWeightModule.isTypical r)
    (t := fun W hW => t ⟨W, hproj W hW⟩)
    (t' := fun W hW => UnrolledWeightModule.projectiveTrace r W (hproj' W hW))
    (fun W hW => (isTypical_toOtherObj_iff W).2 hW)
    (fun W hW f => (trace_eq ht ⟨W, hproj W hW⟩ f _).symm)
    (show Canon.IsRenormalizedValue ℂ (isTypical r) _ d _ from ⟨V, hV, T, hT, rfl⟩)
  have := UnrolledWeightModule.hasScalarEnd_of_isTypical e
  refine ⟨α, hα, V', ⟨e⟩, T', _, hT', (endScalar_smul_id _).symm, hx.trans ?_⟩
  refine (congrArg _ (endScalar_smul_id _).symm).trans ((map_smul _ _ _).trans ?_)
  rw [smul_eq_mul, mul_comm]
  exact congrArg (· * _) (UnrolledWeightModule.typicalTrace_of_iso hα e _)

/-- **Typical renormalised values are values of `F'`.**  Let `E` be an expression in elementary
graphs that presents the closed ribbon graph `Λ` of the cube, and let `d` be a sliced diagram of
`E`.  A number is a typical renormalised value of `d`, with the colours translated, exactly when it
is the value `F'(Λ)` and some ribbon of `Λ` is coloured by a module isomorphic to `V_α` for some
`α` in `(ℂ ∖ ℤ) ∪ rℤ`.  So the two notions agree on the graphs with such a ribbon, and on no
other graph is there a typical value, while `F'` is defined as soon as some colour is projective. -/
theorem isTypicalRenormalizedValue_iff
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {d : ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E) (x : ℂ) :
    UnrolledWeightModule.IsTypicalRenormalizedValue r ((transfer r).mapDiagram d) x ↔
      CGP.IsRenormalizedValue r Λ x ∧
        ∃ (ρ : Fin Λ.graph.ribbons) (α : ℂ), ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧
          Nonempty (Λ.colouring.ribbon ρ ≅ typicalModule r α) := by
  have hρ : (∃ ρ, isTypical r (Λ.colouring.ribbon ρ)) ↔ HasEdgeColouredIn d (isTypical r) := by
    obtain ⟨D, hD, hDΛ⟩ := hE
    have h : strandColours E = Set.range Λ.colouring.ribbon := by
      rw [← Diagram.colours_figure_eq_range, ← hDΛ.colours_eq, hD]
      exact (strandColours_subset_colours_figure E).antisymm (colours_figure_subset_strandColours E)
    rw [hasEdge_iff_strandColours hd, h, Set.exists_range_iff]
  constructor
  · intro hx
    have h : HasEdgeColouredIn d (isTypical r) := by
      obtain ⟨α, hα, V, e, T, c, hT, -⟩ := hx
      refine (hasEdge_mapDiagram_iff d).1 ((hasEdge_iff_of_equivalent hT).1
        ⟨_, List.mem_cons_self, (V, true), ?_, α, hα, e⟩)
      simp [Slice.tgt, Generator.tgt]
    obtain ⟨y, hy, hy'⟩ := exists_common_value hE hd h
    exact ⟨UnrolledWeightModule.isTypicalRenormalizedValue_unique hx hy ▸ hy', hρ.2 h⟩
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, hy'⟩ := exists_common_value hE hd (hρ.1 h)
    exact hx.unique hy' ▸ hy

/-- Every closed sliced diagram coloured by the weight modules of the typical value is the
translation of a sliced diagram of an expression that presents a ribbon graph of the cube. -/
theorem exists_isPresentedBy (L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)) :
    ∃ (d : ClosedRibbonGraphDiagram (WeightModuleB r))
      (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty),
      (transfer r).mapDiagram d = L ∧ homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E ∧
        Λ.IsPresentedBy E := by
  obtain ⟨d, rfl⟩ :=
    (transfer r).exists_mapDiagram_eq (moduleEquiv r).bijective (s := []) (t := []) L
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn (OtherBridge.wordExpression d.slices d.isPath)
  refine ⟨d, OtherBridge.wordExpression d.slices d.isPath, D, rfl, ?_, D, hD, .refl _⟩
  refine ((OtherBridge.sliced_wordExpression d.slices d.isPath).trans ?_).symm
  exact (Category.id_comp _).trans (Category.comp_id _)

end Cube

end Published3.Links.TypicalValue
