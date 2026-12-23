/-
The colours of the official ribbon tangles of sliced diagrams.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.DGGPR.StateSpace.Proofs.GraphValue.WordFigures
import Canon.Lemmas.Links2.Proofs.RibbonTangles.DrawnWord
import Canon.Lemmas.Links2.Proofs.RibbonTangles.Surjective
import Canon.Lemmas.Links2.Proofs.SlicedTangle.Segments
import Canon.Lemmas.FurtherNotions.RibbonMoves
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureSubset
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Drawn

/-!
# The colours of ribbon tangles

The ribbon tangle of a sliced diagram has the colours of the strands of the diagram.  If these are
replaced by other colours, then so are the colours of the ribbons in its drawing.  A ribbon diagram
without coupons is drawn, up to deformation, by a sliced diagram with the same colours.

## Main results

* `Published2.Links.RibbonTangles.strandColours_tangle`: the colours of a ribbon tangle.
* `Published2.Links.RibbonTangles.figure_tangle`: its drawing in other colours.
* `Published2.Links.RibbonTangles.exists_isDeformableTo_tangle`: ribbon diagrams without coupons.
-/

open CategoryTheory MonoidalCategory

universe w' w v' u' v u

noncomputable section

namespace Published2.Links.RibbonTangles

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle
open SlicedTangle (Occurs occurs_src)
open RibbonGraphB (Diagram)

variable {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ' : Type w'} {κ : Type w}

/-- The drawing of an expression without coupons has no coupon. -/
theorem figure_snd_of_isTangle : ∀ {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y), f.IsTangle → f.figure.2 = ∅
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    simp [figure, RibbonGraphB.Figure.map, figure_snd_of_isTangle f h.1,
      figure_snd_of_isTangle g h.2]
  | _, _, .tensor f g, h => by
    simp [figure, RibbonGraphB.Figure.map, figure_snd_of_isTangle f h.1,
      figure_snd_of_isTangle g h.2]
  | _, _, .struct _, _ => by
    simp only [figure, Prod.snd_iSup, RibbonGraphB.Boundary.tubeFigure_snd]
    exact iSup₂_eq_bot.2 fun _ _ => rfl
  | _, _, .crossing _ _, _ => by
    simp [figure, RibbonGraphB.Boundary.braidFigure, RibbonGraphB.Boundary.tubeFigure_snd]
  | _, _, .crossingInv _ _, _ => by simp [figure, RibbonGraphB.Boundary.tubeFigure_snd]
  | _, _, .twist _, _ => by simp [figure, RibbonGraphB.Boundary.tubeFigure_snd]
  | _, _, .twistInv _, _ => by simp [figure, RibbonGraphB.Boundary.tubeFigure_snd]
  | _, _, .cup _, _ => by simp [figure, RibbonDiagramB.arcsFigure_point, RibbonGraphB.arcFigure]
  | _, _, .cap _, _ => by simp [figure, RibbonDiagramB.arcsFigure_point, RibbonGraphB.arcFigure]

/-! ### The colours of a ribbon tangle -/

section Colours

variable (F : κ → C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours of a nested row. -/
theorem endColours_nest_map (s : List (TangleEnd κ)) :
    endColours (nest (s.map (Prod.map F _root_.id))) = {V | ∃ a ∈ s, F a.1 = V} := by
  rw [endColours, ends_nest]
  simp only [List.mem_map, exists_exists_and_eq_and, Prod.map_fst]

/-- The colours of the ribbons in a slice. -/
theorem strandColours_rowsSliceExpression (x : Slice κ (NoCoupon κ)) :
    strandColours (rowsSliceExpression (x.mapColours (Coupon' := BracketedColour C) F noBox)) =
      {V | ∃ a ∈ x.src ++ x.tgt, F a.1 = V} := by
  obtain ⟨l, g, r⟩ := x
  have hg : strandColours (genExpression (g.mapColours (Coupon' := BracketedColour C) F noBox)) =
      {V | ∃ a ∈ g.src ++ g.tgt, F a.1 = V} := by
    ext V
    rcases g with ⟨a, b, _ | _⟩ | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | box
    on_goal 7 => exact box.elim
    all_goals
      simp [Generator.mapColours, genExpression, strandColours, endColours_of, Generator.src,
        Generator.tgt, TangleEnd.flip, eq_comm (a := V)]
    all_goals tauto
  refine (strandColours_struct_comp _ _).trans ((strandColours_comp_struct _ _).trans ?_)
  refine (congrArg₂ (· ∪ ·) (endColours_nest_map F l) (congrArg₂ (· ∪ ·) hg
    (endColours_nest_map F r))).trans ?_
  ext V
  simp only [Set.mem_union, Set.mem_ofPred_eq, Slice.src, Slice.tgt, List.mem_append]
  constructor
  · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩ | ⟨a, h, rfl⟩) <;> exact ⟨a, by tauto, rfl⟩
  · rintro ⟨a, (h | h | h) | h | h | h, rfl⟩
    exacts [.inl ⟨a, h, rfl⟩, .inr (.inl ⟨a, .inl h, rfl⟩), .inr (.inr ⟨a, h, rfl⟩),
      .inl ⟨a, h, rfl⟩, .inr (.inl ⟨a, .inr h, rfl⟩), .inr (.inr ⟨a, h, rfl⟩)]

/-- The colours of the ribbons in a word of slices. -/
theorem strandColours_rowsExpression : ∀ (w : List (Slice κ (NoCoupon κ)))
    {s : List (TangleEnd κ)} {s' t' : List (TangleEnd C)}
    (h : IsPath s' (w.map (Slice.mapColours (Coupon' := BracketedColour C) F noBox)) t')
    (_ : s' = s.map (Prod.map F _root_.id)),
    strandColours (rowsExpression _ h) = {V | ∃ k, Occurs s w k ∧ F k = V}
  | [], s, s', t', h, hs => by
    subst hs
    refine (endColours_nest_map F s).trans ?_
    ext V
    simp [Occurs]
  | x :: w, s, s', t', h, hs => by
    have hx : x.src.map (Prod.map F _root_.id) = s.map (Prod.map F _root_.id) :=
      (Slice.src_mapColours F noBox x).symm.trans (h.1.trans hs)
    have ih := strandColours_rowsExpression w h.2 (Slice.tgt_mapColours F noBox x)
    refine (strandColours_struct_comp _ _).trans ((congrArg₂ (· ∪ ·)
      (strandColours_rowsSliceExpression F x) ih).trans ?_)
    have hs : ∀ V, (∃ a ∈ x.src, F a.1 = V) ↔ ∃ a ∈ s, F a.1 = V := fun V => by
      have := congrArg (fun l => ∃ a ∈ l, a.1 = V) hx
      simpa only [List.mem_map, exists_exists_and_eq_and, Prod.map_fst, eq_iff_iff] using this
    ext V
    simp only [Set.mem_union, Set.mem_ofPred_eq, Occurs, List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨a, ha | ha, e⟩ | ⟨k, ⟨a, ha, rfl⟩ | ⟨y, hy, h⟩, e⟩)
      · obtain ⟨b, hb, e⟩ := (hs V).1 ⟨a, ha, e⟩
        exact ⟨_, .inl ⟨b, hb, rfl⟩, e⟩
      · exact ⟨_, .inr ⟨x, .inl rfl, a, ha, rfl⟩, e⟩
      · exact ⟨_, .inr ⟨x, .inl rfl, a, ha, rfl⟩, e⟩
      · exact ⟨k, .inr ⟨y, .inr hy, h⟩, e⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨y, rfl | hy, a, ha, rfl⟩, e⟩
      · obtain ⟨b, hb, e⟩ := (hs V).2 ⟨a, ha, e⟩
        exact .inl ⟨b, .inl hb, e⟩
      · exact .inl ⟨a, .inr ha, e⟩
      · exact .inr ⟨_, .inr ⟨y, hy, a, ha, rfl⟩, e⟩

variable {F} {s t : List (TangleEnd κ)} {X Y : FreeMonoidalCategory (C × Bool)}

/-- **The colours of the ribbon tangle of a sliced diagram** are those of its strands. -/
theorem strandColours_tangle (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) (T : SlicedTangle κ (NoCoupon κ) s t) :
    strandColours (tangle F hX hY T) = {V | ∃ k, Occurs s T.slices k ∧ F k = V} :=
  (strandColours_struct_comp _ _).trans ((strandColours_comp_struct _ _).trans
    (strandColours_rowsExpression F T.slices _ rfl))

/-- The colours of the ribbons in a drawing of the ribbon tangle of a sliced diagram. -/
theorem exists_ribbon_iff (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) {T : SlicedTangle κ (NoCoupon κ) s t}
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = (tangle F hX hY T).figure) {V : C} :
    (∃ r, D.colouring.ribbon r = V) ↔ ∃ k, Occurs s T.slices k ∧ F k = V := by
  rw [← Set.mem_range, ← D.colours_figure_eq_range, hD, (colours_figure_subset_strandColours
    _).antisymm (strandColours_subset_colours_figure _), strandColours_tangle]
  rfl

end Colours

/-! ### Other colours -/

section Figure

variable {φ : K → C} {ψ : Arrow K → Arrow C} {G : κ' → K} {F : κ → C} {f : κ' → κ}

/-- A slice without coupons in other colours. -/
theorem isRecoloured_mapColours (x : Slice κ' (NoCoupon κ')) :
    Supplements.IsRecoloured φ ψ (x.mapColours (φ ∘ G) noBox) (x.mapColours G noBox) := by
  obtain ⟨l, c, r⟩ := x
  have hl : ∀ l : List (TangleEnd κ'), l.map (Prod.map (φ ∘ G) _root_.id) =
      (l.map (Prod.map G _root_.id)).map (Prod.map φ _root_.id) := fun l => by
    rw [List.map_map]
    rfl
  rcases c with ⟨a, b, _ | _⟩ | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | box
  · exact ⟨hl l, hl r, rfl, rfl,
      DGGPR.recolour_crossingInv φ ψ (.of (G b.1, b.2)) (.of (G a.1, a.2))⟩
  · exact ⟨hl l, hl r, rfl, rfl,
      DGGPR.recolour_crossing φ ψ (.of (G a.1, a.2)) (.of (G b.1, b.2))⟩
  · exact ⟨hl l, hl r, rfl, rfl, DGGPR.recolour_comp (DGGPR.recolour_cup φ ψ (G a))
      (DGGPR.recolour_comp (DGGPR.recolour_crossing φ ψ (.of (G a, true)) (.of (G a, false)))
        (DGGPR.recolour_tensor (DGGPR.recolour_id φ ψ (.of (G a, false)))
          (DGGPR.recolour_twist φ ψ (.of (G a, true)))))⟩
  · exact ⟨hl l, hl r, rfl, rfl, DGGPR.recolour_cup φ ψ (G a)⟩
  · exact ⟨hl l, hl r, rfl, rfl, DGGPR.recolour_cap φ ψ (G a)⟩
  · exact ⟨hl l, hl r, rfl, rfl, DGGPR.recolour_comp (DGGPR.recolour_tensor
      (DGGPR.recolour_twist φ ψ (.of (G a, true))) (DGGPR.recolour_id φ ψ (.of (G a, false))))
        (DGGPR.recolour_comp (DGGPR.recolour_crossing φ ψ (.of (G a, true)) (.of (G a, false)))
          (DGGPR.recolour_cap φ ψ (G a)))⟩
  · exact box.elim

/-- Two changes of colours, one after the other. -/
theorem map_mapColours_recolour {H : κ' → C} (h : ∀ k, F (f k) = H k)
    (w : List (Slice κ' (NoCoupon κ'))) :
    (recolour f w).map (Slice.mapColours (Coupon' := BracketedColour C) F noBox) =
      w.map (Slice.mapColours H noBox) := by
  rw [recolour, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, c, r⟩ := x
  cases c with
  | coupon box => exact box.elim
  | _ => simp [Slice.mapColours, Slice.colourStrands, Generator.mapColours,
      Generator.colourStrands, h, Prod.map, Function.comp_def]

/-- **The ribbon tangle of a sliced diagram in other colours.**  The colours of the strands are
changed by `f` and those of the ribbons by `φ`. -/
theorem figure_tangle (h : ∀ k, F (f k) = φ (G k)) {s t : List (TangleEnd κ)}
    {s' t' : List (TangleEnd κ')} {X Y : FreeMonoidalCategory (C × Bool)}
    {X' Y' : FreeMonoidalCategory (K × Bool)} (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) (hX' : ends X' = s'.map (Prod.map G _root_.id))
    (hY' : ends Y' = t'.map (Prod.map G _root_.id)) {T : SlicedTangle κ (NoCoupon κ) s t}
    {T' : SlicedTangle κ' (NoCoupon κ') s' t'} (hT : recolour f T'.slices = T.slices)
    (eX : X = DGGPR.mapRow φ X') (eY : Y = DGGPR.mapRow φ Y') :
    (tangle F hX hY T).figure = DGGPR.recolour φ ψ (tangle G hX' hY' T').figure := by
  have hn : ∀ {X : FreeMonoidalCategory (C × Bool)} {X' : FreeMonoidalCategory (K × Bool)}
      {s : List (TangleEnd κ)} {s' : List (TangleEnd κ')}, X = DGGPR.mapRow φ X' →
      ends X = s.map (Prod.map F _root_.id) → ends X' = s'.map (Prod.map G _root_.id) →
      s.map (Prod.map F _root_.id) =
        (s'.map (Prod.map G _root_.id)).map (Prod.map φ _root_.id) := by
    rintro _ X' s s' rfl h h'
    rw [← h, ← h', DGGPR.ends_mapRow]
    rfl
  have hs := hn eX hX hX'
  have ht := hn eY hY hY'
  have hf : List.Forall₂ (Supplements.IsRecoloured φ ψ)
      (T.slices.map (Slice.mapColours (Coupon' := BracketedColour C) F noBox))
      (T'.slices.map (Slice.mapColours G noBox)) := by
    rw [← hT, map_mapColours_recolour h]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun x _ => isRecoloured_mapColours x))
  refine DGGPR.recolour_comp (DGGPR.recolour_struct_of_eq eX ?_ _ _) (DGGPR.recolour_comp
    (Supplements.figure_rowsExpression hf _ _ hs ht) (DGGPR.recolour_struct_of_eq ?_ eY _ _))
  · rw [hs, Supplements.mapRow_nest]
  · rw [ht, Supplements.mapRow_nest]

end Figure

/-! ### Ribbon diagrams without coupons -/

/-- **Every ribbon diagram without coupons is drawn by a sliced diagram.**  If its ribbons have
colours `F k`, it can be deformed into the drawing of the ribbon tangle of a sliced diagram with the
colours `k`. -/
theorem exists_isDeformableTo_tangle {F : κ → C} (hF : F.Injective) {s t : List (TangleEnd κ)}
    {X Y : FreeMonoidalCategory (C × Bool)} (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) {D : Diagram (boundary X) (boundary Y)}
    (h0 : D.graph.coupons = 0) (hc : ∀ r, D.colouring.ribbon r ∈ Set.range F) :
    ∃ (T : SlicedTangle κ (NoCoupon κ) s t) (E : Diagram (boundary X) (boundary Y)),
      E.figure = (tangle F hX hY T).figure ∧ D.IsDeformableTo E := by
  obtain ⟨W, hW, E, hE, h⟩ := D.exists_isomorphic_drawn h0
  obtain ⟨T, hT⟩ := exists_isotopicB_tangle hW
  have hcol : ∀ x ∈ (T.copy hX hY).slices, ∀ e ∈ x.src ++ x.tgt, e.1 ∈ Set.range F := by
    intro x hx e he
    have ho : Occurs (ends X) T.slices e.1 := (List.mem_append.1 he).elim (occurs_src T.isPath hx)
      fun he => .inr ⟨x, hx, e, he, rfl⟩
    have hE' : e.1 ∈ E.figure.colours := by
      rw [hE]
      refine strandColours_subset_colours_figure W (hT.strandColours_eq ▸ ?_)
      rw [strandColours_tangle]
      exact ⟨_, ho, rfl⟩
    rw [← h.colours_eq, D.colours_figure_eq_range] at hE'
    obtain ⟨r, hr⟩ := hE'
    exact hr ▸ hc r
  obtain ⟨T', hT', -⟩ := existsUnique_colourStrands_eq hF (T.copy hX hY) hcol
  obtain ⟨E', hE'⟩ := isDrawn (tangle F hX hY T')
  have hw : T.slices.map (Slice.mapColours (Coupon' := BracketedColour C) _root_.id noBox) =
      T'.slices.map (Slice.mapColours F noBox) :=
    (congrArg (fun T => (slices T).map _) hT'.symm).trans
      (map_mapColours_recolour (F := _root_.id) (f := F) (H := F) (fun _ => rfl) T'.slices)
  exact ⟨T', E', hE', (h.isDeformableTo (isCentred_boundary X) (isCentred_boundary Y)).trans
    (FurtherNotions.RibbonPresentation.isDeformableTo_of_isotopicB (hT.symm.trans
      ((isDrawnBy_graph _ _ _ _ T).isotopicB (hw ▸ isDrawnBy_graph _ _ hX hY T'))) hE hE')⟩

end Published2.Links.RibbonTangles

end
