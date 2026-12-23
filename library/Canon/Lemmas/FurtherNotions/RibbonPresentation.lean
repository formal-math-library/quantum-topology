/-
Coloured ribbon graphs that deform into each other are related by the moves on expressions.
-/
import Canon.Lemmas.Export.CGP.LiftOpen
import Canon.Lemmas.FurtherNotions.CouponLegs
import Canon.Lemmas.RibbonDiagram.CouponArrows

/-!
# Isotopic ribbon graphs are related by the moves

An expression in elementary ribbon graphs (`RibbonDiagramB`) is drawn by ribbon diagrams over the
square. If the drawings of two expressions can be deformed into each other through ribbon diagrams,
then the moves of `RibbonDiagramB.IsotopicB` relate the expressions. This holds for the ribbon
graphs coloured by any monoidal category with duals.

For the proof ribbon diagrams are read in the ribbon category of expressions up to the moves.
There an expression stands for its own class, and the value of a ribbon diagram does not change
along deformations.

## Main results

* `FurtherNotions.RibbonPresentation.isotopicB_of_isDeformableTo`: the statement above.
* `FurtherNotions.RibbonPresentation.figure_liftOpen`: lifts of drawings are drawings of lifts.
* `FurtherNotions.RibbonPresentation.coupon_injective`: the moves keep the colours of coupons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

universe v u

noncomputable section

namespace FurtherNotions.RibbonPresentation

attribute [local instance] RibbonDiagramB.Row.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The colours of coupons are invariants of the moves -/

/-- The moves keep the set of the colours of the coupons of an expression. -/
theorem couponArrows_eq_of_isotopicB {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : IsotopicB T T') : couponArrows T = couponArrows T' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => simp only [couponArrows, ih, ih']
  | tensor _ _ ih ih' => simp only [couponArrows, ih, ih']
  | coupon_struct s f s' =>
    simp only [couponArrows, empty_union, union_empty, singleton_eq_singleton_iff]
    exact (CouponLegs.arrow_rowMap s f s').symm
  | assoc => simp only [couponArrows, union_assoc]
  | tensor_comp => simp only [couponArrows]; ac_rfl
  | alpha_naturality => simp only [couponArrows, union_empty, empty_union]; ac_rfl
  | crossing_naturality => simp only [couponArrows, union_empty, empty_union]; ac_rfl
  | _ => simp [couponArrows]

/-- Coupons on the same rows that are related by the moves have the same colour. -/
theorem coupon_injective {X Y : FreeMonoidalCategory (C × Bool)} {f f' : obj X ⟶ obj Y}
    (h : IsotopicB (RibbonDiagramB.coupon X Y f) (RibbonDiagramB.coupon X Y f')) : f = f' := by
  have e := couponArrows_eq_of_isotopicB h
  simp only [couponArrows, singleton_eq_singleton_iff] at e
  exact (cancel_mono (rowIso Y).inv).1 ((cancel_epi (rowIso X).hom).1 (Arrow.mk_injective _ _ e))

/-! ### Lifted figures -/

/-- A lifted arrow determines the arrow that it lifts. -/
theorem isLiftArrow_unique {a a' : Arrow C} {b : Arrow (GraphAb C)} (h : IsLiftArrow a b)
    (h' : IsLiftArrow a' b) : a = a' := by
  obtain ⟨l, m, f, rfl, rfl⟩ := h
  obtain ⟨l', m', f', rfl, hb⟩ := h'
  obtain rfl : l = l' := by
    have e : listRow l = listRow l' := congrArg (fun φ : Arrow (GraphAb C) => φ.left.obj) hb
    rw [← ends_listRow l, e, ends_listRow]
  obtain rfl : m = m' := by
    have e : listRow m = listRow m' := congrArg (fun φ : Arrow (GraphAb C) => φ.right.obj) hb
    rw [← ends_listRow m, e, ends_listRow]
  exact congrArg Arrow.mk
    (coupon_injective (Row.isotopic (FreeAb.single_injective (Arrow.mk_injective _ _ hb))))

/-- A lifted figure determines the figure that it lifts. -/
theorem figure_eq_of_isLiftFigure {F F' : Figure C} {G : Figure (GraphAb C)}
    (h : IsLiftFigure F G) (h' : IsLiftFigure F' G) : F = F' := by
  refine Prod.ext (image_injective.2 liftColourPoint_injective (h.1.symm.trans h'.1)) ?_
  suffices H : ∀ {F F' : Figure C}, IsLiftFigure F G → IsLiftFigure F' G → F.2 ⊆ F'.2 from
    (H h h').antisymm (H h' h)
  intro F F' h h' w hw
  obtain ⟨b, hb, hl⟩ := h.2.2 w hw
  obtain ⟨a, ha, hl'⟩ := h'.2.1 _ hb
  exact (isLiftArrow_unique hl' hl ▸ ha : (w.1, w.2) ∈ F'.2)

/-- A diagram between lifted rows whose figure lifts a figure of `C` is the lift of a diagram of
that figure. -/
theorem exists_liftOpen_figure_eq {X Y : FreeMonoidalCategory (C × Bool)} {F : Figure C}
    (D₁ : Diagram (boundary (liftRow X)) (boundary (liftRow Y))) (hF : IsLiftFigure F D₁.figure) :
    ∃ D₀ : Diagram (boundary X) (boundary Y), D₀.figure = F ∧
      (Export.liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
        (boundary_liftRow_pts X) (boundary_liftRow_pts Y) D₀).figure = D₁.figure := by
  have hcol : ∀ r, ∃ V : C, D₁.colouring.ribbon r = liftColour V := by
    intro r
    have hz : (D₁.strand r 0, (1 * outward (D₁.graph.dir r)) • deriv (D₁.strand r) 0,
        (1 : ℝ) • D₁.framing r 0 + (0 : ℝ) • deriv (D₁.strand r) 0, D₁.colouring.ribbon r) ∈
        D₁.figure.1 := ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hF.1] at hz
    obtain ⟨y, -, e⟩ := hz
    exact ⟨y.2.2.2, (congrArg (fun z => z.2.2.2) e).symm⟩
  choose col hcol using hcol
  have hc : ∀ c, ∃ f : obj (listRow (legEnds D₁.graph col c false)) ⟶
      obj (listRow (legEnds D₁.graph col c true)),
      Arrow.mk (D₁.colouring.coupon c) = Arrow.mk (freeCoupon f) := by
    intro c
    obtain ⟨a, -, l, m, f, -, hb⟩ := hF.2.1 (unitSquare.domRestrict (D₁.plaque c),
      Arrow.mk (D₁.colouring.coupon c)) ⟨c, rfl⟩
    have hbase : ∀ top, D₁.graph.baseColour D₁.colouring.ribbon c top =
        (⟨(listRow (legEnds D₁.graph col c top) : Row C)⟩ : GraphAb C) := fun top => by
      rw [funext hcol, baseColour_liftColour]
    obtain rfl : l = legEnds D₁.graph col c false := by
      have e : listRow (legEnds D₁.graph col c false) = listRow l := congrArg FreeAb.obj
        ((hbase false).symm.trans (congrArg (fun φ : Arrow (GraphAb C) => φ.left) hb))
      rw [← ends_listRow l, ← e, ends_listRow]
    obtain rfl : m = legEnds D₁.graph col c true := by
      have e : listRow (legEnds D₁.graph col c true) = listRow m := congrArg FreeAb.obj
        ((hbase true).symm.trans (congrArg (fun φ : Arrow (GraphAb C) => φ.right) hb))
      rw [← ends_listRow m, ← e, ends_listRow]
    exact ⟨f, hb⟩
  choose f hf using hc
  let D₀ : Diagram (boundary X) (boundary Y) :=
    { graph := D₁.graph
      colouring := ⟨col, fun c => eqToHom (baseColour_eq_obj _ col c false) ≫ f c ≫
        eqToHom (baseColour_eq_obj _ col c true).symm⟩
      strand := D₁.strand
      framing := D₁.framing
      plaque := D₁.plaque
      boundary_covered := fun top a ha => D₁.boundary_covered top (Export.liftPoint a) (by
        cases top
        · exact (boundary_liftRow_pts X).symm ▸ mem_image_of_mem Export.liftPoint ha
        · exact (boundary_liftRow_pts Y).symm ▸ mem_image_of_mem Export.liftPoint ha)
      plaque_upward := D₁.plaque_upward
      strand_contDiff := D₁.strand_contDiff
      framing_contDiff := D₁.framing_contDiff
      plaque_contDiff := D₁.plaque_contDiff
      framing_independent := D₁.framing_independent
      plaque_immersion := D₁.plaque_immersion
      annular_periodic := D₁.annular_periodic
      strand_injective := D₁.strand_injective
      plaque_injective := D₁.plaque_injective
      strand_plaque := D₁.strand_plaque
      legs_attached := D₁.legs_attached
      strand_mem_openCube := D₁.strand_mem_openCube
      plaque_mem_openCube := D₁.plaque_mem_openCube
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, h2, h3⟩ := D₁.free_end b hb
        cases top
        · obtain ⟨a₀, ha₀, rfl⟩ := boundary_liftRow_pts X ▸
            (show a ∈ (boundary (liftRow X)).pts from ha)
          exact ⟨false, a₀, ha₀, liftColour_injective ((hcol b.1).symm.trans h1), h2, h3⟩
        · obtain ⟨a₀, ha₀, rfl⟩ := boundary_liftRow_pts Y ▸
            (show a ∈ (boundary (liftRow Y)).pts from ha)
          exact ⟨true, a₀, ha₀, liftColour_injective ((hcol b.1).symm.trans h1), h2, h3⟩ }
  have h₀ : (Export.liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
      (boundary_liftRow_pts X) (boundary_liftRow_pts Y) D₀).figure = D₁.figure := by
    refine Prod.ext ?_ (congrArg range (funext fun c => Prod.ext rfl ?_))
    · show (Export.liftOpen _ _ D₀).strandFigure = D₁.strandFigure
      simp only [Diagram.strandFigure, hcol]
      rfl
    · refine (arrow_eqToHom_conj _ _ _).trans (Eq.trans ?_ (hf c).symm)
      exact arrow_freeCoupon_congr rfl rfl
        ((arrow_eqToHom_conj _ _ _).trans (arrow_eqToHom_conj _ _ _))
  exact ⟨D₀, figure_eq_of_isLiftFigure (h₀ ▸ Export.isLiftFigure_liftOpen D₀) hF, h₀⟩

/-- **Lifts of drawings are drawings of lifts**, for every monoidal category with duals. -/
theorem figure_liftOpen {X Y : FreeMonoidalCategory (C × Bool)} {E : RibbonDiagramB C X Y}
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = E.figure) :
    (Export.liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
      (boundary_liftRow_pts X) (boundary_liftRow_pts Y) D).figure = (liftExpr E).figure := by
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Diagram (boundary (liftRow X)) (boundary (liftRow Y)),
      D₁.figure = (liftExpr E).figure := isDrawn (liftExpr E)
  obtain ⟨D₀, h, h₀⟩ := exists_liftOpen_figure_eq D₁ (hD₁ ▸ isLiftFigure_figure E)
  exact (Export.figure_liftOpen_congr (hD.trans h.symm)).trans (h₀.trans hD₁)

/-! ### Deformations are sequences of moves -/

/-- **Drawings that deform into each other are related by the moves.** If the expressions `T` and
`T'` are drawn by diagrams that can be deformed into each other through ribbon diagrams, then `T`
and `T'` are related by the moves. -/
theorem isotopicB_of_isDeformableTo {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} {D D' : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = T.figure) (hD' : D'.figure = T'.figure) (h : D.IsDeformableTo D') :
    IsotopicB T T' := by
  have hv := (Export.isDeformableTo_liftOpen (A' := boundary (liftRow X))
    (B' := boundary (liftRow Y)) (hA := boundary_liftRow_pts X) (hB := boundary_liftRow_pts Y)
    h).presentedVal_eq (isRibbon_graphTwist (C := C)) (isCentred_boundary _) (isCentred_boundary _)
  have e := hasValue_presentedVal (isRibbon_graphTwist (C := C)) (liftExpr T) _
    (figure_liftOpen hD)
  have e' := hasValue_presentedVal (isRibbon_graphTwist (C := C)) (liftExpr T') _
    (figure_liftOpen hD')
  have hev : eval (graphTwist (C := C)) (liftExpr T) = eval graphTwist (liftExpr T') :=
    (cancel_mono (rowEval _).inv).1 ((cancel_epi (rowEval _).hom).1 (e.symm.trans (hv.trans e')))
  have hc : Arrow.mk (classHom T) = Arrow.mk (classHom T') := by
    rw [← arrow_eval_liftExpr, ← arrow_eval_liftExpr, hev]
  exact Row.isotopic (FreeAb.single_injective (Arrow.mk_injective _ _ hc))

end FurtherNotions.RibbonPresentation

end
