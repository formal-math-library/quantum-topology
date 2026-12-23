import Canon.Bridge.Proofs.CGP.SlicedInverse
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureCouponNest
import Canon.Lemmas.Links2.Proofs.RibbonGraph.StraightCoupon
import Canon.Lemmas.FurtherNotions.Proofs.RibbonPresentation
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra
import Canon.RibbonDiagram.GraphCat

/-!
# The sliced diagram of one coupon

The sliced diagram `Canon.Skein.couponDiagram` consists of one coupon.  As an official ribbon graph
it is an elementary ribbon graph `RibbonGraphB.Diagram.IsElementaryGraph`, one coupon with straight
vertical ribbons on its bases, up to isotopy, for all lines of ends and all colours.

## Main results

* `Published2.Links.RibbonGraph.exists_isElementaryGraph_couponDiagram`
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (TangleEnd CouponColour)
open Canon.Skein (couponDiagram)
open RibbonDiagramB.OtherBridge RibbonSkein.OtherBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Units beside a morphism can be dropped. -/
theorem comp_beside_unit {D : Type*} [Category D] [MonoidalCategory D] {x y : D} (F : x ⟶ y)
    {p : x ⟶ 𝟙_ D ⊗ (x ⊗ 𝟙_ D)} {q : 𝟙_ D ⊗ (y ⊗ 𝟙_ D) ⟶ y}
    (hp : p ≫ (λ_ _).hom ≫ (ρ_ _).hom = 𝟙 x) (hq : (ρ_ _).inv ≫ (λ_ _).inv ≫ q = 𝟙 y) :
    p ≫ (𝟙 (𝟙_ D) ⊗ₘ (F ⊗ₘ 𝟙 (𝟙_ D))) ≫ q = F := by
  obtain rfl : q = (λ_ _).hom ≫ (ρ_ _).hom := by
    rw [← cancel_epi (λ_ _).inv, ← cancel_epi (ρ_ _).inv, hq]
    simp
  rw [id_tensorHom, tensorHom_id, leftUnitor_naturality_assoc, rightUnitor_naturality,
    reassoc_of% hp]

/-- Empty rows beside a ribbon graph and rebracketings of its rows into themselves do not change
it. -/
theorem isotopicB_beside_unit {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (a : X ⟶ FreeMonoidalCategory.unit.tensor (X.tensor .unit))
    (b : FreeMonoidalCategory.unit.tensor (Y.tensor .unit) ⟶ Y) :
    IsotopicB ((RibbonDiagramB.struct a).comp
      (((RibbonDiagramB.id .unit).tensor (f.tensor (RibbonDiagramB.id .unit))).comp
        (RibbonDiagramB.struct b))) f := by
  refine Quotient.exact (s := GraphCat.isotopy X Y) (comp_beside_unit (D := GraphCat C)
    (GraphCat.homMk f) (p := GraphCat.rebracket a) (q := GraphCat.rebracket b) ?_ ?_)
  · refine Eq.trans ?_ ((congrArg GraphCat.rebracket (Subsingleton.elim
      (a ≫ (λ_ _).hom ≫ (ρ_ _).hom) (𝟙 X))).trans (GraphCat.rebracket_id X))
    rw [GraphCat.rebracket_comp, GraphCat.rebracket_comp]
    rfl
  · refine Eq.trans ?_ ((congrArg GraphCat.rebracket (Subsingleton.elim
      ((ρ_ _).inv ≫ (λ_ _).inv ≫ b) (𝟙 Y))).trans (GraphCat.rebracket_id Y))
    rw [GraphCat.rebracket_comp, GraphCat.rebracket_comp]
    rfl

/-- Rebracketings below and above a ribbon graph are composed. -/
theorem isotopicB_struct_comp {X X' X'' Y Y' Y'' : FreeMonoidalCategory (C × Bool)}
    (a : X'' ⟶ X') (a' : X' ⟶ X) (f : RibbonDiagramB C X Y) (b' : Y ⟶ Y') (b : Y' ⟶ Y'') :
    IsotopicB ((RibbonDiagramB.struct a).comp (((RibbonDiagramB.struct a').comp
        (f.comp (RibbonDiagramB.struct b'))).comp (RibbonDiagramB.struct b)))
      ((RibbonDiagramB.struct (a ≫ a')).comp (f.comp (RibbonDiagramB.struct (b' ≫ b)))) :=
  ((IsotopicB.refl _).comp (.assoc _ _ _)).trans ((IsotopicB.assoc _ _ _).symm.trans
    ((IsotopicB.struct_comp _ _).symm.comp ((IsotopicB.assoc _ _ _).trans
      ((IsotopicB.refl _).comp (IsotopicB.struct_comp _ _).symm))))

variable [BraidedCategory C] [Canon.RibbonCategory C] {s t : List (TangleEnd C)}

/-- The official ribbon graph of the diagram of one coupon is that coupon. -/
theorem isotopicB_wordExpression_couponDiagram (g : CouponColour C s t) :
    IsotopicB (wordExpression (couponDiagram g).slices (couponDiagram g).isPath)
      (generatorExpression (.coupon g)) :=
  (isotopicB_struct_comp _ _ _ _ _).trans (isotopicB_beside_unit _ _ _)

/-- **The diagram of one coupon is an elementary ribbon graph.**  Every drawing of it can be
deformed into one coupon with straight vertical ribbons on its bases.  The colour of that coupon is
the colour of the diagram, without the units at the end of its two lines. -/
theorem exists_isElementaryGraph_couponDiagram (g : CouponColour C s t)
    {T : Diagram (boundary (nest s)) (boundary (nest t))}
    (hT : T.figure = (wordExpression (couponDiagram g).slices (couponDiagram g).isPath).figure) :
    ∃ (D : Diagram (boundary (nest s)) (boundary (nest t))) (c : Fin D.graph.coupons),
      D.IsElementaryGraph c ∧ T.IsDeformableTo D ∧
        Arrow.mk (D.colouring.coupon c) = labelArrow ⟨s, t, g⟩ := by
  obtain ⟨D, c, hc, hD, h⟩ := exists_isElementaryGraph_isDeformableTo (X := nest s) (Y := nest t) _
  exact ⟨D, c, hc, ((FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hT
    (figure_couponDrawing _)).1 (isotopicB_wordExpression_couponDiagram g)).trans hD,
    h.trans (labelArrow_nest g).symm⟩

end Published2.Links.RibbonGraph

end
