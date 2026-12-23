/-
A closed ribbon with a colour of its own and its recolourings.
-/
import Canon.Lemmas.CGP.HopfRecolouring
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# One component of a link beside a strand

If the points of one colour in a closed diagram without coupons have at most two horizontal
tangents, they lie on one ribbon, and recolouring this ribbon changes the colour in the figure. So
the graphs closed from below by the little arc of one component are the recolourings of one
diagram of the cube.

## Main results

* `FurtherTheory.RedCircle.exists_isRecolouring_relabel`: the ribbon of a colour, recoloured.
* `FurtherTheory.RedCircle.exists_isRecolouring_isPresentedBy`: one diagram for all colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB Lyubashenko
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherTheory.RedCircle

section Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a colour `Y` whose points with a horizontal tangent are at most two lie on one
ribbon, and recolouring it by `X` puts `X` in the place of `Y` in the figure. -/
theorem exists_isRecolouring_relabel
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (h2 : D.figure.2 = ∅) {Y : C}
    {P Q : ℝ × ℝ × ℝ} (hh : (relabel (fun X W => X = Y ∧ W = Y) D.figure).horizontal ⊆ {P, Q})
    (hY : Y ∈ D.figure.colours) :
    ∃ ρ : Fin D.graph.ribbons, ∀ X : Fin 1 → C, ∃ D', D.IsRecolouring (fun _ => ρ) X D' ∧
      D'.figure = relabel (fun Z W => Z = Y ∧ W = X 0 ∨ Z ≠ Y ∧ W = Z) D.figure := by
  obtain ⟨_, ⟨ρ, _, _, _, _, _, _, _, rfl⟩, hρ⟩ := hY
  replace hρ : D.colouring.ribbon ρ = Y := hρ
  refine ⟨ρ, fun X => ?_⟩
  obtain ⟨D', hD'⟩ := D.exists_isRecolouring_of_annular (fun _ : Fin 1 => ρ)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => D.annular_of_closed h2 ρ) X
  refine ⟨D', hD', (hD'.figure_eq_relabel fun _ r h =>
    ribbon_eq_of_colour D h2 hh (h.trans hρ) hρ).trans ?_⟩
  simp [hρ]

/-- The drawing of the left unitor of a strand. -/
theorem figure_leftUnitor_hom (V : C) :
    (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).hom :
      RibbonDiagramB C _ _).figure =
      (point (V, true)).tubeFigure ((Block.rHalf.comp Block.one).slide Block.one) := by
  change ⨆ z ∈ [((Block.rHalf.comp Block.one, Block.one), ((V, true) : C × Bool))], _ = _
  simp

/-- The drawing of the inverse of the left unitor of a strand. -/
theorem figure_leftUnitor_inv (V : C) :
    (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).inv :
      RibbonDiagramB C _ _).figure =
      (point (V, true)).tubeFigure (Block.one.slide (Block.rHalf.comp Block.one)) := by
  change ⨆ z ∈ [((Block.one, Block.rHalf.comp Block.one), ((V, true) : C × Bool))], _ = _
  simp

end Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The drawing of the little arc of one component beside a strand. -/
theorem figure_bottomArcs (X : Fin 1 → C) (V : C) :
    (bottomArcs 1 X V).figure =
      ((point (V, true)).tubeFigure (Block.one.slide (Block.rHalf.comp Block.one))).map
        (squeeze false) ⊔ ((nestedCup (.of (X 0, false))).figure.map
          (Block.tube fun _ => Block.lHalf) ⊔
        (point (V, true)).cylinder.map (Block.tube fun _ => Block.rHalf)).map (squeeze true) := by
  rw [← figure_leftUnitor_inv]
  rfl

/-- The little arc in another colour. -/
theorem relabel_bottomArcs {R : C → C → Prop} {V : C} {X X' : Fin 1 → C}
    (hV : ∀ W, R V W ↔ W = V) (hX : ∀ W, R (X 0) W ↔ W = X' 0) :
    relabel R (bottomArcs 1 X V).figure = (bottomArcs 1 X' V).figure := by
  simp only [figure_bottomArcs, nestedCup, figure, boundary, arcsFigure_point, relabel_sup,
    relabel_map, relabel_cylinder_point hV, relabel_arcFigure hX, relabel_tubeFigure_point hV,
    relabel_tubeFigure_point hX, relabel_cylinder_point hX]

/-- The little arc has one point with a horizontal tangent. -/
theorem horizontal_relabel_bottomArcs (R : C → C → Prop) (V : C) (X : Fin 1 → C) :
    ∃ p, (relabel R (bottomArcs 1 X V).figure).horizontal ⊆ {p} := by
  have h1 : ContDiff ℝ ∞ fun t => Block.fullTurn (1 - t) :=
    Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id)
  simp only [figure_bottomArcs, nestedCup, figure, boundary, arcsFigure_point, relabel_sup,
    relabel_map, Figure.horizontal_sup, Figure.horizontal_map_squeeze,
    Figure.horizontal_map_tube_const, horizontal_relabel_cylinder,
    horizontal_relabel_tubeFigure R _ (Block.contDiff_slide _ _),
    horizontal_relabel_tubeFigure R _ h1, horizontal_relabel_tubeFigure R _ (contDiff_cross _ _ _),
    image_empty, union_empty, empty_union, image_image]
  exact ⟨_, image_horizontal_relabel_arcFigure_subset R _ _ _⟩

/-- **One diagram for all colours.** Let the expressions `T X` differ by the colour of one arc with
one point with a horizontal tangent. Closed below by the little arc, they present the recolourings
of one ribbon of a diagram of the cube. -/
theorem exists_isRecolouring_isPresentedBy {V Y : C} (hY : Y ≠ V)
    (T : ∀ X : Fin 1 → C, RibbonDiagramB C (bottomRow 1 X V) (.of (V, true)))
    (hd : (T fun _ => Y).IsDrawn) (h2 : (T fun _ => Y).figure.2 = ∅)
    (hT : ∀ (R : C → C → Prop) (X X' : Fin 1 → C), (∀ W, R V W ↔ W = V) →
      (∀ W, R (X 0) W ↔ W = X' 0) → relabel R (T X).figure = (T X').figure)
    (hh : ∀ R, ∃ p, (relabel R (T fun _ => Y).figure).horizontal ⊆ {p}) :
    ∃ (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin 1 → Fin G.graph.ribbons),
      G.figure = (RibbonDiagramB.closure
        ((bottomArcs 1 (fun _ => Y) V).comp (T fun _ => Y))).figure ∧
      ∀ X, ∃ G', G.IsRecolouring κ X G' ∧
        G'.IsPresentedBy (RibbonDiagramB.closure ((bottomArcs 1 X V).comp (T X))) := by
  obtain ⟨G, hG⟩ : ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty, G.figure =
      (RibbonDiagramB.closure ((bottomArcs 1 (fun _ => Y) V).comp (T fun _ => Y))).figure :=
    ((isDrawn_of_couponsDrawn _ (by simp [bottomArcs, nestedCup, CouponsDrawn])).comp hd).closure
  have h2G : G.figure.2 = ∅ := by
    rw [hG]
    refine figure_closure_snd _ ?_
    simp only [figure, figure_bottomArcs, nestedCup, Figure.map, Prod.snd_sup, h2, image_empty,
      Boundary.tubeFigure_snd]
    simp [Boundary.cylinder, boundary, arcsFigure_point, arcFigure]
  have hYG : Y ∈ G.figure.colours := by
    rw [hG]
    refine strandColours_subset_colours_figure _ ?_
    simp [RibbonDiagramB.closure, bottomArcs, nestedCup, strandColours]
  obtain ⟨p, hp⟩ := horizontal_relabel_bottomArcs (fun Z W => Z = Y ∧ W = Y) V fun _ => Y
  obtain ⟨q, hq⟩ := hh fun Z W => Z = Y ∧ W = Y
  obtain ⟨ρ, hρ⟩ := exists_isRecolouring_relabel G h2G (by
    rw [hG, horizontal_relabel_closure (by simp [hY.symm])]
    simp only [figure, relabel_sup, relabel_map, Figure.horizontal_sup,
      Figure.horizontal_map_squeeze, image_union, image_image]
    exact union_subset_union ((image_mono hp).trans image_singleton.subset)
      ((image_mono hq).trans image_singleton.subset)) hYG
  refine ⟨G, fun _ => ρ, hG, fun X => ?_⟩
  obtain ⟨G', h, e⟩ := hρ X
  refine ⟨G', h, G', ?_, Diagram.IsDeformableTo.refl _⟩
  rw [e, hG]
  have hV : ∀ W, (V = Y ∧ W = X 0 ∨ V ≠ Y ∧ W = V) ↔ W = V := by simp [hY.symm]
  have hX : ∀ W, (Y = Y ∧ W = X 0 ∨ Y ≠ Y ∧ W = Y) ↔ W = X 0 := by simp
  refine relabel_closure hV ?_
  simp only [figure, relabel_sup, relabel_map]
  rw [relabel_bottomArcs hV hX, hT _ (fun _ => Y) X hV hX]

end FurtherTheory.RedCircle

end
