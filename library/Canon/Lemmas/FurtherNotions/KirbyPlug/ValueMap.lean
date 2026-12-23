/-
The value of a coloured ribbon diagram is natural in the category of colours.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.Recolour
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# The value of a diagram with its colours carried along a functor

A braided functor that is strict on objects and respects duals and twists carries the coloured
ribbon diagrams over the square to those of its target.  The value of the carried diagram is the
image of the value.

## Main results

* `FurtherNotions.KirbyPlug.rowValue_eq`: the values of a diagram and of the carried diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {F : C ⥤ V}

variable (hF : IsStrictOnObjects F) {A B : Boundary C} {A' B' : Boundary V}
  (hA : A'.pts = mapPt F '' A.pts) (hB : B'.pts = mapPt F '' B.pts)

/-- The curves, framings and squares of a diagram with carried colours. -/
def mapData (x : Σ Γ : RibbonGraphB, Γ.Colouring C ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) :
    Σ Γ : RibbonGraphB, Γ.Colouring V ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨x.1, mapColouring hF x.2.1, x.2.2⟩

/-- Deformable diagrams are carried to deformable diagrams. -/
theorem isDeformableTo_mapColours {T T' : Diagram A B} (h : T.IsDeformableTo T') :
    (mapColours hF hA hB T).IsDeformableTo (mapColours hF hA hB T') := by
  induction h with
  | rel T T' h =>
    obtain h | ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
    · exact .rel _ _ (Or.inl (by rw [figure_mapColours, figure_mapColours, h]))
    · refine .rel _ _ (Or.inr ⟨γ, ν, κ, hγ, hν, hκ, fun t ht => ?_, ?_, ?_⟩)
      · obtain ⟨S, hSt⟩ := hS t ht
        exact ⟨mapColours hF hA hB S, congrArg (mapData hF) hSt⟩
      · exact congrArg (mapData hF) h0
      · exact congrArg (mapData hF) h1
  | refl T => exact Relation.EqvGen.refl _
  | symm T T' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans T T' T'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

section Value

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {V : Type u'} [Category.{v'} V] [Preadditive V]
  [MonoidalCategory V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) (hθV : TensorCat.IsRibbon θV)
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- The value of a diagram between two rows, as a morphism between the objects of the rows. -/
def rowValue (T : Diagram (boundary X) (boundary Y)) : obj X ⟶ obj Y :=
  (rowEval X).inv ≫ T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) ≫
    (rowEval Y).hom

/-- Deformable diagrams between two rows have the same value. -/
theorem rowValue_eq_of_isDeformableTo {T T' : Diagram (boundary X) (boundary Y)}
    (h : T.IsDeformableTo T') : rowValue hθ T = rowValue hθ T' := by
  rw [rowValue, rowValue, h.presentedVal_eq]

/-- The value of a diagram that is drawn as a word of ribbons is the evaluation of this word. -/
theorem rowValue_eq_eval {T : Diagram (boundary X) (boundary Y)} {D : RibbonDiagramB C X Y}
    (h : T.figure = D.figure) : rowValue hθ T = eval θ D := by
  have e : T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) = _ :=
    hasValue_presentedVal hθ D T h
  rw [rowValue, e]
  simp

/-- **The value is natural in the category of colours.** -/
theorem rowValue_eq {F : C ⥤ V} [F.Braided] (hF : IsRecolouring F θ θV)
    (T : Diagram (boundary X) (boundary Y))
    (T' : Diagram (boundary ((mapRow F).obj X)) (boundary ((mapRow F).obj Y)))
    (h : T'.figure = mapSpaceFigure F T.figure) :
    rowValue hθV T' = eqToHom (hF.obj_mapRow X).symm ≫ F.map (rowValue hθ T) ≫
      eqToHom (hF.obj_mapRow Y) := by
  have hX := pts_boundary_mapRow F X
  have hY := pts_boundary_mapRow F Y
  obtain ⟨D, E, hE, hdef⟩ := T.exists_isDeformableTo_drawn
  have h1 : T'.IsDeformableTo (mapColours hF.toIsStrictOnObjects hX hY T) :=
    .rel _ _ (Or.inl (h.trans (figure_mapColours _ _ _ _).symm))
  have h2 : (mapColours hF.toIsStrictOnObjects hX hY E).figure = (mapDiagram hF D).figure := by
    rw [figure_mapColours, figure_mapDiagram, hE]
  rw [rowValue_eq_of_isDeformableTo hθV (h1.trans (isDeformableTo_mapColours _ _ _ hdef)),
    rowValue_eq_eval hθV h2, eval_mapDiagram, rowValue_eq_of_isDeformableTo hθ hdef,
    rowValue_eq_eval hθ hE]

end Value

end FurtherNotions.KirbyPlug

end
