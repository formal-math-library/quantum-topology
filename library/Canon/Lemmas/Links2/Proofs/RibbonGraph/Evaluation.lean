import Canon.Lemmas.Links2.Proofs.RibbonGraph.Rows
import Canon.Lemmas.FurtherNotions.KirbyPlug.Proofs.CentredValue
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Rows

/-!
# The values of ribbon diagrams are values of expressions

The proofs give a ribbon diagram over the square between centred boundaries a value in a ribbon
category by cutting the diagram along tails of its coupons (`RibbonGraphB.Diagram.val`). The
official notion is the functor of Reshetikhin and Turaev on expressions in elementary graphs
(`RibbonDiagramB.eval`). Every diagram can be deformed into the drawing of an expression, once its
ends are slid to the places of rows, and the value of a diagram without closed ribbons is the value
of every such expression. The value of a diagram with closed ribbons is that of a presentation of
the diagram (`RibbonGraphB.Diagram.presentedVal`), and agrees with the value of the expression too.

## Main definitions

* `Published2.Links.RibbonGraph.IsExpression`: the expression presents the diagram.

## Main results

* `Published2.Links.RibbonGraph.exists_isExpression`: every diagram is presented by an expression.
* `Published2.Links.RibbonGraph.IsExpression.val_eq`: for diagrams without closed ribbons the two
  values agree.
* `Published2.Links.RibbonGraph.IsExpression.presentedVal_eq`: the same for all diagrams.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB
open FurtherNotions.KirbyPlug (IsUpright exists_isUpright)

noncomputable section

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V}

/-- The expression `T` presents the diagram `D` between centred boundaries: its rows list the
colours and directions of the points of the two boundaries, and when `D` is continued by ribbons in
the plane of the picture, nowhere horizontal and framed towards the viewer, to the places of the two
rows, it can be deformed into a drawing of `T`. -/
def IsExpression (D : Diagram A B) (T : RibbonDiagramB V (listRow A.colWord) (listRow B.colWord)) :
    Prop :=
  ∃ (K : Diagram (boundary (listRow A.colWord)) A) (L : Diagram B (boundary (listRow B.colWord)))
    (S : Diagram (boundary (listRow A.colWord)) B)
    (H E : Diagram (boundary (listRow A.colWord)) (boundary (listRow B.colWord))),
    IsUpright K.figure ∧ IsUpright L.figure ∧ K.IsStack D S ∧ S.IsStack L H ∧
      H.IsDeformableTo E ∧ E.figure = T.figure

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The boundary of the row of a list has the colours and directions of the list. -/
theorem colWord_boundary_listRow (w : List (V × Bool)) : (boundary (listRow w)).colWord = w :=
  (colWord_boundary _).trans (ends_listRow _)

/-- Every diagram between centred boundaries is presented by an expression. -/
theorem exists_isExpression (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B) :
    ∃ T, IsExpression D T := by
  obtain ⟨K, hK⟩ := exists_isUpright (isCentred_boundary _) hA (colWord_boundary_listRow A.colWord)
  obtain ⟨L, hL⟩ := exists_isUpright hB (isCentred_boundary _)
    (colWord_boundary_listRow B.colWord).symm
  obtain ⟨S, hS⟩ := K.exists_isStack D
  obtain ⟨H, hH⟩ := S.exists_isStack L
  obtain ⟨T, E, hE, hdef⟩ := H.exists_isDeformableTo_drawn
  exact ⟨T, K, L, S, H, E, hK, hL, hS, hH, hdef, hE⟩

/-- The comparison of the evaluation of the boundary of a row that is bracketed to the right with
the object of the row is an identity. -/
theorem rowEval_listRow (w : List (V × Bool)) :
    rowEval (listRow w) = eqToIso ((evalObj_eq_obj _).trans
      (congrArg (fun w => obj (listRow w)) (colWord_boundary_listRow w))) := by
  have key : ∀ {P Q R : V} (e : P = Q) (i : Q ≅ R) (h : P = R), Arrow.mk i.hom = Arrow.mk (𝟙 R) →
      eqToIso e ≪≫ i = eqToIso h := by
    rintro P Q R rfl i h hi
    obtain rfl := h
    ext
    simpa using Arrow.mk_injective _ _ hi
  exact key _ _ _ (StandardForms.SkeinBaseChange.arrow_rowIso_listRow w)

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {D : Diagram A B} {T : RibbonDiagramB V (listRow A.colWord) (listRow B.colWord)}

/-- **The value of a diagram is the value of its expressions.** -/
theorem IsExpression.presentedVal_eq (h : IsExpression D T) (hθ : TensorCat.IsRibbon θ)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    D.presentedVal hθ hA hB =
      eqToHom (evalObj_eq_obj A) ≫ eval θ T ≫ eqToHom (evalObj_eq_obj B).symm := by
  obtain ⟨K, L, S, H, E, hK, hL, hS, hH, hdef, hE⟩ := h
  have e := hasValue_presentedVal hθ T E hE
  have e' := hdef.presentedVal_eq hθ (isCentred_boundary _) (isCentred_boundary _)
  rw [hH.presentedVal_eq hθ (isCentred_boundary _) hB (isCentred_boundary _),
    hS.presentedVal_eq hθ (isCentred_boundary _) hA hB,
    hK.presentedVal_eq hθ (isCentred_boundary _) hA (colWord_boundary_listRow _),
    hL.presentedVal_eq hθ hB (isCentred_boundary _) (colWord_boundary_listRow _).symm] at e'
  rw [rowEval_listRow, rowEval_listRow, eqToIso.hom, eqToIso.inv] at e
  have key : ∀ {P P' Q Q' R S : V} (a : P = Q) (b : R = S) (c : P = P') (d : Q' = S) (f : Q ⟶ R)
      (g : P' ⟶ Q') (hq : Q = P') (hr : Q' = R),
      (eqToHom a ≫ f) ≫ eqToHom b = eqToHom c ≫ g ≫ eqToHom d → f = eqToHom hq ≫ g ≫ eqToHom hr := by
    rintro P P' Q Q' R S rfl rfl rfl rfl f g - - h
    simpa using h
  exact key _ _ _ _ _ _ _ _ (e'.trans e)

/-- **The two values agree** on the diagrams without closed ribbons: the value found by cutting the
diagram along tails of its coupons is the value, under the functor of Reshetikhin and Turaev, of
every expression that presents the diagram. -/
theorem IsExpression.val_eq (h : IsExpression D T) (hθ : TensorCat.IsRibbon θ)
    (hD : ∀ r, D.graph.annular r = false) (hA : A.IsCentred) (hB : B.IsCentred) :
    D.val hθ hA hB = eqToHom (evalObj_eq_obj A) ≫ eval θ T ≫ eqToHom (evalObj_eq_obj B).symm :=
  (Diagram.presentedVal_eq_val hθ hA hB hD).symm.trans (h.presentedVal_eq hθ hA hB)

end Published2.Links.RibbonGraph
