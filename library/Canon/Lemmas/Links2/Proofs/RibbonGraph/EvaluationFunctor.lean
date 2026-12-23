import Canon.Lemmas.Links2.Proofs.RibbonGraph.Evaluation
import Canon.TensorCat.TangleCalculus

/-!
# The evaluation functor on ribbon diagrams and the graphical calculus

The proofs extend an evaluation of the ribbon diagrams over the square between centred boundaries to
a functor on the category of these diagrams (`RibbonGraphB.IsCentredEvaluation.functor`). The
official functor of Reshetikhin and Turaev is the graphical calculus
`TensorCat.RibbonStructure.tangleCalculus`, on the category of expressions in elementary graphs up
to isotopy. The conditions on an evaluation leave its values on cups, caps and coupons open. The two
functors agree on all drawings of expressions exactly when the evaluation takes the values of the
graphical calculus on these three kinds of elementary graphs. The evaluation by values of
presentations does, and for it the two functors agree on all diagrams.

## Main results

* `Published2.Links.RibbonGraph.functor_map_drawing_iff`: the inputs for which the functors agree.
* `Published2.Links.RibbonGraph.functor_map_presentedVal`: they agree for the values of diagrams.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  (k : Type w) [CommRing k] [Linear k V]

omit [MonoidalPreadditive V] [BraidedCategory V] [Preadditive V] [Linear k V] in
/-- A row of signed colours as a centred object of the category of ribbon diagrams. -/
def rowObject (X : FreeMonoidalCategory (V × Bool)) : (RibbonCat.centred k V).FullSubcategory :=
  ⟨boundary X, isCentred_boundary X⟩

/-- **The evaluation functor is the graphical calculus on drawings exactly when it is so on cups,
caps and coupons.** Let `ev` be an evaluation of the ribbon diagrams between centred boundaries, for
the twist of the ribbon structure `r`. Its functor takes the drawings of all expressions to the
morphisms which the expressions depict, up to the comparison of the objects of the rows, exactly
when the drawings of the cups, of the caps and of the coupons have the values of these
expressions. -/
theorem functor_map_drawing_iff [MonoidalLinear k V] (r : TensorCat.RibbonStructure V)
    {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
      (A.evalObj ⟶ B.evalObj)} (hev : IsCentredEvaluation r.twist ev) :
    (∀ {X Y : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V X Y)
      (E : Diagram (boundary X) (boundary Y)), E.figure = T.figure →
        (hev.functor k).map (ObjectProperty.homMk (E.toHom k) : rowObject k X ⟶ rowObject k Y) =
          (rowEval X).hom ≫ r.tangleCalculus.map (GraphCat.homMk T) ≫ (rowEval Y).inv) ↔
      (∀ W, HasValue r.twist ev (RibbonDiagramB.cup W)) ∧
        (∀ W, HasValue r.twist ev (RibbonDiagramB.cap W)) ∧
          ∀ X Y f, HasValue r.twist ev (RibbonDiagramB.coupon X Y f) := by
  have key : ∀ {X Y : FreeMonoidalCategory (V × Bool)} (E : Diagram (boundary X) (boundary Y)),
      (hev.functor k).map (ObjectProperty.homMk (E.toHom k) : rowObject k X ⟶ rowObject k Y) =
        ev (isCentred_boundary X) (isCentred_boundary Y) E := fun E =>
    hev.evalHom_toHom k (isCentred_boundary _) (isCentred_boundary _) E
  constructor
  · intro h
    exact ⟨fun W E hE => (key E).symm.trans (h _ E hE), fun W E hE => (key E).symm.trans (h _ E hE),
      fun X Y f E hE => (key E).symm.trans (h _ E hE)⟩
  · rintro ⟨hcup, hcap, hcoupon⟩ X Y T
    have h : HasValue r.twist ev T := by
      induction T with
      | id X => exact hasValue_id hev X
      | comp _ _ ihf ihg => exact ihf.comp hev ihg
      | tensor _ _ ihf ihg => exact ihf.tensor hev k ihg
      | struct s => exact hasValue_struct hev s
      | crossing X Y => exact hasValue_crossing hev k X Y
      | crossingInv X Y => exact hasValue_crossingInv hev k X Y
      | twist X => exact hasValue_twist hev k r.isRibbon.1 X
      | twistInv X => exact hasValue_twistInv hev k r.isRibbon.1 X
      | cup X => exact hcup X
      | cap X => exact hcap X
      | coupon X Y f => exact hcoupon X Y f
    exact fun E hE => (key E).trans (h E hE)

/-- **The evaluation functor of the values of diagrams is the graphical calculus.** On the diagram
`D` between centred boundaries it is the morphism which every expression that presents `D`
depicts. -/
theorem functor_map_presentedVal (r : TensorCat.RibbonStructure V) {A B : Boundary V}
    (hA : A.IsCentred) (hB : B.IsCentred) {D : Diagram A B}
    {T : RibbonDiagramB V (listRow A.colWord) (listRow B.colWord)} (h : IsExpression D T) :
    ((isCentredEvaluation_presentedVal r.isRibbon).functor k).map (ObjectProperty.homMk (D.toHom k) :
        (⟨A, hA⟩ : (RibbonCat.centred k V).FullSubcategory) ⟶ ⟨B, hB⟩) =
      eqToHom (evalObj_eq_obj A) ≫ r.tangleCalculus.map (GraphCat.homMk T) ≫
        eqToHom (evalObj_eq_obj B).symm :=
  ((isCentredEvaluation_presentedVal r.isRibbon).evalHom_toHom k hA hB D).trans
    (h.presentedVal_eq r.isRibbon hA hB)

end Published2.Links.RibbonGraph
