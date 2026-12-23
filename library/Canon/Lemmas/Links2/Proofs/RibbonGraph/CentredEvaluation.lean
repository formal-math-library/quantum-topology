/-
Evaluations of ribbon diagrams and the functor of Reshetikhin and Turaev.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.EvaluationFunctor

/-!
# Evaluations of ribbon diagrams and the graphical calculus

The proofs ask of an evaluation of the ribbon diagrams over the square in a ribbon category some
properties of the functor of Reshetikhin and Turaev (`RibbonGraphB.IsCentredEvaluation`).  The
official functor, the graphical calculus `TensorCat.RibbonStructure.tangleCalculus`, has them.  It
is the only evaluation that has them, does not change under deformations of diagrams, and has the
right values on cups, caps and coupons.

## Main results

* `Published2.Links.RibbonGraph.isCentredEvaluation_iff`: the evaluation is the graphical calculus
  exactly when it has these properties.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB
open FurtherNotions.KirbyPlug (IsUpright)

noncomputable section

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B → (A.evalObj ⟶ B.evalObj)}

/-- An evaluation that has the values of the graphical calculus on cups, caps and coupons has them
on all expressions. -/
private theorem hasValue_of_elementary {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsTwist θ)
    (hev : IsCentredEvaluation θ ev) (hcup : ∀ W, HasValue θ ev (RibbonDiagramB.cup W))
    (hcap : ∀ W, HasValue θ ev (RibbonDiagramB.cap W))
    (hcoupon : ∀ X Y f, HasValue θ ev (RibbonDiagramB.coupon X Y f))
    {X Y : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V X Y) : HasValue θ ev T := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  induction T with
  | id X => exact hasValue_id hev X
  | comp _ _ ihf ihg => exact ihf.comp hev ihg
  | tensor _ _ ihf ihg => exact ihf.tensor hev ℤ ihg
  | struct s => exact hasValue_struct hev s
  | crossing X Y => exact hasValue_crossing hev ℤ X Y
  | crossingInv X Y => exact hasValue_crossingInv hev ℤ X Y
  | twist X => exact hasValue_twist hev ℤ hθ X
  | twistInv X => exact hasValue_twistInv hev ℤ hθ X
  | cup X => exact hcup X
  | cap X => exact hcap X
  | coupon X Y f => exact hcoupon X Y f

/-- **Which evaluations are the graphical calculus.**  Let `ev` give a morphism of the ribbon
category `V` to every ribbon diagram between centred boundaries.  This is always the value, under
the functor of Reshetikhin and Turaev, of the expressions that present the diagram exactly when `ev`
is an evaluation in the sense of the proofs, does not change when a diagram is deformed, and has the
values of this functor on the drawings of cups, caps and coupons. -/
theorem isCentredEvaluation_iff (r : TensorCat.RibbonStructure V) :
    (IsCentredEvaluation r.twist ev ∧
      (∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B},
        D.IsDeformableTo D' → ev hA hB D = ev hA hB D') ∧
      (∀ W, HasValue r.twist ev (RibbonDiagramB.cup W)) ∧
      (∀ W, HasValue r.twist ev (RibbonDiagramB.cap W)) ∧
      ∀ X Y f, HasValue r.twist ev (RibbonDiagramB.coupon X Y f)) ↔
    ∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
      (T : RibbonDiagramB V (listRow A.colWord) (listRow B.colWord)), IsExpression D T →
        ev hA hB D = eqToHom (evalObj_eq_obj A) ≫ r.tangleCalculus.map (GraphCat.homMk T) ≫
          eqToHom (evalObj_eq_obj B).symm := by
  constructor
  · rintro ⟨hev, hdef, hcup, hcap, hcoupon⟩ A B hA hB D T ⟨K, L, S, H, E, hK, hL, hS, hH, hHE, hE⟩
    have e := hasValue_of_elementary r.isRibbon.1 hev hcup hcap hcoupon T E hE
    have e' := hdef (isCentred_boundary _) (isCentred_boundary _) hHE
    have up : ∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) {K : Diagram A B}
        (_ : IsUpright K.figure) (h : A.colWord = B.colWord), ev hA hB K =
          eqToHom (congrArg tensorList (by rw [A.map_ptObj_pointList, B.map_ptObj_pointList, h])) :=
      fun {A B} hA hB {K} hK h => hev.upright hA hB K _
        (by rw [A.map_ptObj_pointList, B.map_ptObj_pointList, h]) hK.2 hK.1
    rw [hev.stack (isCentred_boundary _) hB (isCentred_boundary _) hH,
      hev.stack (isCentred_boundary _) hA hB hS,
      up (isCentred_boundary _) hA hK (colWord_boundary_listRow _),
      up hB (isCentred_boundary _) hL (colWord_boundary_listRow _).symm] at e'
    rw [rowEval_listRow, rowEval_listRow, eqToIso.hom, eqToIso.inv] at e
    have key : ∀ {P P' Q Q' R S : V} (a : P = Q) (b : R = S) (c : P = P') (d : Q' = S) (f : Q ⟶ R)
        (g : P' ⟶ Q') (hq : Q = P') (hr : Q' = R),
        (eqToHom a ≫ f) ≫ eqToHom b = eqToHom c ≫ g ≫ eqToHom d →
          f = eqToHom hq ≫ g ≫ eqToHom hr := by
      rintro P P' Q Q' R S rfl rfl rfl rfl f g - - h
      simpa using h
    exact key _ _ _ _ _ _ _ _ (e'.trans e)
  · intro h
    have e : @ev = fun {A B} hA hB D => D.presentedVal r.isRibbon hA hB := by
      funext A B hA hB D
      obtain ⟨T, hT⟩ := exists_isExpression hA hB D
      exact (h hA hB D T hT).trans (hT.presentedVal_eq r.isRibbon hA hB).symm
    rw [e]
    exact ⟨isCentredEvaluation_presentedVal r.isRibbon,
      fun {_ _} hA hB {_ _} h => h.presentedVal_eq r.isRibbon hA hB,
      fun _ => hasValue_presentedVal r.isRibbon _, fun _ => hasValue_presentedVal r.isRibbon _,
      fun _ _ _ => hasValue_presentedVal r.isRibbon _⟩

end Published2.Links.RibbonGraph
