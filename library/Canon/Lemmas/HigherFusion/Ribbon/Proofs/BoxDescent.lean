import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ParameterDescent
import Canon.Lemmas.HigherFusion.Ribbon.BoxParam

/-!
# Descent along the simplices over the parameters of boxes

Let a diagram on the boxes with a simplex of a contractible simplicial set over their parameters be
injectively fibrant and only depend on the simplex of parameters up to weak equivalence.  Then its
sections over all the simplices are equivalent to its value at each of them.

## Main definitions

* `Supplements.boxesOver X`: the simplices of `X` over the parameters of boxes.
* `Supplements.boxRestrictions X J`: the restrictions of a box along the simplices of its
  parameters.

## Main result

* `Supplements.isWeakEquivalence_counit_boxesOver`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

section Lift

variable {C : Type} [SmallCategory C] {P : C ⥤ Type} {K : P.Elements ⥤ SSet.{0}} {B : C ⥤ SSet.{0}}

/-- A map before the map to sections that a map to values gives. -/
theorem descend.comp_lift {B' : C ⥤ SSet.{0}} (u : B' ⟶ B) (k : CategoryOfElements.π P ⋙ B ⟶ K) :
    u ≫ lift k = lift (Functor.whiskerLeft (CategoryOfElements.π P) u ≫ k) :=
  NatTrans.ext <| funext fun _ => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun b =>
    Subtype.ext <| funext fun w => funext fun f =>
      congrArg (fun t => (k.app w).app m (t.app m b)) (u.naturality f).symm

/-- The values of the map to sections that a map to values gives. -/
theorem descend.lift_counit (k : CategoryOfElements.π P ⋙ B ⟶ K) (w : P.Elements) :
    (lift k).app w.1 ≫ (counit K).app w = k.app w :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun b =>
    congrArg (fun t => (k.app w).app m (t.app m b)) (B.map_id w.1)

end Lift

/-- The box restricted along an operator on its parameters. -/
def restrictBox (J : BoxCell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.cell.dim + 1)) : BoxCell :=
  J.cell.restrictParam α

/-- An operator to a cell whose operator on the parameters factors is an operator to the restricted
cell. -/
def operatorFactor {K J : BoxCell} (e : K ⟶ J) {m : ℕ} (α : Fin (m + 1) →o Fin (J.cell.dim + 1))
    (β : Fin (K.cell.dim + 1) →o Fin (m + 1)) (h : e.1.1 = α.comp β) : K ⟶ restrictBox J α :=
  ⟨(β, e.1.2), fun i j s => by
    have h' : ExtSimplex.map α (ExtSimplex.map β s) = ExtSimplex.map e.1.1 s := by
      rw [h]
      exact (ExtSimplex.map_comp β α s).symm
    have := e.2 i j s
    rw [← h'] at this
    exact this⟩

/-- The simplices of a simplicial set over the parameters of boxes. -/
abbrev boxesOver (X : SSet.{0}) : BoxCellᵒᵖ ⥤ Type :=
  boxParam.op ⋙ X

variable (X : SSet.{0}) (J : BoxCell)

/-- The restrictions of a box along the simplices of its parameters. -/
def boxRestrictions : (Δ[J.cell.dim] ⊗ X).Elements ⥤ ArrowsTo (boxesOver X) (op J) where
  obj w := ⟨⟨op (restrictBox J (simplexOperator w)), w.2.2⟩,
    (restrictOperator J.cell (simplexOperator w)).op⟩
  map {w w'} f := ⟨⟨(operatorFactor (J := J) (restrictOperator J.cell (simplexOperator w'))
      (simplexOperator w) f.1.unop.toOrderHom (simplexOperator_eq f)).op, congrArg Prod.snd f.2⟩,
    congrArg Quiver.Hom.op (Subtype.ext (Prod.ext (simplexOperator_eq f).symm rfl))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplices of the parameters of a box along which operators to it go. -/
def boxParameters : ArrowsTo (boxesOver X) (op J) ⥤ (Δ[J.cell.dim] ⊗ X).Elements where
  obj q := (Δ[J.cell.dim] ⊗ X).elementsMk (op (boxParam.obj q.1.1.unop))
    ⟨SSet.stdSimplex.objEquiv.symm (boxParam.map q.2.unop), q.1.2⟩
  map {_ q'} u := ⟨(boxParam.map u.1.1.unop).op, Prod.ext
    (congrArg (fun g : op J ⟶ q'.1.1 => SSet.stdSimplex.objEquiv.symm (boxParam.map g.unop)) u.2)
      u.1.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A simplex of parameters is the one along which the restriction goes. -/
def boxRestrictions.unit : 𝟭 _ ⟶ boxRestrictions X J ⋙ boxParameters X J where
  app w := ⟨𝟙 w.1, (Δ[J.cell.dim] ⊗ X : SSet.{0}).map_id_apply _ _⟩
  naturality _ _ _ := rfl

/-- Operators factor through restrictions. -/
def boxRestrictions.counit : boxParameters X J ⋙ boxRestrictions X J ⟶ 𝟭 _ where
  app q := ⟨⟨(operatorFactor q.2.unop (simplexOperator ((boxParameters X J).obj q)) OrderHom.id
      rfl).op, X.map_id_apply _ _⟩, rfl⟩
  naturality q q' u := by
    have h : u.1.1.unop ≫ q.2.unop = q'.2.unop := congrArg Quiver.Hom.unop u.2
    exact Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op (Subtype.ext (Prod.ext rfl
      (congrArg (fun e : q'.1.1.unop ⟶ J => e.1.2) h.symm)))))

/-- The triangle identity at the restrictions. -/
theorem boxRestrictions.triangle (w : (Δ[J.cell.dim] ⊗ X).Elements) :
    (boxRestrictions X J).map ((unit X J).app w) ≫
      (counit X J).app ((boxRestrictions X J).obj w) = 𝟙 _ :=
  rfl

variable {X}

/-- **Descent along the simplices over the parameters of boxes.** If a diagram is injectively
fibrant and its maps along operators that keep the numbers of intervals are weak equivalences, its
sections over the simplices of a contractible simplicial set have its values. -/
theorem isWeakEquivalence_counit_boxesOver (hX : IsWeakEquivalence (toUnit X))
    {H : (boxesOver X).Elements ⥤ SSet.{0}} (hH : IsInjectivelyFibrant H)
    (hc : ∀ {x y : (boxesOver X).Elements} (f : x ⟶ y), IsIso (BoxCell.toIndex.map f.1.unop) →
      IsWeakEquivalence (H.map f)) (w : (boxesOver X).Elements) :
    IsWeakEquivalence ((descend.counit H).app w) := by
  let J : BoxCell := w.1.unop
  have hT {v v' : (Δ[J.cell.dim] ⊗ X).Elements} (f : v ⟶ v') :
      IsWeakEquivalence (H.map ((boxRestrictions X J).map f).1) :=
    hc _ (inferInstanceAs (IsIso (𝟙 (BoxCell.toIndex.obj J))))
  let y : (Δ[J.cell.dim] ⊗ X : SSet.{0}) _⦋J.cell.dim⦌ := (SSet.stdSimplex.objEquiv.symm (𝟙 _), w.2)
  have h₁ := isWeakEquivalence_of_rlp_monomorphisms (descend.rlp_monomorphisms_eval hH
    (boxRestrictions.unit X J) (boxRestrictions.counit X J) (boxRestrictions.triangle X J) hT y
      (anodyneExtensions_graph hX w.2))
  let v₀ := (Δ[J.cell.dim] ⊗ X : SSet.{0}).elementsMk _ y
  let f : w ⟶ ((boxRestrictions X J).obj v₀).1 :=
    ⟨(restrictOperator J.cell (simplexOperator v₀)).op, X.map_id_apply _ _⟩
  refine .of_comp_right (hc f (inferInstanceAs (IsIso (𝟙 (BoxCell.toIndex.obj J))))) ?_
  exact (congrArg IsWeakEquivalence (descend.eval_map (H := H) (q := ⟨w, 𝟙 w.1⟩)
    (q' := (boxRestrictions X J).obj v₀)
      ⟨f, show 𝟙 w.1 ≫ f.1 = f.1 from Category.id_comp f.1⟩)).mpr h₁

end Supplements

end
