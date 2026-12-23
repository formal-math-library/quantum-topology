/-
The expressions of elementary ribbon graphs in the proofs and the official ones.
-/
import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Published2.ColouredRibbonGraph.Expression

/-!
# Expressions of elementary ribbon graphs

The proofs write an elementary tangle as an expression in the structure of a ribbon category.  Their
coupons remember how the rows of their ends are bracketed, where the rows of the official elementary
ribbon graphs are bracketed to the right.  Up to this rebracketing the expressions agree.

## Main definitions

* `Published2.Links.RibbonGraph.elementaryPiece`: the official elementary ribbon graph of an
  elementary tangle.

## Main results

* `Published2.Links.RibbonGraph.isotopicB_genExpression`: the expressions of an elementary tangle
  and of its official elementary ribbon graph agree.
* `Published2.Links.RibbonGraph.exists_genExpression`: every official expression of an elementary
  ribbon graph is one of the proofs.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon.SlicedTangle Published2.RibbonSlices Published2.ColouredRibbonGraph

noncomputable section

namespace Published2.Links.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of a row bracketed to the right, from the ends of a bracketed row. -/
private theorem tensorList_eq {X : FreeMonoidalCategory (C × Bool)} {s : List (C × Bool)}
    (h : ends X = s) :
    RibbonGraphB.tensorList (s.map signedObj) = RibbonGraphB.tensorList (endObjs X) := by
  rw [← h, endObjs_eq_map]

/-- The official elementary ribbon graph of an elementary tangle of the proofs: the colour of a
coupon is read on the rows bracketed to the right. -/
def elementaryPiece : (g : Generator C (BracketedColour C)) → Piece C g.src g.tgt
  | .crossing x y o => .crossing x y o
  | .cup x => .cup x.1 x.2
  | .cap x => .cap x.1 x.2
  | .coupon box => .coupon (eqToHom (tensorList_eq box.ends_source) ≫
      ((rowIso box.source).hom ≫ box.colour ≫ (rowIso box.target).inv) ≫
        eqToHom (tensorList_eq box.ends_target).symm)

/-- The rebracketing of a row is the one of its object. -/
private theorem rowMap_eq_rowIso {X : FreeMonoidalCategory (C × Bool)} (r : listRow (ends X) ⟶ X) :
    rowMap r = eqToHom ((obj_listRow _).trans (tensorList_eq rfl)) ≫ (rowIso X).hom := by
  have key {A A' B : C} (f : A ⟶ B) (g : A' ⟶ B) (h : A = A') (hfg : Arrow.mk f = Arrow.mk g) :
      f = eqToHom h ≫ g := by
    subst h
    rw [eqToHom_refl, Category.id_comp]
    exact Arrow.mk_injective _ _ hfg
  obtain ⟨r', hr'⟩ := exists_rowMap_eq_rowIso X
  exact key _ _ _ ((congrArg Arrow.mk (rowMap_eq r r')).trans hr')

/-- The colour of a coupon, moved to the rows bracketed to the right and back. -/
private theorem rowMap_comp_colour {X Y : FreeMonoidalCategory (C × Bool)}
    (a : X ⟶ listRow (ends X)) (b : listRow (ends Y) ⟶ Y) (f : obj X ⟶ obj Y) :
    rowMap a ≫ (eqToHom (obj_listRow (ends X)) ≫ (eqToHom (tensorList_eq (X := X) rfl) ≫
      ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫ eqToHom (tensorList_eq (X := Y) rfl).symm) ≫
        eqToHom (obj_listRow (ends Y)).symm) ≫ rowMap b = f := by
  have h1 : rowMap a ≫ rowMap (inv a) = 𝟙 (obj X) := by
    rw [← rowMap_comp, IsIso.hom_inv_id, rowMap_id]
  rw [rowMap_eq_rowIso] at h1
  rw [rowMap_eq_rowIso b]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (rowMap a), h1, Category.id_comp]

/-- **The expressions of elementary tangles agree**, for every crossing, minimum, maximum and
coupon: the expression of the proofs is the official one, with the rows of its ends rebracketed. -/
theorem isotopicB_genExpression (g : Generator C (BracketedColour C))
    (a : genSource g ⟶ listRow g.src) (b : listRow g.tgt ⟶ genTarget g) :
    IsotopicB (genExpression g)
      ((RibbonDiagramB.struct a).comp ((expression (elementaryPiece g)).comp (.struct b))) := by
  have key {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) (a : X ⟶ X)
      (b : Y ⟶ Y) : IsotopicB T ((RibbonDiagramB.struct a).comp (T.comp (.struct b))) := by
    rw [Subsingleton.elim a (𝟙 X), Subsingleton.elim b (𝟙 Y)]
    exact ((IsotopicB.comp (.struct_id X) ((IsotopicB.comp (.refl T) (.struct_id Y)).trans
      (.comp_id T))).trans (.id_comp T)).symm
  match g with
  | .crossing x y true => exact key _ _ _
  | .crossing x y false => exact key _ _ _
  | .cup (V, true) => exact key _ _ _
  | .cup (V, false) => exact key _ _ _
  | .cap (V, true) => exact key _ _ _
  | .cap (V, false) => exact key _ _ _
  | .coupon ⟨X, Y, hX, hY, f⟩ =>
    subst hX hY
    have h := IsotopicB.coupon_struct a (eqToHom (obj_listRow (ends X)) ≫
      (eqToHom (tensorList_eq (X := X) rfl) ≫ ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫
        eqToHom (tensorList_eq (X := Y) rfl).symm) ≫ eqToHom (obj_listRow (ends Y)).symm) b
    exact (congrArg (IsotopicB _) (congrArg (RibbonDiagramB.coupon X Y)
      (rowMap_comp_colour a b f)) ▸ h).symm

/-- Every official expression of an elementary ribbon graph is one of the proofs. -/
theorem exists_genExpression {l m : List (C × Bool)} (p : Piece C l m) :
    ∃ g : Generator C (BracketedColour C), genSource g = listRow l ∧ genTarget g = listRow m ∧
      HEq (genExpression g) (expression p) :=
  match p with
  | .crossing x y true => ⟨.crossing x y true, rfl, rfl, .rfl⟩
  | .crossing x y false => ⟨.crossing x y false, rfl, rfl, .rfl⟩
  | .cup V true => ⟨.cup (V, true), rfl, rfl, .rfl⟩
  | .cup V false => ⟨.cup (V, false), rfl, rfl, .rfl⟩
  | .cap V true => ⟨.cap (V, true), rfl, rfl, .rfl⟩
  | .cap V false => ⟨.cap (V, false), rfl, rfl, .rfl⟩
  | .coupon f => ⟨.coupon ⟨listRow l, listRow m, ends_listRow l, ends_listRow m,
      eqToHom (obj_listRow l) ≫ f ≫ eqToHom (obj_listRow m).symm⟩, rfl, rfl, .rfl⟩

end Published2.Links.RibbonGraph
