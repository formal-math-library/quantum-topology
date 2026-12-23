/-
The braiding, the twist and the duals of the category of coloured ribbon tangles.
-/
import Canon.Lemmas.RibbonDiagram.RowRibbon
import Canon.RibbonDiagram.TangleCat

/-!
# Coloured ribbon tangles form a ribbon category

The category of coloured ribbon graphs `RibbonDiagramB.GraphCat C` and the category of coloured
ribbon tangles `RibbonDiagramB.TangleCat C` are ribbon categories: the braiding is the crossing of
two rows, the twist is the full twist of a row, and the dual of a row is the reversed row with
nested cups and caps.

* `FurtherTheory.RibbonTangles.isRibbon_graphTwist`: the ribbon graphs.
* `FurtherTheory.RibbonTangles.isRibbon_tangleTwist`: the ribbon tangles.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB

noncomputable section

namespace FurtherTheory.RibbonTangles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The category of coloured ribbon graphs is braided by the crossings of rows. -/
@[instance_reducible]
def graphBraided : BraidedCategory (GraphCat C) :=
  inferInstanceAs (BraidedCategory (Row C))

/-- The dual of a row of ends of ribbon graphs is the reversed row, with nested cups and caps. -/
@[instance_reducible]
def graphRigid : RightRigidCategory (GraphCat C) :=
  Row.rightRigid (C := C)

attribute [local instance] graphBraided graphRigid

/-- The full twists of the rows, as a twist of the category of coloured ribbon graphs. -/
def graphTwist : 𝟭 (GraphCat C) ≅ 𝟭 (GraphCat C) :=
  Row.twist (C := C)

/-- The category of coloured ribbon graphs is a ribbon category. -/
theorem isRibbon_graphTwist : TensorCat.IsRibbon (graphTwist (C := C)) :=
  Row.isRibbon (C := C)

/-- The crossings are ribbon tangles. -/
theorem tangles_isStableUnderBraiding : (GraphCat.tangles C).IsStableUnderBraiding where
  braiding_hom_mem X Y := ⟨RibbonDiagramB.crossing X Y, trivial, rfl⟩
  braiding_inv_mem X Y := ⟨RibbonDiagramB.crossingInv X Y, trivial, rfl⟩

attribute [local instance] tangles_isStableUnderBraiding

/-- The category of coloured ribbon tangles is braided by the crossings of rows. -/
@[instance_reducible]
def tangleBraided : BraidedCategory (TangleCat C) :=
  inferInstanceAs (BraidedCategory (WideSubcategory (GraphCat.tangles C)))

attribute [local instance] tangleBraided

/-- The nested cups over a row have no coupon. -/
theorem isTangle_nestedCup : ∀ X : FreeMonoidalCategory (C × Bool), IsTangle (nestedCup X)
  | .of (_, true) => trivial
  | .of (_, false) => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | .unit => trivial
  | .tensor X Y => ⟨isTangle_nestedCup X,
      ⟨⟨trivial, ⟨trivial, isTangle_nestedCup Y⟩, trivial⟩, trivial⟩, trivial⟩

/-- The nested caps over a row have no coupon. -/
theorem isTangle_nestedCap : ∀ X : FreeMonoidalCategory (C × Bool), IsTangle (nestedCap X)
  | .of (_, true) => trivial
  | .of (_, false) => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | .unit => trivial
  | .tensor X Y => ⟨⟨trivial, trivial, trivial,
      ⟨isTangle_nestedCap X, trivial⟩, trivial⟩, isTangle_nestedCap Y⟩

/-- A row of signed colours, as an object of the category of ribbon tangles. -/
def tangleRow (X : FreeMonoidalCategory (C × Bool)) : TangleCat C :=
  WideSubcategory.mk X

/-- The ribbon tangle that a diagram without coupons presents. -/
def tangleMk {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (hT : T.IsTangle) : tangleRow X ⟶ tangleRow Y :=
  ⟨GraphCat.homMk T, T, hT, rfl⟩

/-- Isotopic diagrams without coupons present the same ribbon tangle. -/
theorem tangleMk_eq {X Y : FreeMonoidalCategory (C × Bool)} {T T' : RibbonDiagramB C X Y}
    (hT : T.IsTangle) (hT' : T'.IsTangle) (h : IsotopicB T T') : tangleMk T hT = tangleMk T' hT' :=
  WideSubcategory.hom_ext _ (GraphCat.Hom.sound h)

/-- The dual of a row of ends of ribbon tangles is the reversed row, with nested cups and
caps. -/
@[instance_reducible]
def tangleRigid : RightRigidCategory (TangleCat C) where
  rightDual X :=
    { rightDual := tangleRow (dualRow X.obj)
      exact :=
        { coevaluation' := tangleMk _ (isTangle_nestedCup X.obj)
          evaluation' := tangleMk _ (isTangle_nestedCap X.obj)
          coevaluation_evaluation' := WideSubcategory.hom_ext _
            (Row.dualRowPairing (C := C) X.obj).coevaluation_evaluation'
          evaluation_coevaluation' := WideSubcategory.hom_ext _
            (Row.dualRowPairing (C := C) X.obj).evaluation_coevaluation' } }

attribute [local instance] tangleRigid

/-- The full twists of the rows, as a twist of the category of coloured ribbon tangles. -/
def tangleTwist : 𝟭 (TangleCat C) ≅ 𝟭 (TangleCat C) :=
  NatIso.ofComponents
    (fun X => WideSubcategory.isoMk (graphTwist.app X.obj)
      ⟨RibbonDiagramB.twist X.obj, trivial, rfl⟩ ⟨RibbonDiagramB.twistInv X.obj, trivial, rfl⟩)
    (fun f => WideSubcategory.hom_ext _ (graphTwist.hom.naturality f.hom))

/-- The category of coloured ribbon tangles is a ribbon category. -/
theorem isRibbon_tangleTwist : TensorCat.IsRibbon (tangleTwist (C := C)) :=
  ⟨fun X Y => WideSubcategory.hom_ext _ ((isRibbon_graphTwist (C := C)).1 X.obj Y.obj),
    fun X => WideSubcategory.hom_ext _ ((isRibbon_graphTwist (C := C)).2 X.obj)⟩

end FurtherTheory.RibbonTangles

end
