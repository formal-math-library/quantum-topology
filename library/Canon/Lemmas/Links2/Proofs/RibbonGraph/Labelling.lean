import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.Skein.Ribbon.Labels

/-!
# Colourings and labellings of ribbon graphs

The proofs colour a ribbon graph by any set of colours and any family of coupons
(`RibbonGraphB.Labelling`): each ribbon has a colour and each coupon a label, which repeats the
signed colours of the ribbons attached to its two bases. The official notion
`RibbonGraphB.Colouring` colours ribbons by objects and coupons by morphisms of a category with
duals. For colours in such a category, and morphisms between the products of lines of signed colours
as coupons, the two notions are equivalent.

## Main definitions

* `Published2.Links.RibbonGraph.labellingEquivColouring`: the equivalence.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (TangleEnd CouponColour CouponLabel)
open RibbonSkein.OtherBridge (lineObj lineObjIso labelColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB}

/-- The line of signed colours of the ribbons attached to a base of a coupon. -/
def baseLine (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) : List (TangleEnd C) :=
  (Γ.legs c top).map fun b => (col b.1, Γ.upward b !top)

/-- The product of the line of signed colours at a base of a coupon is the object that the base
carries. -/
theorem lineObj_baseLine (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) :
    lineObj (baseLine col c top) = Γ.baseColour col c top := by
  rw [lineObj, baseLine, baseColour, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, legColour]
  cases Γ.upward b !top <;> rfl

/-- The label with the given lines whose colour, read between the products of the lines, is `f`. -/
def lineLabel (s t : List (TangleEnd C)) (f : lineObj s ⟶ lineObj t) :
    CouponLabel C (CouponColour C) :=
  CouponLabel.mk s t (show CouponColour C s t from (lineObjIso s).inv ≫ f ≫ (lineObjIso t).hom)

/-- The colour of the label with given lines and colour. -/
theorem labelColour_lineLabel (s t : List (TangleEnd C)) (f : lineObj s ⟶ lineObj t) :
    labelColour (lineLabel s t f) = f := by
  simp [labelColour, lineLabel]

/-- A label is determined by its two lines and by its colour. -/
theorem lineLabel_labelColour (l : CouponLabel C (CouponColour C)) {s t : List (TangleEnd C)}
    (hs : l.bottom = s) (ht : l.top = t) :
    lineLabel s t (eqToHom (congrArg lineObj hs.symm) ≫ labelColour l ≫
      eqToHom (congrArg lineObj ht)) = l := by
  obtain ⟨s, t, f⟩ := l
  subst hs ht
  simp [labelColour, lineLabel]

/-- Labellings with the same colours and the same labels are equal. -/
theorem labelling_ext {Λ Λ' : Γ.Labelling C (CouponColour C)} (h : Λ.col = Λ'.col)
    (h' : Λ.lab = Λ'.lab) : Λ = Λ' := by
  cases Λ
  cases Λ'
  cases h
  cases h'
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Identifications of objects on both sides of a morphism, taken in succession. -/
theorem conj_conj {A A' A'' B B' B'' : C} (h : A = A') (h' : A' = A'') (k : B'' = B')
    (k' : B' = B) (f : A'' ⟶ B'') (g : A = A'') (g' : B'' = B) :
    eqToHom h ≫ (eqToHom h' ≫ f ≫ eqToHom k) ≫ eqToHom k' = eqToHom g ≫ f ≫ eqToHom g' := by
  subst h h' k k'
  simp

variable (C Γ) in
/-- **Labellings by a category with duals are colourings.** For colours in a monoidal category `C`
with duals, and coupons coloured by morphisms of `C` between the products of their lines of signed
colours, a labelling of a ribbon graph is the same as a colouring by `C`. The ribbons keep their
colours. The morphism of a coupon is read between the objects that its two bases carry. -/
def labellingEquivColouring : Γ.Labelling C (CouponColour C) ≃ Γ.Colouring C where
  toFun Λ :=
    { ribbon := Λ.col
      coupon := fun c =>
        eqToHom ((congrArg lineObj (Λ.bottom_eq c)).trans (lineObj_baseLine Λ.col c false)).symm ≫
          labelColour (Λ.lab c) ≫
            eqToHom ((congrArg lineObj (Λ.top_eq c)).trans (lineObj_baseLine Λ.col c true)) }
  invFun K :=
    { col := K.ribbon
      lab := fun c => lineLabel (baseLine K.ribbon c false) (baseLine K.ribbon c true)
        (eqToHom (lineObj_baseLine K.ribbon c false) ≫ K.coupon c ≫
          eqToHom (lineObj_baseLine K.ribbon c true).symm)
      bottom_eq := fun _ => rfl
      top_eq := fun _ => rfl }
  left_inv Λ := by
    obtain ⟨col, lab, hb, ht⟩ := Λ
    refine labelling_ext rfl (funext fun c => ?_)
    refine Eq.trans ?_ (lineLabel_labelColour (lab c) (hb c) (ht c))
    exact congrArg (lineLabel _ _) (conj_conj _ _ _ _ _ _ _)
  right_inv K := by
    obtain ⟨col, f⟩ := K
    refine congrArg (Colouring.mk col) (funext fun c => ?_)
    refine (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) (labelColour_lineLabel _ _ _)).trans ?_
    exact (conj_conj _ _ _ _ (f c) rfl rfl).trans
      ((Category.id_comp (f c ≫ 𝟙 _)).trans (Category.comp_id (f c)))

end Published2.Links.RibbonGraph
