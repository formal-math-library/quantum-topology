/-
The ribbon graphs in the cube that expressions in framed tangles and coupons present.
-/
import Canon.Lemmas.FurtherNotions.CouponGraphs.Space
import Canon.Published2.RibbonTangle

/-!
# Expressions in framed tangles and coupons present ribbon graphs in the cube

An expression in framed tangles and coupons (`TensorCat.CouponExpr`) presents ribbon graphs in the
cube (`TensorCat.CouponExpr.Presents`): a framed tangle presents its ribbons, a coupon a square with
straight legs, a composite a stack, and a tensor product a juxtaposition.

Two expressions are isotopic in the algebraic sense of Reshetikhin and Turaev
(`TensorCat.CouponExpr.Isotopic`) exactly when the ribbon graphs that they present can be deformed
into each other: `TensorCat.CouponExpr.Presents.isotopic_iff_isDeformableTo`.
-/

open CategoryTheory MonoidalCategory TangleB RibbonDiagramB RibbonGraphB
open FurtherNotions.CouponGraphs

noncomputable section

universe w

namespace FurtherNotions.CouponGraphs

variable {ι : Type w}

/-- The signs of the ends of a row, as an object of the category of framed tangles: a strand that is
directed upwards has the sign `true` in the row and `false` in a framed tangle. -/
def endSigns (X : FreeMonoidalCategory (Plain ι × Bool)) : FT :=
  FT.of ((RibbonDiagramB.ends X).map fun a => !a.2)

end FurtherNotions.CouponGraphs

namespace TensorCat.CouponExpr

variable {ι : Type w} {dom cod : ι → FT}

/-- The expression presents the ribbon graph in the cube.

* A framed tangle presents the ribbon graphs without coupons whose class it is.
* A coupon of the kind `i` presents a square with straight legs to the ends, whose signs are `dom i`
  at the bottom and `cod i` at the top.
* A composite presents the stacks, and a tensor product the juxtapositions, of the ribbon graphs
  that its two parts present.
* The ends may slide along the lines on which they lie: between the rows `X'` and `Y'` an expression
  presents a ribbon graph between the rows `X` and `Y` with straight ribbons below and above it. -/
inductive Presents : ∀ {A B : FT}, CouponExpr dom cod A B →
    ∀ {X Y : FreeMonoidalCategory (Plain ι × Bool)}, Diagram (boundary X) (boundary Y) → Prop
  | of {A B : FT} {f : A ⟶ B} {X Y : FreeMonoidalCategory (Plain ι × Bool)}
      {G : Diagram (boundary X) (boundary Y)} (hG : Published2.RibbonTangle.IsTangleClass G f) :
      Presents (of f) G
  | coupon {i : ι} {X Y : FreeMonoidalCategory (Plain ι × Bool)} (hX : endSigns X = dom i)
      (hY : endSigns Y = cod i) {c : obj X ⟶ obj Y} (hc : Plain.kinds c = {i})
      {G : Diagram (boundary X) (boundary Y)}
      (hG : G.figure = (RibbonDiagramB.coupon X Y c).figure) : Presents (coupon i) G
  | comp {A B C : FT} {e : CouponExpr dom cod A B} {e' : CouponExpr dom cod B C}
      {X Y Z : FreeMonoidalCategory (Plain ι × Bool)} {G : Diagram (boundary X) (boundary Y)}
      {G' : Diagram (boundary Y) (boundary Z)} {S : Diagram (boundary X) (boundary Z)}
      (h : Presents e G) (h' : Presents e' G') (hS : G.IsStack G' S) : Presents (e.comp e') S
  | tensor {A B A' B' : FT} {e : CouponExpr dom cod A B} {e' : CouponExpr dom cod A' B'}
      {X Y X' Y' : FreeMonoidalCategory (Plain ι × Bool)} {G : Diagram (boundary X) (boundary Y)}
      {G' : Diagram (boundary X') (boundary Y')}
      {S : Diagram (boundary (X.tensor X')) (boundary (Y.tensor Y'))}
      (h : Presents e G) (h' : Presents e' G') (hS : G.IsTensor G' S) : Presents (e.tensor e') S
  | slide {A B : FT} {e : CouponExpr dom cod A B}
      {X Y X' Y' : FreeMonoidalCategory (Plain ι × Bool)} {G : Diagram (boundary X) (boundary Y)}
      (s : X' ⟶ X) (t : Y ⟶ Y') {F : Diagram (boundary X') (boundary X)}
      {F' : Diagram (boundary Y) (boundary Y')} {S : Diagram (boundary X') (boundary Y)}
      {S' : Diagram (boundary X') (boundary Y')} (h : Presents e G)
      (hF : F.figure = (struct s).figure) (hF' : F'.figure = (struct t).figure)
      (hS : F.IsStack G S) (hS' : S.IsStack F' S') : Presents e S'

end TensorCat.CouponExpr

namespace FurtherNotions.CouponGraphs

open TensorCat TensorCat.WithCoupons

variable {ι : Type w} {dom cod : ι → FT} {X Y : FreeMonoidalCategory (Plain ι × Bool)}

/-- The signs of a juxtaposition of two rows. -/
theorem endSigns_tensor (X Y : FreeMonoidalCategory (Plain ι × Bool)) :
    endSigns (X.tensor Y) = endSigns X ⊗ endSigns Y :=
  List.map_append

/-- Every row of signs is the one of a row. -/
theorem exists_endSigns_eq (A : FT) :
    ∃ X : FreeMonoidalCategory (Plain ι × Bool), endSigns X = A := by
  obtain ⟨X, hX⟩ := exists_signs_eq (K := Multiset ι) (Plain ι) (inclusion.obj A)
  exact ⟨X, (ends_signs (K := Multiset ι) X).symm.trans hX⟩

/-- Rows with the same signs are bracketings of each other. -/
theorem nonempty_hom_of_endSigns_eq (h : endSigns X = endSigns Y) : Nonempty (X ⟶ Y) :=
  nonempty_hom_of_signs_eq (K := Multiset ι)
    ((ends_signs X).trans (h.trans (ends_signs (K := Multiset ι) Y).symm))

/-- Identities at the two sides of a morphism may be left out. -/
theorem isGraphOf_rfl {G : Diagram (boundary X) (boundary Y)}
    {f : rowSigns dom cod X ⟶ rowSigns dom cod Y} :
    IsGraphOf dom cod G (eqToHom rfl ≫ f ≫ eqToHom rfl) ↔ IsGraphOf dom cod G f :=
  iff_of_eq (congrArg _ ((Category.id_comp _).trans (Category.comp_id f)))

/-- Ribbons that slide straight to other places are the identity. -/
theorem isGraphOf_struct (s : X ⟶ Y) {G : Diagram (boundary X) (boundary Y)}
    (hG : G.figure = (struct s).figure) :
    ∃ h : rowSigns dom cod X = rowSigns dom cod Y, IsGraphOf dom cod G (eqToHom h) := by
  obtain ⟨h, e⟩ := exists_signsFunctor_map_eq (K := Multiset ι) s
  have key : ∀ {P Q : AllGraphs (Multiset ι)} (h : P = Q),
      part dom cod (eqToHom h) =
        some (eqToHom (congrArg (fun P => inclusion.obj (WithCoupons.ends P)) h)) := by
    rintro P _ rfl
    rfl
  exact ⟨_, struct s, G, (congrArg (part dom cod) e).trans (key h), hG, .refl _⟩

/-- The coupons of a ribbon graph that is a morphism are of the given kinds. -/
theorem IsGraphOf.hasKinds {G : Diagram (boundary X) (boundary Y)}
    {f : rowSigns dom cod X ⟶ rowSigns dom cod Y} (h : IsGraphOf dom cod G f) :
    HasKinds dom cod G := by
  obtain ⟨T, E, hf, hE, hG⟩ := h
  exact (hasKinds_iff_of_isDeformableTo hG).2 fun c =>
    (exists_part_graphOf_eq_iff T).1 ⟨f, hf⟩ _ (couponRow_mem_couponRows T hE c)

end FurtherNotions.CouponGraphs

end
