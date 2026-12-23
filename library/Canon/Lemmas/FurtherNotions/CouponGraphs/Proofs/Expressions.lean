/-
Isotopic expressions in framed tangles and coupons present the same ribbon graphs.
-/
import Canon.Lemmas.FurtherNotions.CouponGraphs.Proofs.TangleGraphs

/-!
# Expressions and their ribbon graphs in the cube

Two expressions in framed tangles and coupons are isotopic in the algebraic sense of Reshetikhin and
Turaev (`TensorCat.CouponExpr.Isotopic`) exactly when the ribbon graphs in the cube that they
present can be deformed into each other.

* `TensorCat.CouponExpr.exists_presents`: every expression presents ribbon graphs.
* `TensorCat.CouponExpr.Presents.isotopic_iff_isDeformableTo`: isotopic expressions are those whose
  ribbon graphs can be deformed into each other.
* `FurtherNotions.CouponGraphs.hasKinds_iff_exists_presents`: every ribbon graph with coupons of the
  given kinds can be deformed into one that an expression presents.
-/

open CategoryTheory MonoidalCategory TangleB RibbonDiagramB RibbonGraphB
open FurtherNotions.CouponGraphs

noncomputable section

universe w

namespace TensorCat.CouponExpr

open WithCoupons

variable {ι : Type w} {dom cod : ι → FT} {A B : FT} {X Y : FreeMonoidalCategory (Plain ι × Bool)}

/-- A ribbon graph that an expression presents is the morphism of the expression. -/
theorem Presents.isGraphOf {e : CouponExpr dom cod A B} {G : Diagram (boundary X) (boundary Y)}
    (h : e.Presents G) :
    ∃ (hA : ends (signs (Multiset ι) X) = A) (hB : ends (signs (Multiset ι) Y) = B),
      IsGraphOf dom cod G (eqToHom (congrArg inclusion.obj hA) ≫
        (Quotient.mk (setoid FT.twist dom cod A B) e :
          (inclusion.obj A : WithCoupons dom cod) ⟶ inclusion.obj B) ≫
        eqToHom (congrArg inclusion.obj hB).symm) := by
  induction h with
  | of hG =>
    obtain ⟨hA, hB, h⟩ := isGraphOf_of_isTangleClass hG
    exact ⟨(ends_signs _).trans hA, (ends_signs _).trans hB, h⟩
  | coupon hX hY hc hG =>
    exact ⟨(ends_signs _).trans hX, (ends_signs _).trans hY, isGraphOf_coupon hc
      (congrArg inclusion.obj ((ends_signs _).trans hX))
      (congrArg inclusion.obj ((ends_signs _).trans hY)).symm hG⟩
  | comp _ _ hS ih ih' =>
    obtain ⟨rfl, rfl, h⟩ := ih
    obtain ⟨_, rfl, h'⟩ := ih'
    exact ⟨rfl, rfl, (isGraphOf_rfl.1 h).comp (isGraphOf_rfl.1 h') hS |> isGraphOf_rfl.2⟩
  | tensor _ _ hS ih ih' =>
    obtain ⟨rfl, rfl, h⟩ := ih
    obtain ⟨rfl, rfl, h'⟩ := ih'
    exact ⟨rfl, rfl, (isGraphOf_rfl.1 h).tensor (isGraphOf_rfl.1 h') hS |> isGraphOf_rfl.2⟩
  | slide s t _ hF hF' hS hS' ih =>
    obtain ⟨rfl, rfl, h⟩ := ih
    obtain ⟨h₁, k₁⟩ := isGraphOf_struct (dom := dom) (cod := cod) s hF
    obtain ⟨h₂, k₂⟩ := isGraphOf_struct (dom := dom) (cod := cod) t hF'
    refine ⟨h₁, h₂.symm, ?_⟩
    exact (iff_of_eq (congrArg _ (Category.assoc _ _ _))).1
      ((k₁.comp (isGraphOf_rfl.1 h) hS).comp k₂ hS')

/-- **Every expression presents ribbon graphs**, between all rows with its signs. -/
theorem exists_presents (e : CouponExpr dom cod A B) (hX : endSigns X = A) (hY : endSigns Y = B) :
    ∃ G : Diagram (boundary X) (boundary Y), e.Presents G := by
  induction e generalizing X Y with
  | of f =>
    obtain ⟨G, hG⟩ := exists_isTangleClass f hX hY
    exact ⟨G, .of hG⟩
  | coupon i =>
    obtain ⟨G, hG⟩ := isDrawn_coupon X Y (show obj X ⟶ obj Y from ({i} : Multiset ι))
    exact ⟨G, .coupon hX hY rfl hG⟩
  | comp e e' ih ih' =>
    obtain ⟨Z, hZ⟩ := exists_endSigns_eq _
    obtain ⟨G, hG⟩ := ih hX hZ
    obtain ⟨G', hG'⟩ := ih' hZ hY
    obtain ⟨S, hS⟩ := G.exists_isStack G'
    exact ⟨S, .comp hG hG' hS⟩
  | @tensor A B A' B' e e' ih ih' =>
    obtain ⟨X₁, rfl⟩ := exists_endSigns_eq (ι := ι) A
    obtain ⟨Y₁, rfl⟩ := exists_endSigns_eq (ι := ι) B
    obtain ⟨X₂, rfl⟩ := exists_endSigns_eq (ι := ι) A'
    obtain ⟨Y₂, rfl⟩ := exists_endSigns_eq (ι := ι) B'
    obtain ⟨G, hG⟩ := ih rfl rfl
    obtain ⟨G', hG'⟩ := ih' rfl rfl
    obtain ⟨T, hT⟩ := G.exists_isTensor G'
    obtain ⟨s⟩ := nonempty_hom_of_endSigns_eq (hX.trans (endSigns_tensor X₁ X₂).symm)
    obtain ⟨t⟩ := nonempty_hom_of_endSigns_eq ((endSigns_tensor Y₁ Y₂).trans hY.symm)
    obtain ⟨F, hF⟩ := isDrawn_struct s
    obtain ⟨F', hF'⟩ := isDrawn_struct t
    obtain ⟨S, hS⟩ := F.exists_isStack T
    obtain ⟨S', hS'⟩ := S.exists_isStack F'
    exact ⟨S', .slide s t (.tensor hG hG' hT) hF hF' hS hS'⟩

/-- **Isotopic expressions are those whose ribbon graphs can be deformed into each other.** -/
theorem Presents.isotopic_iff_isDeformableTo {e e' : CouponExpr dom cod A B}
    {G G' : Diagram (boundary X) (boundary Y)} (h : e.Presents G) (h' : e'.Presents G') :
    e.Isotopic FT.twist e' ↔ G.IsDeformableTo G' := by
  obtain ⟨rfl, rfl, h⟩ := h.isGraphOf
  obtain ⟨_, _, h'⟩ := h'.isGraphOf
  exact (Quotient.eq (r := setoid FT.twist dom cod _ _)).symm.trans
    ((isGraphOf_rfl.1 h).isDeformableTo_iff (isGraphOf_rfl.1 h')).symm

end TensorCat.CouponExpr

namespace FurtherNotions.CouponGraphs

variable {ι : Type w} {dom cod : ι → FT} {X Y : FreeMonoidalCategory (Plain ι × Bool)}

/-- **Every ribbon graph with coupons of the given kinds is presented by an expression**, up to
deformation, and no others are. -/
theorem hasKinds_iff_exists_presents {G : Diagram (boundary X) (boundary Y)} :
    HasKinds dom cod G ↔ ∃ (A B : FT) (e : TensorCat.CouponExpr dom cod A B)
      (E : Diagram (boundary X) (boundary Y)), e.Presents E ∧ G.IsDeformableTo E := by
  constructor
  · intro h
    obtain ⟨f, hf, -⟩ := existsUnique_isGraphOf h
    obtain ⟨e, rfl⟩ := Quotient.exists_rep f
    obtain ⟨E, hE⟩ := e.exists_presents (ends_signs X).symm (ends_signs Y).symm
    obtain ⟨_, _, hE'⟩ := hE.isGraphOf
    exact ⟨_, _, e, E, hE, (hf.isDeformableTo_iff (isGraphOf_rfl.1 hE')).2 rfl⟩
  · rintro ⟨A, B, e, E, hE, h⟩
    obtain ⟨_, _, hE'⟩ := hE.isGraphOf
    exact (hasKinds_iff_of_isDeformableTo h).2 hE'.hasKinds

end FurtherNotions.CouponGraphs

end
