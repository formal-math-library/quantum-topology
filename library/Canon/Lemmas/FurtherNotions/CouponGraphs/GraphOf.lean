/-
Ribbon graphs with colours as framed tangles with labelled coupons.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.RibbonTangles
import Canon.Lemmas.Homfly.SUNSkein.CouponUniversal

/-!
# The framed tangle with coupons of a coloured ribbon graph

Let the morphisms of the category of colours carry labels that do not depend on the bracketing of
rows. A coloured ribbon graph (`RibbonDiagramB`) whose colours are forgotten except for the labels
of its coupons is a framed tangle with coupons (`TensorCat.WithCoupons`), where every two rows of
signs and every label have one kind of coupons. Isotopic diagrams give the same graph. This is a
ribbon functor.

The sign `+` of an end of a ribbon graph is the sign `false` of an end of a framed tangle: the
strand is directed upwards.

## Main definitions and results

* `FurtherNotions.CouponGraphs.AllGraphs`: the framed tangles with one kind of coupons for every two
  rows and every label.
* `FurtherNotions.CouponGraphs.Labelling`: the labels of the coupons.
* `FurtherNotions.CouponGraphs.Labelling.graphOf`: the graph of a diagram.
* `FurtherNotions.CouponGraphs.Labelling.functor`: the functor, and
  `FurtherNotions.CouponGraphs.Labelling.isRibbonFunctor_functor`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TangleB
open RibbonDiagramB FurtherTheory.RibbonTangles TensorCat TensorCat.WithCoupons

noncomputable section

universe w v u

namespace FurtherNotions.CouponGraphs

/-- The framed tangles with one kind of coupons for every two rows of signs and every label. -/
abbrev AllGraphs (K : Type w) :=
  WithCoupons (fun i : List Bool × List Bool × K => FT.of i.1) fun i => FT.of i.2.1

variable {K : Type w}

/-- The row with one sign. -/
abbrev strand (s : Bool) : AllGraphs K := inclusion.obj (FT.of [s])

/-- The coupon with the label `k` between two rows of signs. -/
abbrev labelled (A B : AllGraphs K) (k : K) : A ⟶ B :=
  coupon (dom := fun i : List Bool × List Bool × K => FT.of i.1) (ends A, ends B, k)

/-! ### Equalities of rows of signs -/

/-- The tensor product of two equalities. -/
theorem eqToHom_tensorHom_eqToHom {A B A' B' : AllGraphs K} (h : A = B) (h' : A' = B') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (congrArg₂ (· ⊗ ·) h h') := by
  subst h h'
  exact id_tensorHom_id _ _

/-- An equality of rows of signs as a graph. -/
theorem of_eqToHom {a b : FT} (h : a = b) :
    (inclusion : FT ⥤ AllGraphs K).map (eqToHom h) = eqToHom (congrArg _ h) :=
  eqToHom_map _ h

/-- A coupon between equal rows of signs. -/
theorem eqToHom_comp_labelled {A A' B B' : AllGraphs K} (h : A' = A) (h' : B = B') (k : K) :
    eqToHom h ≫ labelled A B k ≫ eqToHom h' = labelled A' B' k := by
  subst h h'
  exact (Category.id_comp _).trans (Category.comp_id _)

section Signs

variable (K) (D : Type u)

/-- The row of signs of a row of signed colours, and the rebracketings. -/
abbrev signsFunctor : FreeMonoidalCategory (D × Bool) ⥤ AllGraphs K :=
  FreeMonoidalCategory.project fun a => strand !a.2

variable {D}

/-- The row of signs of a row of signed colours. -/
abbrev signs (X : FreeMonoidalCategory (D × Bool)) : AllGraphs K := (signsFunctor K D).obj X

variable {K}

/-- A rebracketing does not change the row of signs. -/
theorem exists_signsFunctor_map_eq {X Y : FreeMonoidalCategory (D × Bool)} (s : X ⟶ Y) :
    ∃ h : signs K X = signs K Y, (signsFunctor K D).map s = eqToHom h := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id X => exact ⟨rfl, rfl⟩
    | α_hom X Y Z => exact ⟨_, of_eqToHom (List.append_assoc _ _ _)⟩
    | α_inv X Y Z => exact ⟨_, of_eqToHom (List.append_assoc _ _ _).symm⟩
    | l_hom X => exact ⟨rfl, rfl⟩
    | l_inv X => exact ⟨rfl, rfl⟩
    | ρ_hom X => exact ⟨_, of_eqToHom (List.append_nil _)⟩
    | ρ_inv X => exact ⟨_, of_eqToHom (List.append_nil _).symm⟩
    | comp f g ihf ihg =>
      obtain ⟨hf, ef⟩ := ihf
      obtain ⟨hg, eg⟩ := ihg
      exact ⟨hf.trans hg, (congrArg₂ (· ≫ ·) ef eg).trans (eqToHom_trans _ _)⟩
    | whiskerLeft X f ih =>
      obtain ⟨h, e⟩ := ih
      exact ⟨congrArg (signs K X ⊗ ·) h,
        (congrArg (signs K X ◁ ·) e).trans (whiskerLeft_eqToHom _ h)⟩
    | whiskerRight f Y ih =>
      obtain ⟨h, e⟩ := ih
      exact ⟨congrArg (· ⊗ signs K Y) h,
        (congrArg (· ▷ signs K Y) e).trans (eqToHom_whiskerRight h _)⟩
    | tensor f g ihf ihg =>
      obtain ⟨hf, ef⟩ := ihf
      obtain ⟨hg, eg⟩ := ihg
      exact ⟨congrArg₂ (· ⊗ ·) hf hg,
        (congrArg₂ (· ⊗ₘ ·) ef eg).trans (eqToHom_tensorHom_eqToHom hf hg)⟩

end Signs

/-! ### The graph of a diagram -/

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RightRigidCategory D]

variable (D K) in
/-- Labels in `K` of the morphisms between the objects of rows that do not depend on the
bracketings of the rows. -/
structure Labelling where
  /-- The label of a morphism. -/
  label (X Y : FreeMonoidalCategory (D × Bool)) (f : obj X ⟶ obj Y) : K
  label_struct {X X' Y Y' : FreeMonoidalCategory (D × Bool)} (s : X' ⟶ X) (f : obj X ⟶ obj Y)
    (s' : Y ⟶ Y') : label X' Y' ((FreeMonoidalCategory.project signedObj).map s ≫ f ≫
      (FreeMonoidalCategory.project signedObj).map s') = label X Y f

/-- The strands of the two directions are dual to each other, by the cup and the cap. -/
@[instance_reducible]
def strandPairing : ExactPairing (strand false : AllGraphs K) (strand true) where
  coevaluation' := of (X := 𝟙_ (AllGraphs K)) (Y := strand false ⊗ strand true)
    (FramedHom.cup false)
  evaluation' := of (X := strand true ⊗ strand false) (Y := 𝟙_ (AllGraphs K))
    (FramedHom.cap false)
  coevaluation_evaluation' := by
    change _ ◁ of _ ≫ of _ ≫ of _ ▷ _ = of _ ≫ of _
    erw [of_whiskerRight, whiskerLeft_of, of_comp, of_comp, of_comp]
    exact congrArg of (FT.strandPairing false).coevaluation_evaluation'
  evaluation_coevaluation' := by
    change of _ ▷ _ ≫ of _ ≫ _ ◁ of _ = of _ ≫ of _
    erw [of_whiskerRight, whiskerLeft_of, of_comp, of_comp, of_comp]
    exact congrArg of (FT.strandPairing false).evaluation_coevaluation'

/-- A full turn slides round the cup. -/
theorem cup_comp_twist :
    ((FT.strandPairing false).coevaluation' ≫ (FT.twist.hom.app (FT.of [false]) ⊗ₘ 𝟙 _) :
        𝟙_ FT ⟶ FT.of [false] ⊗ FT.of [true]) =
      (FT.strandPairing false).coevaluation' ≫ (𝟙 _ ⊗ₘ FT.twist.hom.app (FT.of [true])) := by
  let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  have h := Pivotal.coevaluation_rightMate (FT.of [false]) (FT.of [true]) (FT.of [false])
    (FT.of [true]) (FT.strandTwist false)
  have e (s) : FT.twist.hom.app (FT.of [s]) = FT.strandTwist s :=
    (FT.twist_hom_app [s]).trans (FT.twistHom_singleton s)
  rw [e, e, tensorHom_id, id_tensorHom]
  exact h.symm.trans (congrArg (fun f => (FT.strandPairing false).coevaluation' ≫ FT.of [false] ◁ f)
    (FT.rightMate_strandTwist false))

namespace Labelling

variable (ℓ : Labelling K D)

/-- The graph of a diagram: its colours are forgotten, except for the labels of the coupons. -/
def graphOf : {X Y : FreeMonoidalCategory (D × Bool)} → RibbonDiagramB D X Y →
    (signs K X ⟶ signs K Y)
  | _, _, .id X => 𝟙 (signs K X)
  | _, _, .comp f g => graphOf f ≫ graphOf g
  | _, _, .tensor f g => graphOf f ⊗ₘ graphOf g
  | _, _, .struct s => (signsFunctor K D).map s
  | _, _, .crossing X Y => (β_ (signs K X) (signs K Y)).hom
  | _, _, .crossingInv X Y => (β_ (signs K X) (signs K Y)).inv
  | _, _, .twist X => twist.hom.app (signs K X)
  | _, _, .twistInv X => twist.inv.app (signs K X)
  | _, _, .cup _ => of (X := 𝟙_ (AllGraphs K)) (Y := strand false ⊗ strand true)
      (FramedHom.cup false)
  | _, _, .cap _ => of (X := strand true ⊗ strand false) (Y := 𝟙_ (AllGraphs K))
      (FramedHom.cap false)
  | _, _, .coupon X Y f => labelled (signs K X) (signs K Y) (ℓ.label X Y f)

/-- Isotopic diagrams have the same graph. -/
theorem graphOf_eq_of_isotopic {X Y : FreeMonoidalCategory (D × Bool)} {T T' : RibbonDiagramB D X Y}
    (h : IsotopicB T T') : ℓ.graphOf T = ℓ.graphOf T' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
  | tensor _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id X Y => exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X => exact (signsFunctor K D).map_id X
  | struct_comp s s' => exact (signsFunctor K D).map_comp s s'
  | struct_tensor s s' =>
    induction s using Quotient.inductionOn
    induction s' using Quotient.inductionOn
    rfl
  | alpha_naturality f g h => exact associator_naturality _ _ _
  | lambda_naturality f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | @coupon_struct X X' Y Y' s f s' =>
    obtain ⟨h, e⟩ := exists_signsFunctor_map_eq (K := K) s
    obtain ⟨h', e'⟩ := exists_signsFunctor_map_eq (K := K) s'
    exact (congrArg₂ (fun a b => a ≫ _ ≫ b) e e').trans ((eqToHom_comp_labelled h h' _).trans
      (congrArg (labelled _ _) (ℓ.label_struct s f s').symm))
  | crossing_crossingInv X Y => exact Iso.hom_inv_id _
  | crossingInv_crossing X Y => exact Iso.inv_hom_id _
  | crossing_naturality f g => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward (signs K X) (signs K Y) (signs K Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse (signs K X) (signs K Y) (signs K Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X => exact Iso.hom_inv_id_app twist _
  | twistInv_twist X => exact Iso.inv_hom_id_app twist _
  | twist_naturality f => exact twist.hom.naturality (ℓ.graphOf f)
  | twist_tensor X Y => exact isRibbon_twist.1 _ _
  | cup_cap V =>
    have h := (strandPairing (K := K)).evaluation_coevaluation'
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup V =>
    have h := (strandPairing (K := K)).coevaluation_evaluation'
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup V =>
    have e := of_tensorHom (X := (strand false : AllGraphs K)) (Y := strand false)
      (X' := strand true) (Y' := strand true)
    have e' := of_comp (X := 𝟙_ (AllGraphs K)) (Y := strand false ⊗ strand true)
      (Z := strand false ⊗ strand true) (FramedHom.cup false)
    exact (congrArg (_ ≫ ·) (e _ (𝟙 _))).trans ((e' _).trans ((congrArg of cup_comp_twist).trans
      ((congrArg (_ ≫ ·) (e (𝟙 _) _)).trans (e' _)).symm))

/-! ### The functor -/

/-- **Forgetting the colours** of ribbon graphs except for the labels of their coupons. -/
def functor : GraphCat D ⥤ AllGraphs K where
  obj X := signs K (D := D) X
  map f := Quotient.liftOn f ℓ.graphOf fun _ _ => ℓ.graphOf_eq_of_isotopic
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- Forgetting the colours is a strict monoidal functor. -/
instance functorMonoidal : ℓ.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => by
        induction f using Quotient.inductionOn
        exact (Category.comp_id _).trans ((tensorHom_id _ _).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun Z f => by
        induction f using Quotient.inductionOn
        exact (Category.comp_id _).trans ((id_tensorHom _ _).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        refine (congrArg₂ _ (id_whiskerRight _ _) (Category.id_comp _)).trans ?_
        refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg (_ ≫ ·)
          ((Category.comp_id _).trans (whiskerLeft_id _ _))).symm)
        exact (Category.comp_id _).symm
      left_unitality := fun X => by
        refine Eq.trans ?_ (congrArg₂ _ (id_whiskerRight _ _) (Category.id_comp _)).symm
        exact (Category.id_comp _).symm
      right_unitality := fun X => by
        refine Eq.trans ?_ (congrArg₂ _ (whiskerLeft_id _ _) (Category.id_comp _)).symm
        exact (Category.id_comp _).symm }

attribute [local instance] graphBraided graphRigid

/-- Forgetting the colours is a braided functor. -/
instance functorBraided : ℓ.functor.Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Forgetting the colours is a ribbon functor. -/
theorem isRibbonFunctor_functor : IsRibbonFunctor ℓ.functor graphTwist twist :=
  ⟨isRibbon_graphTwist, isRibbon_twist, fun _ => rfl⟩

end Labelling

end FurtherNotions.CouponGraphs
