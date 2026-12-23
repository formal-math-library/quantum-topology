/-
Ribbon graphs in one colour with labelled coupons are framed tangles with coupons.
-/
import Canon.Lemmas.CategoryTheory.TensorComparison
import Canon.Lemmas.FurtherNotions.CouponGraphs.GraphOf
import Canon.Lemmas.Tangle.Ribbon.Generators
import Canon.Lemmas.Tangle.Ribbon.UpStrand

/-!
# Ribbon graphs in one colour are framed tangles with labelled coupons

Let `D` have one object, and let the morphisms of `D` be given by their labels. The ribbon graphs
with colours in `D` are then the framed tangles with one kind of coupons for every two rows of signs
and every label (`FurtherNotions.CouponGraphs.Labelling.isEquivalence_functor`).

The functor is faithful, since the universal property of framed tangles with coupons gives a functor
in the other direction, whose value at the graph of a diagram is this diagram
(`FurtherNotions.CouponGraphs.Labelling.graphOf_eq_iff`). It is full, since framed tangles are made of
crossings, full turns, one cup and one cap (`FurtherNotions.CouponGraphs.Labelling.exists_graphOf_eq`).
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TangleB
open RibbonDiagramB TensorCat TensorCat.WithCoupons

noncomputable section

universe w v u

namespace FurtherNotions.CouponGraphs

variable {K : Type w}

/-! ### Rows with given signs -/

section Rows

variable {D : Type u}

/-- The row in the colour `V` with given signs. -/
def rowOf (V : D) : List Bool → FreeMonoidalCategory (D × Bool)
  | [] => .unit
  | b :: l => (FreeMonoidalCategory.of (V, !b)).tensor (rowOf V l)

/-- The signs of the row with given signs. -/
theorem signs_rowOf (V : D) : ∀ l : List Bool, signs K (rowOf V l) = inclusion.obj (FT.of l)
  | [] => rfl
  | b :: l => (congrArg (strand (!!b) ⊗ ·) (signs_rowOf V l)).trans
      (congrArg (fun c => (inclusion.obj (FT.of (c :: l)) : AllGraphs K)) b.not_not)

/-- Two rows with given signs, side by side. -/
theorem nonempty_hom_rowOf_append (V : D) (m : List Bool) :
    ∀ l : List Bool, Nonempty ((rowOf V l).tensor (rowOf V m) ⟶ rowOf V (l ++ m))
  | [] => ⟨(λ_ (rowOf V m)).hom⟩
  | b :: l => (nonempty_hom_rowOf_append V m l).map fun s =>
      (α_ (FreeMonoidalCategory.of (V, !b)) (rowOf V l) (rowOf V m)).hom ≫ _ ◁ s

variable [Subsingleton D]

variable (K) in
/-- In one colour, every row is a bracketing of the row with its signs. -/
theorem nonempty_hom_rowOf (V : D) :
    ∀ X : FreeMonoidalCategory (D × Bool), Nonempty (X ⟶ rowOf V (ends (signs K X)))
  | .of (W, b) => ⟨eqToHom (congrArg FreeMonoidalCategory.of
      (Prod.ext (Subsingleton.elim W V) b.not_not.symm)) ≫ (ρ_ _).inv⟩
  | .unit => ⟨𝟙 _⟩
  | .tensor X Y => by
    obtain ⟨s⟩ := nonempty_hom_rowOf V X
    obtain ⟨s'⟩ := nonempty_hom_rowOf V Y
    exact (nonempty_hom_rowOf_append V _ _).map fun r => (s ⊗ₘ s') ≫ r

variable [Nonempty D]

/-- In one colour, rows with the same signs are bracketings of each other. -/
theorem nonempty_hom_of_signs_eq {X Y : FreeMonoidalCategory (D × Bool)}
    (h : signs K X = signs K Y) : Nonempty (X ⟶ Y) := by
  obtain ⟨s⟩ := nonempty_hom_rowOf K (Classical.arbitrary D) X
  obtain ⟨s'⟩ := nonempty_hom_rowOf K (Classical.arbitrary D) Y
  exact ⟨s ≫ eqToHom (congrArg (fun A : AllGraphs K => rowOf _ (ends A)) h) ≫ inv s'⟩

omit [Subsingleton D] in
variable (D) in
/-- Every row of signs is the one of a row. -/
theorem exists_signs_eq (A : AllGraphs K) :
    ∃ X : FreeMonoidalCategory (D × Bool), signs K X = A :=
  ⟨rowOf (Classical.arbitrary D) (ends A), signs_rowOf _ _⟩

end Rows

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RightRigidCategory D]

/-! ### The diagram of a graph -/

section Value

variable (L : AllGraphs K ⥤ Row D)
  (a : ∀ X : FreeMonoidalCategory (D × Bool), @Quiver.Hom (Row D) _ (L.obj (signs K X)) X)

/-- Morphisms from the values of a monoidal functor to the rows that respect the unit and tensor
products are natural in the rebracketings. -/
theorem map_signsFunctor_comp [L.Monoidal]
    (hunit : ε L ≫ a FreeMonoidalCategory.unit = 𝟙 (𝟙_ (Row D)))
    (htensor : ∀ X Y, μ L (signs K X) (signs K Y) ≫ a (X.tensor Y) = a X ⊗ₘ a Y)
    {X Y : FreeMonoidalCategory (D × Bool)} (s : X ⟶ Y) :
    L.map ((signsFunctor K D).map s) ≫ a Y = a X ≫ Row.ofStruct s := by
  have hid (X) : L.map ((signsFunctor K D).map (𝟙 X)) ≫ a X =
      a X ≫ @CategoryStruct.id (Row D) _ X :=
    (congrArg (· ≫ a X) ((signsFunctor K D ⋙ L).map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hα (X Y Z : FreeMonoidalCategory (D × Bool)) :
      L.map (α_ (signs K X) (signs K Y) (signs K Z)).hom ≫ a (X.tensor (Y.tensor Z)) =
        a ((X.tensor Y).tensor Z) ≫ (@MonoidalCategoryStruct.associator (Row D) _ _ X Y Z).hom :=
    L.map_associator_comp_eq (a X) (a Y) (a Z) _ _ _ _ (htensor X Y) (htensor Y Z)
      (htensor (X.tensor Y) Z) (htensor X (Y.tensor Z))
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id X => exact (hid X).trans (congrArg (a X ≫ ·) (Row.ofStruct_id X).symm)
    | α_hom X Y Z => exact hα X Y Z
    | α_inv X Y Z => exact L.map_inv_comp_eq _ _ _ _ (hα X Y Z)
    | l_hom X => exact L.map_leftUnitor_comp_eq (a X) _ hunit _ (htensor .unit X)
    | l_inv X =>
      exact L.map_inv_comp_eq _ _ _ _ (L.map_leftUnitor_comp_eq (a X) _ hunit _ (htensor .unit X))
    | ρ_hom X => exact L.map_rightUnitor_comp_eq (a X) _ hunit _ (htensor X .unit)
    | ρ_inv X =>
      exact L.map_inv_comp_eq _ _ _ _ (L.map_rightUnitor_comp_eq (a X) _ hunit _ (htensor X .unit))
    | @comp X Y Z f g ihf ihg =>
      exact (congrArg (· ≫ a Z) (L.map_comp _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ihg).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) ihf).trans ((Category.assoc _ _ _).trans
            (congrArg (a X ≫ ·) (Row.ofStruct_comp _ _).symm))))))
    | whiskerLeft X f ih =>
      exact (congrArg (fun k => L.map k ≫ _) (id_tensorHom _ _).symm).trans
        ((L.map_tensorHom_comp_eq (htensor X _) (htensor X _) (hid X) ih).trans
          (congrArg (_ ≫ ·) (Row.ofStruct_whiskerLeft _ _).symm))
    | whiskerRight f Y ih =>
      exact (congrArg (fun k => L.map k ≫ _) (tensorHom_id _ _).symm).trans
        ((L.map_tensorHom_comp_eq (htensor _ Y) (htensor _ Y) ih (hid Y)).trans
          (congrArg (_ ≫ ·) (Row.ofStruct_whiskerRight _ _).symm))
    | tensor f g ihf ihg =>
      exact (L.map_tensorHom_comp_eq (htensor _ _) (htensor _ _) ihf ihg).trans
        (congrArg (_ ≫ ·) (Row.ofStruct_tensor _ _).symm)

/-- A braided functor that preserves the twist carries the graph of a diagram to the diagram, if it
does so for cups, caps and coupons. -/
theorem Labelling.map_graphOf_comp (ℓ : Labelling K D) [L.Braided]
    (hL : PreservesTwist L WithCoupons.twist Row.twist)
    (hunit : ε L ≫ a FreeMonoidalCategory.unit = 𝟙 (𝟙_ (Row D)))
    (htensor : ∀ X Y, μ L (signs K X) (signs K Y) ≫ a (X.tensor Y) = a X ⊗ₘ a Y)
    (hcup : ∀ V, L.map (ℓ.graphOf (.cup V)) ≫ a _ = a _ ≫ Row.mk (.cup V))
    (hcap : ∀ V, L.map (ℓ.graphOf (.cap V)) ≫ a _ = a _ ≫ Row.mk (.cap V))
    (hcoupon : ∀ X Y f, L.map (ℓ.graphOf (.coupon X Y f)) ≫ a _ = a _ ≫ Row.mk (.coupon X Y f))
    {X Y : FreeMonoidalCategory (D × Bool)} (T : RibbonDiagramB D X Y) :
    L.map (ℓ.graphOf T) ≫ a Y = a X ≫ Row.mk T := by
  have htwist (X) : L.map (WithCoupons.twist.hom.app (signs K X)) ≫ a X =
      a X ≫ Row.mk (RibbonDiagramB.twist X) :=
    (congrArg (· ≫ a X) (hL _)).trans (Row.twist.hom.naturality (a X)).symm
  induction T with
  | id X =>
    exact (congrArg (· ≫ a X) (L.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  | @comp X Y Z f g ihf ihg =>
    exact (congrArg (· ≫ a Z) (L.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ihg).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ihf).trans (Category.assoc _ _ _)))))
  | tensor f g ihf ihg => exact L.map_tensorHom_comp_eq (htensor _ _) (htensor _ _) ihf ihg
  | struct s => exact map_signsFunctor_comp L a hunit htensor s
  | crossing X Y => exact L.map_braiding_comp_eq (htensor X Y) (htensor Y X)
  | crossingInv X Y =>
    exact L.map_inv_comp_eq _ (@BraidedCategory.braiding (Row D) _ _ _ X Y) _ _
      (L.map_braiding_comp_eq (htensor X Y) (htensor Y X))
  | twist X => exact htwist X
  | twistInv X =>
    exact L.map_inv_comp_eq (WithCoupons.twist.app (signs K X)) (Row.twist.app X) _ _ (htwist X)
  | cup V => exact hcup V
  | cap V => exact hcap V
  | coupon X Y f => exact hcoupon X Y f

end Value

section Faithful

variable [Subsingleton D]

section Compare

variable (F : FT ⥤ Row D) [F.Braided] {V : D} (e₀ : F.obj (FT.of [false]) ≅ Row.pos V)

variable (K) in
/-- The comparison of the value of a functor at the signs of a row with the row, for a given
comparison at the strand that is directed upwards. -/
def compare : ∀ X : FreeMonoidalCategory (D × Bool), @Iso (Row D) _ (F.obj (ends (signs K X))) X
  | .of (W, true) => e₀ ≪≫ eqToIso (congrArg Row.pos (Subsingleton.elim V W))
  | .of (W, false) => @ExactPairing.rightMateIso (Row D) _ _ _ _ _ _
      (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (FT.of [false]) (FT.of [true])
        (FT.strandPairing false)) (Row.exactPairing W)
      (e₀ ≪≫ eqToIso (congrArg Row.pos (Subsingleton.elim V W)))
  | .unit => (Functor.Monoidal.εIso F).symm
  | .tensor X Y => (Functor.Monoidal.μIso F (ends (signs K X)) (ends (signs K Y))).symm ≪≫
      (compare X ⊗ᵢ compare Y)

/-- The comparison carries the value of the cup to the cup. -/
theorem map_cup_comp_compare (W : D) :
    F.map (FramedHom.cup false : FT.of [] ⟶ FT.of [false] ⊗ FT.of [true]) ≫
      (compare K F e₀ ((FreeMonoidalCategory.of (W, true)).tensor (.of (W, false)))).hom =
    (compare K F e₀ FreeMonoidalCategory.unit).hom ≫ Row.mk (.cup W) :=
  @Functor.map_coevaluation_comp_rightMateIso _ _ _ _ F _ _ _ (FT.of [false]) (FT.of [true])
    (FT.strandPairing false) _ _ (Row.exactPairing W)
    (e₀ ≪≫ eqToIso (congrArg Row.pos (Subsingleton.elim V W)))

/-- The comparison carries the value of the cap to the cap. -/
theorem map_cap_comp_compare (W : D) :
    F.map (FramedHom.cap false : FT.of [true] ⊗ FT.of [false] ⟶ FT.of []) ≫
      (compare K F e₀ FreeMonoidalCategory.unit).hom =
    (compare K F e₀ ((FreeMonoidalCategory.of (W, false)).tensor (.of (W, true)))).hom ≫
      Row.mk (.cap W) :=
  @Functor.map_evaluation_comp_η _ _ _ _ F _ _ _ (FT.of [false]) (FT.of [true])
    (FT.strandPairing false) _ _ (Row.exactPairing W)
    (e₀ ≪≫ eqToIso (congrArg Row.pos (Subsingleton.elim V W)))

end Compare

/-- A morphism between two comparisons, with changes of its source and of its target. -/
theorem comp_comparison_eq {A : Type*} [Category* A] {a a' b b' x x' y y' : A} (e : a ≅ x)
    (d : b ≅ y) (e' : a' ≅ x') (d' : b' ≅ y') {r : a ⟶ a'} {s : x ⟶ x'} {r' : b' ⟶ b} {s' : y' ⟶ y}
    (h : r ≫ e'.hom = e.hom ≫ s) (h' : r' ≫ d.hom = d'.hom ≫ s') (c : x' ⟶ y') :
    (r ≫ e'.hom ≫ c ≫ d'.inv ≫ r') ≫ d.hom = e.hom ≫ s ≫ c ≫ s' := by
  simp only [Category.assoc, h', Iso.inv_hom_id_assoc, reassoc_of% h]

namespace Labelling

variable {ℓ : Labelling K D} (hℓ : ∀ X Y, Function.Bijective (ℓ.label X Y))

include hℓ

/-- **Diagrams in one colour have the same graph exactly when they are isotopic.** -/
theorem graphOf_eq_iff [Nonempty D] {X Y : FreeMonoidalCategory (D × Bool)}
    {T T' : RibbonDiagramB D X Y} : ℓ.graphOf T = ℓ.graphOf T' ↔ IsotopicB T T' := by
  refine ⟨fun h => ?_, ℓ.graphOf_eq_of_isotopic⟩
  obtain ⟨V⟩ := ‹Nonempty D›
  let _ : RightRigidCategory (Row D) := Row.rightRigid
  let _ : RigidCategory (Row D) := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, _, hF, hV⟩ := FT.exists_isRibbonFunctor_up (C := Row D) Row.twist Row.isRibbon
    (Row.pos V)
  let e := compare K F (eqToIso hV : F.obj (FT.of [false]) ≅ Row.pos V)
  let c (i : List Bool × List Bool × K) : @Quiver.Hom (Row D) _ (rowOf V i.1) (rowOf V i.2.1) :=
    Row.mk (.coupon _ _ ((hℓ (rowOf V i.1) (rowOf V i.2.1)).surjective i.2.2).choose)
  let t (i : List Bool × List Bool × K) : F.obj (FT.of i.1) ⟶ F.obj (FT.of i.2.1) :=
    eqToHom (congrArg (fun A : AllGraphs K => F.obj (ends A)) (signs_rowOf V i.1).symm) ≫
      (e (rowOf V i.1)).hom ≫ c i ≫ (e (rowOf V i.2.1)).inv ≫
        eqToHom (congrArg (fun A : AllGraphs K => F.obj (ends A)) (signs_rowOf V i.2.1))
  let L := lift F t hF.2.2
  let _ : L.Braided := liftBraided F t hF.2.2
  have hunit : ε L ≫ (e .unit).hom = 𝟙 (𝟙_ (Row D)) := Functor.Monoidal.ε_η F
  have htensor (X Y) : μ L (signs K X) (signs K Y) ≫ (e (X.tensor Y)).hom =
      (e X).hom ⊗ₘ (e Y).hom := Functor.Monoidal.μ_δ_assoc F _ _ _
  have hs {X Y : FreeMonoidalCategory (D × Bool)} (s : X ⟶ Y)
      (h : F.obj (ends (signs K X)) = F.obj (ends (signs K Y))) :
      eqToHom h ≫ (e Y).hom = (e X).hom ≫ Row.ofStruct s := by
    obtain ⟨h', e'⟩ := exists_signsFunctor_map_eq (K := K) s
    refine Eq.trans (congrArg (· ≫ (e Y).hom) ?_)
      (map_signsFunctor_comp L (fun X => (e X).hom) hunit htensor s)
    exact ((congrArg L.map e').trans (eqToHom_map L h')).symm
  have hc (X Y f) : t (ends (signs K X), ends (signs K Y), ℓ.label X Y f) ≫ (e Y).hom =
      (e X).hom ≫ Row.mk (.coupon X Y f) := by
    obtain ⟨s⟩ := nonempty_hom_rowOf K V X
    obtain ⟨s'⟩ := nonempty_hom_rowOf K V Y
    have h1 := hs s (congrArg (fun A : AllGraphs K => F.obj (ends A)) (signs_rowOf V _).symm)
    have h2 := hs (inv s') (congrArg (fun A : AllGraphs K => F.obj (ends A)) (signs_rowOf V _))
    have h3 : Row.ofStruct s ≫ c (ends (signs K X), ends (signs K Y), ℓ.label X Y f) ≫
        Row.ofStruct (inv s') = Row.mk (.coupon X Y f) :=
      (Row.sound (IsotopicB.coupon_struct s _ (inv s'))).trans
        (congrArg (fun f => Row.mk (.coupon X Y f)) ((hℓ X Y).injective
          ((ℓ.label_struct s _ (inv s')).trans ((hℓ _ _).surjective (ℓ.label X Y f)).choose_spec)))
    exact (comp_comparison_eq (e X) (e Y) (e (rowOf V _)) (e (rowOf V _)) h1 h2
      (c (ends (signs K X), ends (signs K Y), ℓ.label X Y f))).trans
        (congrArg ((e X).hom ≫ ·) h3)
  have key (T : RibbonDiagramB D X Y) : L.map (ℓ.graphOf T) ≫ (e Y).hom = (e X).hom ≫ Row.mk T :=
    ℓ.map_graphOf_comp L (fun X => (e X).hom) (fun X => hF.2.2 (ends X)) hunit htensor
      (map_cup_comp_compare F _) (map_cap_comp_compare F _) hc T
  exact Row.isotopic ((Iso.cancel_iso_hom_left (e X) _ _).1 ((key T).symm.trans
    ((congrArg (fun k => L.map k ≫ (e Y).hom) h).trans (key T'))))

end Labelling

end Faithful

/-! ### Every graph is the graph of a diagram -/

namespace Labelling

variable (ℓ : Labelling K D)

/-- A graph is the graph of a diagram, up to equalities of rows of signs. -/
def IsGraph {A B : AllGraphs K} (h : A ⟶ B) : Prop :=
  ∃ (X Y : FreeMonoidalCategory (D × Bool)) (T : RibbonDiagramB D X Y) (hX : A = signs K X)
    (hY : signs K Y = B), h = eqToHom hX ≫ ℓ.graphOf T ≫ eqToHom hY

variable {ℓ}

theorem isGraph_graphOf {X Y : FreeMonoidalCategory (D × Bool)} (T : RibbonDiagramB D X Y) :
    ℓ.IsGraph (ℓ.graphOf T) :=
  ⟨X, Y, T, rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

theorem IsGraph.tensor {A B A' B' : AllGraphs K} {h : A ⟶ B} {h' : A' ⟶ B'} (H : ℓ.IsGraph h)
    (H' : ℓ.IsGraph h') : ℓ.IsGraph (h ⊗ₘ h') := by
  obtain ⟨X, Y, T, rfl, rfl, rfl⟩ := H
  obtain ⟨X', Y', T', rfl, rfl, rfl⟩ := H'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isGraph_graphOf (T.tensor T')

variable [Subsingleton D] [Nonempty D]

/-- A graph between the signs of two rows is the graph of a diagram between these rows. -/
theorem IsGraph.exists_eq {X Y : FreeMonoidalCategory (D × Bool)} {h : signs K X ⟶ signs K Y}
    (H : ℓ.IsGraph h) : ∃ T : RibbonDiagramB D X Y, ℓ.graphOf T = h := by
  obtain ⟨X', Y', T, hX, hY, rfl⟩ := H
  obtain ⟨s⟩ := nonempty_hom_of_signs_eq hX
  obtain ⟨s'⟩ := nonempty_hom_of_signs_eq hY
  obtain ⟨_, e⟩ := exists_signsFunctor_map_eq (K := K) s
  obtain ⟨_, e'⟩ := exists_signsFunctor_map_eq (K := K) s'
  exact ⟨.comp (.struct s) (.comp T (.struct s')),
    congrArg₂ (fun k l => k ≫ ℓ.graphOf T ≫ l) e e'⟩

theorem IsGraph.comp {A B C : AllGraphs K} {h : A ⟶ B} {g : B ⟶ C} (H : ℓ.IsGraph h)
    (G : ℓ.IsGraph g) : ℓ.IsGraph (h ≫ g) := by
  obtain ⟨X, rfl⟩ := exists_signs_eq D A
  obtain ⟨Y, rfl⟩ := exists_signs_eq D B
  obtain ⟨Z, rfl⟩ := exists_signs_eq D C
  obtain ⟨T, rfl⟩ := H.exists_eq
  obtain ⟨T', rfl⟩ := G.exists_eq
  exact isGraph_graphOf (T.comp T')

variable (ℓ) in
/-- Framed tangles are graphs of diagrams. -/
theorem isGraph_inclusion_map {a b : FT} (f : a ⟶ b) :
    ℓ.IsGraph ((inclusion : FT ⥤ AllGraphs K).map f) := by
  have V := Classical.arbitrary D
  induction f using FT.hom_induction with
  | id a =>
    obtain ⟨X, hX⟩ := exists_signs_eq D (inclusion.obj a : AllGraphs K)
    rw [CategoryTheory.Functor.map_id, ← hX]
    exact isGraph_graphOf (.id X)
  | braiding s t =>
    have h : ∀ s t : Bool, ℓ.IsGraph ((inclusion : FT ⥤ AllGraphs K).map
        (β_ (FT.of [!s]) (FT.of [!t])).hom) ∧ ℓ.IsGraph ((inclusion : FT ⥤ AllGraphs K).map
        (β_ (FT.of [!s]) (FT.of [!t])).inv) := fun s t =>
      ⟨isGraph_graphOf (.crossing (.of (V, s)) (.of (V, t))),
        isGraph_graphOf (.crossingInv (.of (V, s)) (.of (V, t)))⟩
    cases s <;> cases t
    exacts [h true true, h true false, h false true, h false false]
  | twist => exact isGraph_graphOf (.twist (.of (V, true)))
  | cup => exact isGraph_graphOf (.cup V)
  | cap => exact isGraph_graphOf (.cap V)
  | comp ihf ihg =>
    rw [CategoryTheory.Functor.map_comp]
    exact ihf.comp ihg
  | tensor ihf ihg => exact (congrArg ℓ.IsGraph (of_tensorHom _ _)).mp (ihf.tensor ihg)

variable (hℓ : ∀ X Y, Function.Bijective (ℓ.label X Y))

include hℓ

/-- Every framed tangle with coupons is the graph of a diagram in one colour, up to equalities of
rows of signs. -/
theorem isGraph {A B : AllGraphs K} (h : A ⟶ B) : ℓ.IsGraph h := by
  induction h using hom_induction with
  | @of v w f =>
    exact ℓ.isGraph_inclusion_map f
  | coupon i =>
    obtain ⟨a, b, k⟩ := i
    obtain ⟨X, hX⟩ := exists_signs_eq D (inclusion.obj (FT.of a) : AllGraphs K)
    obtain ⟨Y, hY⟩ := exists_signs_eq D (inclusion.obj (FT.of b) : AllGraphs K)
    obtain ⟨f, rfl⟩ := (hℓ X Y).surjective k
    exact ⟨X, Y, .coupon X Y f, hX.symm, hY, (eqToHom_comp_labelled hX.symm hY _).symm⟩
  | comp f g ihf ihg => exact ihf.comp ihg
  | tensor f g ihf ihg => exact ihf.tensor ihg

/-- **Every framed tangle with coupons is the graph of a diagram in one colour.** -/
theorem exists_graphOf_eq {X Y : FreeMonoidalCategory (D × Bool)} (h : signs K X ⟶ signs K Y) :
    ∃ T : RibbonDiagramB D X Y, ℓ.graphOf T = h :=
  (isGraph hℓ h).exists_eq

/-- **Ribbon graphs in one colour are framed tangles with labelled coupons.** -/
theorem isEquivalence_functor : ℓ.functor.IsEquivalence where
  faithful :=
    ⟨fun {X Y f g} => Quotient.inductionOn₂ f g fun _ _ h =>
      Quotient.sound ((graphOf_eq_iff hℓ).1 h)⟩
  full := ⟨fun h => by
    obtain ⟨T, hT⟩ := exists_graphOf_eq hℓ h
    exact ⟨GraphCat.homMk T, hT⟩⟩
  essSurj := ⟨fun A => by
    obtain ⟨X, hX⟩ := exists_signs_eq D A
    exact ⟨X, ⟨eqToIso hX⟩⟩⟩

end Labelling

end FurtherNotions.CouponGraphs
