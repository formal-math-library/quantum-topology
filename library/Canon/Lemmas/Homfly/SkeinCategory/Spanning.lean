/-
Braids span the images of the tangles between positive points in a skein category.
-/
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Homfly.SkeinCategory.Crossings
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.Generation

/-!
# Braids span the tangles between positive points

Let `F` be a braided functor from the framed tangles to a linear braided category that sends the
crossing relation of upward strands to `z`, a positive kink to an invertible scalar times the
strand and a trivial circle to a scalar.  Then it sends every framed tangle from `n` upward points
to `n` upward points to a linear combination of images of braids.  Every tangle is a composite of
crossings, cups and caps tensored with strands, all of them admissible for the signed products,
and an admissible endomorphism of a product of positive points is a combination of braids.

* `Homfly.map_mem_span_braid`: the statement.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

noncomputable section

namespace CategoryTheory.Functor.Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X X' : C) [ExactPairing X X']
  [ExactPairing X' X] {V W : C}

/-- A monoidal functor carries a right partial trace to the right partial trace for the images
of the pairings. -/
theorem map_rightPartialTrace (h : V ⊗ X ⟶ W ⊗ X) :
    letI := mapExactPairing F X X'
    letI := mapExactPairing F X' X
    F.map (Pivotal.rightPartialTrace X X' h) =
      Pivotal.rightPartialTrace (F.obj X) (F.obj X') (μ F V X ≫ F.map h ≫ δ F W X) := by
  let _ := mapExactPairing F X X'
  let _ := mapExactPairing F X' X
  have h1 : η_ (F.obj X) (F.obj X') = ε F ≫ F.map (η_ X X') ≫ δ F X X' := rfl
  have h2 : ε_ (F.obj X') (F.obj X) = μ F X X' ≫ F.map (ε_ X' X) ≫ η F := rfl
  simp only [Pivotal.rightPartialTrace, h1, h2, Functor.map_comp, map_whiskerLeft,
    map_whiskerRight, map_associator, map_associator_inv, map_rightUnitor, map_rightUnitor_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_δ_assoc]

/-- A monoidal functor carries a left partial trace to the left partial trace for the images of
the pairings. -/
theorem map_leftPartialTrace (h : X ⊗ V ⟶ X ⊗ W) :
    letI := mapExactPairing F X X'
    letI := mapExactPairing F X' X
    F.map (Pivotal.leftPartialTrace X X' h) =
      Pivotal.leftPartialTrace (F.obj X) (F.obj X') (μ F X V ≫ F.map h ≫ δ F X W) := by
  let _ := mapExactPairing F X X'
  let _ := mapExactPairing F X' X
  have h1 : η_ (F.obj X') (F.obj X) = ε F ≫ F.map (η_ X' X) ≫ δ F X' X := rfl
  have h2 : ε_ (F.obj X) (F.obj X') = μ F X' X ≫ F.map (ε_ X X') ≫ η F := rfl
  simp only [Pivotal.leftPartialTrace, h1, h2, Functor.map_comp, map_whiskerLeft,
    map_whiskerRight, map_associator, map_associator_inv, map_leftUnitor, map_leftUnitor_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_δ_assoc]

end CategoryTheory.Functor.Monoidal

namespace Homfly

/-- A power and one more factor next to a power differ by a combination of braids, the
identity. -/
theorem isBraidComb_pow_succ {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {R : Type w} [CommRing R] [Preadditive C] [Linear R C] (X : C) (n : ℕ) :
    PTree.IsBraidComb X R (.pow (n + 1)) (.tensor .pt (.pow n)) (𝟙 (X ⊗ tensorPow X n)) ∧
      PTree.IsBraidComb X R (.tensor .pt (.pow n)) (.pow (n + 1)) (𝟙 (X ⊗ tensorPow X n)) :=
  PTree.IsBraidComb.of_isBraidIso (S := .pow (n + 1)) (T := .tensor .pt (.pow n))
    (Iso.refl (X ⊗ tensorPow X n))
    (by convert IsBraidIso.refl (V := X) (n + 1) using 1
        ext
        simp [PTree.norm, tensorPowMul, MonoidalCategory.tensorHom_def])

/-- The evaluation of a positive point followed by a product evaluated by a unit. -/
theorem evTensor_leftUnitor {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) {A P Q N : C} (q : N ≅ 𝟙_ C) (g : A ⟶ P) (p : P ⟶ Q) :
    STree.evTensor (λ_ X).hom (q.hom ▷ A ≫ ((λ_ A).hom ≫ g) ≫ p) =
      (ρ_ N ≪≫ q).hom ▷ (X ⊗ A) ≫ ((λ_ (X ⊗ A)).hom ≫ X ◁ g) ≫ X ◁ p := by
  simp only [STree.evTensor, braidHead_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
  simp only [Iso.trans_hom]
  monoidal

/-- The class of the crossing of two strands is their braiding. -/
theorem crossing_true_eq_braiding (s t : Bool) :
    (FramedHom.crossing true s t : FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s]) =
      (β_ (FT.of [s]) (FT.of [t])).hom :=
  ((congrArg (fun e : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
      FT.classFunctor.map e.hom) (RibbonCat.braiding_pt_pt s t)).trans
        (FramedHom.stacking.real_X_hom s t)).symm.trans
    (FT.classFunctor_map_braiding_hom [s] [t])

/-- The class of the opposite crossing of two strands is their inverse braiding. -/
theorem crossing_false_eq_braiding (s t : Bool) :
    (FramedHom.crossing false s t : FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s]) =
      (β_ (FT.of [t]) (FT.of [s])).inv := by
  have h : FT.classFunctor.map (β_ (RibbonCat.ofList [t]) (RibbonCat.ofList [s])).inv =
      (β_ (FT.of [t]) (FT.of [s])).inv := by
    refine IsIso.eq_inv_of_hom_inv_id (f := (β_ (FT.of [t]) (FT.of [s])).hom) ?_ |>.trans ?_
    · exact (congrArg (· ≫ _) (FT.classFunctor_map_braiding_hom [t] [s]).symm).trans
        ((FT.classFunctor.map_comp _ _).symm.trans
          ((congrArg FT.classFunctor.map (Iso.hom_inv_id _)).trans (FT.classFunctor.map_id _)))
    · exact IsIso.Iso.inv_hom _
  exact ((congrArg (fun e : RibbonCat.pt t ⊗ RibbonCat.pt s ≅ RibbonCat.pt s ⊗ RibbonCat.pt t =>
      FT.classFunctor.map e.inv) (RibbonCat.braiding_pt_pt t s)).trans
        (FramedHom.stacking.real_X_inv t s)).symm.trans h

/-- The twist of an upward strand is the curl on its right. -/
theorem twist_eq_rightPartialTrace :
    FT.twist.hom.app (FT.of [false]) =
      @Pivotal.rightPartialTrace FT _ _ (FT.of [false]) (FT.of [true]) (FT.strandPairing false)
        (FT.strandPairing' false) _ _ (β_ (FT.of [false]) (FT.of [false])).hom := by
  rw [FT.twist_hom_app, FT.twistHom_singleton, ← FT.classFunctor_map_twistPt,
    show (RibbonCat.twistPt false).hom = RibbonCat.curlR true false from rfl,
    RibbonCat.curlR_true]
  let _ := RibbonCat.pairing false
  let _ := RibbonCat.pairing' false
  unfold Pivotal.rightPartialTrace
  simp only [Functor.map_comp]
  erw [FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_whiskerRight,
    FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_cup, FT.classFunctor_map_cap',
    FT.classFunctor_map_braiding_hom]
  rfl

/-- The twist of an upward strand is the curl on its left. -/
theorem twist_eq_leftPartialTrace :
    FT.twist.hom.app (FT.of [false]) =
      @Pivotal.leftPartialTrace FT _ _ (FT.of [false]) (FT.of [true]) (FT.strandPairing false)
        (FT.strandPairing' false) _ _ (β_ (FT.of [false]) (FT.of [false])).hom := by
  rw [FT.twist_hom_app, FT.twistHom_singleton, ← FT.classFunctor_map_twistPt,
    show (RibbonCat.twistPt false).hom = RibbonCat.curlR true false from rfl,
    ← RibbonCat.curlL_pos, RibbonCat.curlL_true]
  let _ := RibbonCat.pairing false
  let _ := RibbonCat.pairing' false
  unfold Pivotal.leftPartialTrace
  simp only [Functor.map_comp]
  erw [FT.classFunctor_map_whiskerRight, FT.classFunctor_map_whiskerLeft,
    FT.classFunctor_map_whiskerRight, FT.classFunctor_map_cup', FT.classFunctor_map_cap,
    FT.classFunctor_map_braiding_hom]
  rfl

/-- The signed tree of one point of sign `s`: `false` is positive. -/
@[reducible] def signTree : Bool → STree
  | false => .pos
  | true => .neg

/-- The signed tree of a sign word. -/
@[reducible] def wordTree : List Bool → STree
  | [] => .unit
  | s :: w => .tensor (signTree s) (wordTree w)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : FT ⥤ C)

section Monoidal

variable [F.Monoidal]

/-- The word of `n` upward points, as the `n`-th power of one of them. -/
abbrev upWord (n : ℕ) : List Bool :=
  tensorPow (C := FT) (FT.of [false]) n

/-- The image of the positive point. -/
abbrev pos : C := F.obj (FT.of [false])

/-- The image of the negative point. -/
abbrev neg : C := F.obj (FT.of [true])

/-- The image of one point as the value of its tree. -/
def signIso : ∀ s : Bool, (signTree s).obj (pos F) (neg F) ≅ F.obj (FT.of [s])
  | false => Iso.refl _
  | true => Iso.refl _

/-- The image of a word as the value of its tree. -/
def wordIso : ∀ w : List Bool, (wordTree w).obj (pos F) (neg F) ≅ F.obj (FT.of w)
  | [] => Functor.Monoidal.εIso F
  | s :: w => (signIso F s ⊗ᵢ wordIso w) ≪≫ Functor.Monoidal.μIso F (FT.of [s]) (FT.of w)

/-- The product of two trees of words as the tree of the word. -/
def appendIso : ∀ v w : List Bool, (wordTree v).obj (pos F) (neg F) ⊗
    (wordTree w).obj (pos F) (neg F) ≅ (wordTree (v ++ w)).obj (pos F) (neg F)
  | [], w => λ_ ((wordTree w).obj (pos F) (neg F))
  | s :: v, w => α_ ((signTree s).obj (pos F) (neg F)) _ _ ≪≫
      whiskerLeftIso ((signTree s).obj (pos F) (neg F)) (appendIso v w)

/-- The comparisons of the images of words are compatible with juxtaposition. -/
theorem appendIso_hom_comp_wordIso : ∀ v w : List Bool,
    (appendIso F v w).hom ≫ (wordIso F (v ++ w)).hom =
      ((wordIso F v).hom ⊗ₘ (wordIso F w).hom) ≫ μ F (FT.of v) (FT.of w)
  | [], w => by
    have h : (λ_ (F.obj (FT.of w))).hom = ε F ▷ F.obj (FT.of w) ≫ μ F (𝟙_ FT) (FT.of w) := by
      rw [Functor.LaxMonoidal.left_unitality F (FT.of w),
        show F.map (λ_ (FT.of w)).hom = 𝟙 _ from F.map_id _]
      exact congrArg _ (Category.comp_id _)
    change (λ_ _).hom ≫ (wordIso F w).hom =
      (ε F ⊗ₘ (wordIso F w).hom) ≫ μ F (𝟙_ FT) (FT.of w)
    rw [tensorHom_def', Category.assoc, ← h, ← leftUnitor_naturality]
  | s :: v, w => by
    have h : μ F (FT.of [s]) (FT.of v) ▷ F.obj (FT.of w) ≫ μ F (FT.of (s :: v)) (FT.of w) =
        (α_ (F.obj (FT.of [s])) (F.obj (FT.of v)) (F.obj (FT.of w))).hom ≫
          F.obj (FT.of [s]) ◁ μ F (FT.of v) (FT.of w) ≫
            μ F (FT.of [s]) (FT.of (v ++ w)) := by
      refine Eq.trans ?_ (Functor.LaxMonoidal.associativity F (FT.of [s]) (FT.of v) (FT.of w))
      rw [show F.map (α_ (FT.of [s]) (FT.of v) (FT.of w)).hom = 𝟙 _ from F.map_id _]
      exact congrArg _ (Category.comp_id _).symm
    change ((α_ _ _ _).hom ≫ _ ◁ (appendIso F v w).hom) ≫
        ((signIso F s).hom ⊗ₘ (wordIso F (v ++ w)).hom) ≫ μ F (FT.of [s]) (FT.of (v ++ w)) =
      ((((signIso F s).hom ⊗ₘ (wordIso F v).hom) ≫ μ F (FT.of [s]) (FT.of v)) ⊗ₘ
        (wordIso F w).hom) ≫ μ F (FT.of (s :: v)) (FT.of w)
    rw [Category.assoc, tensorHom_def' (((signIso F s).hom ⊗ₘ (wordIso F v).hom) ≫ _),
      comp_whiskerRight, Category.assoc, Category.assoc, h,
      tensorHom_def' (signIso F s).hom, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      appendIso_hom_comp_wordIso v w]
    simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    rw [whisker_exchange_assoc]
    monoidal

/-- The morphism of trees induced by a tangle. -/
abbrev treeMap {v w : List Bool} (f : FT.of v ⟶ FT.of w) :
    (wordTree v).obj (pos F) (neg F) ⟶ (wordTree w).obj (pos F) (neg F) :=
  (wordIso F v).hom ≫ F.map f ≫ (wordIso F w).inv

variable [BraidedCategory C] {R : Type w} [CommRing R] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C] {c : pos F ⊗ neg F ⟶ 𝟙_ C}

omit [F.Monoidal] in
open STree in
/-- Juxtaposition of trees of words and its inverse are admissible. -/
theorem isAdmissible_appendIso : ∀ v w : List Bool,
    IsAdmissible (pos F) (neg F) c R (.tensor (wordTree v) (wordTree w)) (wordTree (v ++ w))
        (appendIso F v w).hom ∧
      IsAdmissible (pos F) (neg F) c R (wordTree (v ++ w)) (.tensor (wordTree v) (wordTree w))
        (appendIso F v w).inv
  | [], _ => isAdmissible_leftUnitor _
  | s :: v, w =>
    ⟨(isAdmissible_associator (signTree s) (wordTree v) (wordTree w)).1.comp
        ((isAdmissible_appendIso v w).1.whiskerLeft (signTree s)),
      ((isAdmissible_appendIso v w).2.whiskerLeft (signTree s)).comp
        (isAdmissible_associator (signTree s) (wordTree v) (wordTree w)).2⟩

/-- The tree of a word of two points is the product of the two points. -/
theorem exists_pairIso (s t : Bool) :
    ∃ e : (signTree s).obj (pos F) (neg F) ⊗ (signTree t).obj (pos F) (neg F) ≅
        (wordTree [s, t]).obj (pos F) (neg F),
      e.hom ≫ (wordIso F [s, t]).hom =
        ((signIso F s).hom ⊗ₘ (signIso F t).hom) ≫ μ F (FT.of [s]) (FT.of [t]) ∧
      STree.IsAdmissible (pos F) (neg F) c R (.tensor (signTree s) (signTree t))
        (wordTree [s, t]) e.hom ∧
      STree.IsAdmissible (pos F) (neg F) c R (wordTree [s, t])
        (.tensor (signTree s) (signTree t)) e.inv := by
  refine ⟨whiskerLeftIso _ (ρ_ _).symm, ?_,
    (STree.isAdmissible_rightUnitor (signTree t)).2.whiskerLeft (signTree s),
    (STree.isAdmissible_rightUnitor (signTree t)).1.whiskerLeft (signTree s)⟩
  have h : (ρ_ _).inv ≫ (wordIso F [t]).hom = (signIso F t).hom := by
    change (ρ_ _).inv ≫ ((signIso F t).hom ⊗ₘ ε F) ≫ μ F (FT.of [t]) (𝟙_ FT) = _
    have h' : F.obj (FT.of [t]) ◁ ε F ≫ μ F (FT.of [t]) (𝟙_ FT) =
        (ρ_ (F.obj (FT.of [t]))).hom := by
      rw [Functor.LaxMonoidal.right_unitality F (FT.of [t]),
        show F.map (ρ_ (FT.of [t])).hom = 𝟙 _ from F.map_id _]
      exact congrArg _ (Category.comp_id _).symm
    rw [MonoidalCategory.tensorHom_def, Category.assoc, h']
    simp
  change _ ◁ (ρ_ _).inv ≫ ((signIso F s).hom ⊗ₘ (wordIso F [t]).hom) ≫ μ F _ _ = _
  rw [tensorHom_def' (signIso F s).hom, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, tensorHom_def', Category.assoc]

/-- The image under `F` of the cup and the cap of an upward strand. -/
@[instance_reducible]
def posPairing : ExactPairing (pos F) (neg F) :=
  @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (FT.of [false]) (FT.of [true])
    (FT.strandPairing false)

/-- The image under `F` of the cup and the cap on the other side of an upward strand. -/
@[instance_reducible]
def negPairing : ExactPairing (neg F) (pos F) :=
  @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (FT.of [true]) (FT.of [false])
    (FT.strandPairing' false)

attribute [local instance] posPairing negPairing

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The tree of a juxtaposition of tangles is that of the product. -/
theorem treeMap_tensor {u v w z : List Bool} (f : FT.of u ⟶ FT.of v) (g : FT.of w ⟶ FT.of z) :
    treeMap F (show FT.of (u ++ w) ⟶ FT.of (v ++ z) from f ⊗ₘ g) =
      (appendIso F u w).inv ≫ (treeMap F f ⊗ₘ treeMap F g) ≫ (appendIso F v z).hom := by
  rw [Iso.eq_inv_comp, ← cancel_mono (wordIso F (v ++ z)).hom]
  simp only [treeMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% appendIso_hom_comp_wordIso F u w, appendIso_hom_comp_wordIso F v z,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc]
  exact congrArg _ (Functor.LaxMonoidal.μ_natural F f g).symm

/-- The images of the cup and of the cap of a pairing of two points are those of the trees. -/
theorem isAdmissible_treeMap_cupCap {x κ : Rˣ} {z d : R}
    (D : SkeinData (pos F) (neg F) x z d κ) (s : Bool) :
    STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R .unit (wordTree [s, !s])
        (treeMap F (v := []) (w := [s, !s]) (FramedHom.cup s)) ∧
      STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R (wordTree [!s, s]) .unit
        (treeMap F (v := [!s, s]) (w := []) (FramedHom.cap s)) := by
  obtain ⟨hη, hε, hη', hε'⟩ := D.isAdmissible_cups
  constructor
  · obtain ⟨e, he, he1, -⟩ := exists_pairIso (c := ε_ (neg F) (pos F)) (R := R) F s (!s)
    suffices h : ∃ g, STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R .unit
        (.tensor (signTree s) (signTree (!s))) g ∧
        g ≫ ((signIso F s).hom ⊗ₘ (signIso F (!s)).hom) ≫ μ F _ _ =
          ε F ≫ F.map (show FT.of [] ⟶ FT.of [s, !s] from FramedHom.cup s) by
      obtain ⟨g, hg, hg'⟩ := h
      convert hg.comp he1 using 1
      rw [← cancel_mono (wordIso F [s, !s]).hom]
      simp only [treeMap, Category.assoc, Iso.inv_hom_id, Category.comp_id, he, hg']
      rfl
    cases s with
    | false =>
      refine ⟨η_ (pos F) (neg F), hη, ?_⟩
      change (ε F ≫ F.map _ ≫ δ F (FT.of [false]) (FT.of [true])) ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫
        μ F (FT.of [false]) (FT.of [true]) = _
      simp only [id_tensorHom_id, Category.id_comp, Category.assoc, Functor.Monoidal.δ_μ]
      exact congrArg _ (Category.comp_id _)
    | true =>
      refine ⟨η_ (neg F) (pos F), hη', ?_⟩
      change (ε F ≫ F.map _ ≫ δ F (FT.of [true]) (FT.of [false])) ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫
        μ F (FT.of [true]) (FT.of [false]) = _
      simp only [id_tensorHom_id, Category.id_comp, Category.assoc, Functor.Monoidal.δ_μ]
      exact congrArg _ (Category.comp_id _)
  · obtain ⟨e, he, -, he2⟩ := exists_pairIso (c := ε_ (neg F) (pos F)) (R := R) F (!s) s
    suffices h : ∃ g, STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R
        (.tensor (signTree (!s)) (signTree s)) .unit g ∧
        g ≫ ε F = ((signIso F (!s)).hom ⊗ₘ (signIso F s).hom) ≫ μ F _ _ ≫
          F.map (show FT.of [!s, s] ⟶ FT.of [] from FramedHom.cap s) by
      obtain ⟨g, hg, hg'⟩ := h
      convert he2.comp hg using 1
      rw [← cancel_epi e.hom, ← cancel_mono (wordIso F []).hom]
      simp only [treeMap, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      rw [reassoc_of% he]
      exact hg'.symm
    cases s with
    | false =>
      refine ⟨ε_ (pos F) (neg F), hε, ?_⟩
      change (μ F (FT.of [true]) (FT.of [false]) ≫ F.map _ ≫ η F) ≫ ε F = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
      simp only [id_tensorHom_id, Category.id_comp, Category.assoc, Functor.Monoidal.η_ε]
      exact congrArg _ (Category.comp_id _)
    | true =>
      refine ⟨ε_ (neg F) (pos F), hε', ?_⟩
      change (μ F (FT.of [false]) (FT.of [true]) ≫ F.map _ ≫ η F) ≫ ε F = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
      simp only [id_tensorHom_id, Category.id_comp, Category.assoc, Functor.Monoidal.η_ε]
      exact congrArg _ (Category.comp_id _)

open STree in
/-- Goodness at a product of positive points, and the evaluation of such a product. -/
theorem exists_posTree : ∀ n : ℕ,
    ∃ (j : tensorPow (pos F) n ≅ (wordTree (upWord n)).obj (pos F) (neg F))
      (q : (wordTree (upWord n)).negPart.obj (pos F) ≅ 𝟙_ C)
      (p : tensorPow (pos F) n ≅
        (wordTree (upWord n)).posPart.obj (pos F)),
      j.hom ≫ (wordIso F (upWord n)).hom =
          (tensorPowIso F (FT.of [false]) n).hom ∧
        (PTree.IsBraidComb (pos F) R (wordTree (upWord n)).negPart .unit q.hom ∧
          PTree.IsBraidComb (pos F) R .unit (wordTree (upWord n)).negPart
            q.inv) ∧
        (PTree.IsBraidComb (pos F) R (.pow n) (wordTree (upWord n)).posPart
            p.hom ∧
          PTree.IsBraidComb (pos F) R (wordTree (upWord n)).posPart (.pow n)
            p.inv) ∧
        (wordTree (upWord n)).ev (pos F) (neg F) c =
          q.hom ▷ _ ≫ ((λ_ _).hom ≫ j.inv) ≫ p.hom
  | 0 => by
    have h : PTree.IsBraidComb (pos F) R (.pow 0) .unit (𝟙 (𝟙_ C)) ∧
        PTree.IsBraidComb (pos F) R .unit (.pow 0) (𝟙 (𝟙_ C)) :=
      PTree.IsBraidComb.of_isBraidIso (S := .pow 0) (T := .unit) (Iso.refl (𝟙_ C))
        (by convert IsBraidIso.refl (V := pos F) 0 using 1; ext; simp [PTree.norm])
    refine ⟨Iso.refl _, Iso.refl _, Iso.refl _, ?_,
      ⟨PTree.IsBraidComb.id .unit, PTree.IsBraidComb.id .unit⟩, h, ?_⟩
    · exact Category.id_comp _
    · change (λ_ (𝟙_ C)).hom = 𝟙 _ ▷ 𝟙_ C ≫ ((λ_ _).hom ≫ 𝟙 _) ≫ 𝟙 _
      simp
  | n + 1 => by
    obtain ⟨j, q, p, hj, hq, hp, he⟩ := exists_posTree n
    have h := isBraidComb_pow_succ (R := R) (pos F) n
    refine ⟨whiskerLeftIso (pos F) j, ρ_ _ ≪≫ q, whiskerLeftIso (pos F) p, ?_,
      ⟨(PTree.IsBraidComb.rightUnitor _).1.comp hq.1,
        hq.2.comp (PTree.IsBraidComb.rightUnitor _).2⟩, ⟨?_, ?_⟩, ?_⟩
    · change pos F ◁ j.hom ≫ (𝟙 _ ⊗ₘ (wordIso F _).hom) ≫ μ F _ _ = _
      rw [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, hj]
      rfl
    · have h' := h.1.comp (hp.1.whiskerLeft .pt)
      erw [Category.id_comp] at h'
      exact h'
    · have h' := (hp.2.whiskerLeft .pt).comp h.2
      erw [Category.comp_id] at h'
      exact h'
    · change STree.evTensor (λ_ (pos F)).hom ((wordTree (upWord n)).ev
        (pos F) (neg F) c) = _
      rw [he]
      exact evTensor_leftUnitor (pos F) _ _ _

end Monoidal

section Braided

attribute [local instance] posPairing negPairing

variable [BraidedCategory C] [F.Braided] {R : Type w} [CommRing R] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

/-- The images of the crossings of two points are the braidings of their trees, or the inverse
ones. -/
theorem isAdmissible_treeMap_crossing {x κ : Rˣ} {z d : R}
    (D : SkeinData (pos F) (neg F) x z d κ) (p s t : Bool) :
    STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R (wordTree [s, t]) (wordTree [t, s])
      (treeMap F (v := [s, t]) (w := [t, s]) (FramedHom.crossing p s t)) := by
  obtain ⟨e, he, -, he2⟩ := exists_pairIso (c := ε_ (neg F) (pos F)) (R := R) F s t
  obtain ⟨e', he', he1', -⟩ := exists_pairIso (c := ε_ (neg F) (pos F)) (R := R) F t s
  have hsign : ∀ b : Bool, signTree b = .pos ∨ signTree b = .neg := by
    rintro (_ | _) <;> simp
  suffices h : ∃ g, STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R
      (.tensor (signTree s) (signTree t)) (.tensor (signTree t) (signTree s)) g ∧
      g ≫ ((signIso F t).hom ⊗ₘ (signIso F s).hom) ≫ μ F (FT.of [t]) (FT.of [s]) =
        ((signIso F s).hom ⊗ₘ (signIso F t).hom) ≫ μ F (FT.of [s]) (FT.of [t]) ≫
          F.map (show FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s] from
            FramedHom.crossing p s t) by
    obtain ⟨g, hg, hg'⟩ := h
    convert he2.comp (hg.comp he1') using 1
    rw [← cancel_epi e.hom, ← cancel_mono (wordIso F [t, s]).hom]
    simp only [treeMap, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc,
      he', hg']
    rw [reassoc_of% he]
  cases p with
  | true =>
    refine ⟨_, (D.isAdmissible_crossings _ _ (hsign s) (hsign t)).1, ?_⟩
    rw [crossing_true_eq_braiding, ← BraidedCategory.braiding_naturality_assoc,
      ← Functor.LaxBraided.braided]
  | false =>
    refine ⟨_, (D.isAdmissible_crossings _ _ (hsign t) (hsign s)).2, ?_⟩
    rw [crossing_false_eq_braiding, Iso.inv_comp_eq, ← BraidedCategory.braiding_naturality_assoc,
      ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Every tangle is admissible.** -/
theorem isAdmissible_treeMap {x κ : Rˣ} {z d : R}
    (D : SkeinData (pos F) (neg F) x z d κ) {v w : List Bool} (f : FramedHom v w) :
    STree.IsAdmissible (pos F) (neg F) (ε_ (neg F) (pos F)) R (wordTree v) (wordTree w)
      (treeMap F (v := v) (w := w) f) := by
  induction FramedHom.isGenerated f with
  | strands v =>
    convert STree.isAdmissible_id (c := ε_ (neg F) (pos F)) (R := R) (wordTree v) using 1
    change (wordIso F v).hom ≫ F.map (𝟙 (FT.of v)) ≫ (wordIso F v).inv = _
    simp
  | crossing p s t => exact isAdmissible_treeMap_crossing F D p s t
  | cup s => exact (isAdmissible_treeMap_cupCap F D s).1
  | cap s => exact (isAdmissible_treeMap_cupCap F D s).2
  | @comp u v w f g _ _ hf hg =>
    convert hf.comp hg using 1
    change (wordIso F u).hom ≫ F.map (CategoryStruct.comp (obj := FT) (X := FT.of u)
      (Y := FT.of v) (Z := FT.of w) f g) ≫ (wordIso F w).inv = _
    simp only [treeMap, Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg _ (F.map_comp_assoc _ _ _)
  | @tensor u v w z f g _ _ hf hg =>
    have h := ((hf.whiskerRight (wordTree w)).comp (hg.whiskerLeft (wordTree v)))
    rw [← MonoidalCategory.tensorHom_def] at h
    convert (isAdmissible_appendIso F u w).2.comp (h.comp (isAdmissible_appendIso F v z).1)
      using 1
    exact treeMap_tensor F f g

end Braided

/-- **Braids span the tangles between positive points.**  A braided functor from framed tangles
that satisfies the three local relations sends a tangle from `n` upward points to `n` upward
points to a linear combination of images of braids. -/
theorem map_mem_span_braid {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {R : Type w} [CommRing R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] (F : FT ⥤ C) [F.Braided] {x v : Rˣ} {z d : R}
    (hcross : (↑x⁻¹ : R) • F.map (β_ (FT.of [false]) (FT.of [false])).hom -
      (x : R) • F.map (β_ (FT.of [false]) (FT.of [false])).inv =
        z • 𝟙 (F.obj (FT.of [false] ⊗ FT.of [false])))
    (hkink : F.map (FT.twist.hom.app (FT.of [false])) =
      ((x : R) * (↑v⁻¹ : R)) • 𝟙 (F.obj (FT.of [false])))
    (hcirc : F.map Homfly.circle = d • 𝟙 (F.obj (FT.of [])))
    (n : ℕ) (T : tensorPow (FT.of [false]) n ⟶ tensorPow (FT.of [false]) n) :
    F.map T ∈ Submodule.span R
      (Set.range fun b => F.map (rep (FT.of [false]) n b).hom) := by
  let _ := posPairing F
  let _ := negPairing F
  let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  let _ : ExactPairing (FT.of [true]) (FT.of [false]) := FT.strandPairing' false
  have hb : (β_ (pos F) (pos F)).hom = μ F (FT.of [false]) (FT.of [false]) ≫
      F.map (β_ (FT.of [false]) (FT.of [false])).hom ≫ δ F (FT.of [false]) (FT.of [false]) := by
    rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
  have hb' : (β_ (pos F) (pos F)).inv = μ F (FT.of [false]) (FT.of [false]) ≫
      F.map (β_ (FT.of [false]) (FT.of [false])).inv ≫ δ F (FT.of [false]) (FT.of [false]) := by
    have e : β_ (pos F) (pos F) = Functor.Monoidal.μIso F _ _ ≪≫
        F.mapIso (β_ (FT.of [false]) (FT.of [false])) ≪≫
          (Functor.Monoidal.μIso F _ _).symm := Iso.ext hb
    simp [e]
  have D : SkeinData (pos F) (neg F) x z d (x * v⁻¹) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hb, hb', ← Linear.comp_smul, ← Linear.smul_comp, ← Linear.comp_smul,
        ← Linear.smul_comp, ← Preadditive.comp_sub, ← Preadditive.sub_comp, hcross]
      simp
    · rw [hb, ← Functor.Monoidal.map_rightPartialTrace F (FT.of [false]) (FT.of [true]),
        ← twist_eq_rightPartialTrace, hkink, Units.val_mul]
    · rw [hb, ← Functor.Monoidal.map_leftPartialTrace F (FT.of [false]) (FT.of [true]),
        ← twist_eq_leftPartialTrace, hkink, Units.val_mul]
    · change (ε F ≫ F.map _ ≫ δ F (FT.of [false]) (FT.of [true])) ≫
        (μ F (FT.of [false]) (FT.of [true]) ≫ F.map _ ≫ η F) = _
      simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
      rw [← Functor.map_comp_assoc]
      erw [hcirc]
      rw [Linear.smul_comp, Linear.comp_smul]
      exact congrArg (d • ·)
        ((congrArg _ (Category.id_comp _)).trans (Functor.Monoidal.ε_η F))
  obtain ⟨j, q, p, hj, hq, hp, he⟩ :=
    exists_posTree (c := ε_ (neg F) (pos F)) (R := R) F n
  have key : ∀ f : tensorPow (pos F) n ⟶
      (wordTree (upWord n)).obj (pos F) (neg F) ⊗ 𝟙_ C,
      STree.IsGood (pos F) (neg F) (ε_ (neg F) (pos F)) R
          (wordTree (upWord n)) (.pow n) .unit f ↔
        PTree.IsBraidComb (pos F) R (.pow n) (.pow n) (f ≫ (ρ_ _).hom ≫ j.inv) := by
    intro f
    refine (STree.isGood_iff_of_ev_eq (T := .pow n) (U := .unit) (P := .pow n) (Q := .unit)
      f q p _ hq hp he).trans ?_
    refine STree.isBraidComb_congr (λ_ _) (ρ_ _) (PTree.IsBraidComb.leftUnitor (.pow n))
      (PTree.IsBraidComb.rightUnitor (.pow n)) ?_
    rw [← leftUnitor_naturality_assoc]
    monoidal
  have h0 : STree.IsGood (pos F) (neg F) (ε_ (neg F) (pos F)) R
      (wordTree (upWord n)) (.pow n) .unit (j.hom ≫ (ρ_ _).inv) := by
    rw [key]
    simpa using PTree.IsBraidComb.id (X := pos F) (R := R) (.pow n)
  have h1 := (key _).1 (isAdmissible_treeMap F D T _ _ _ h0)
  have h2 : PTree.IsBraidComb (pos F) R (.pow n) (.pow n)
      ((tensorPowIso F (FT.of [false]) n).hom ≫ F.map T ≫
        (tensorPowIso F (FT.of [false]) n).inv) := by
    convert h1 using 1
    rw [show tensorPowIso F (FT.of [false]) n = j ≪≫ wordIso F (upWord n) from Iso.ext hj.symm]
    simp [treeMap]
  let L : (tensorPow (pos F) n ⟶ tensorPow (pos F) n) →ₗ[R]
      (F.obj (tensorPow (FT.of [false]) n) ⟶ F.obj (tensorPow (FT.of [false]) n)) :=
    (Linear.rightComp R _ (tensorPowIso F (FT.of [false]) n).hom).comp
      (Linear.leftComp R _ (tensorPowIso F (FT.of [false]) n).inv)
  have h3 := Submodule.apply_mem_span_image_of_mem_span L h2.mem_span_range_rep
  rw [← Set.range_comp] at h3
  convert h3 using 3
  · funext b
    rw [Function.comp_apply, ← mapAutTensorPow_rep F, mapAutTensorPow_hom]
    simp [L]
  · simp [L]

end Homfly

end
