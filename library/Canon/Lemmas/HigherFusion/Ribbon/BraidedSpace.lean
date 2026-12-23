import Canon.HigherCat.SegalSpace
import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The (∞,1)-category of rigid braided monoidal (∞,1)-categories and its homotopy fixed points

The ∞-groupoid `Brd` of rigid braided monoidal (∞,1)-categories only has equivalences.  With all
functors they form an (∞,1)-category, here a simplicial space.  Its level `m` is the space of
strings of `m` functors, and a simplex of this space is a string of maps between families of
graphical calculi over the simplex.  Rotations act on all levels by turning the framings, as they do
on `Brd`, the level zero.  The homotopy fixed points of the levels form the (∞,1)-category of
homotopy fixed points: ribbon (∞,1)-categories with the functors that respect the structure of a
fixed point.

## Main definitions

* `Supplements.braidedSpace`: the (∞,1)-category of rigid braided monoidal (∞,1)-categories.
* `Supplements.brdStrings`: its level zero is `Brd`.
* `Supplements.fixedPointSpace`: the (∞,1)-category of homotopy fixed points of the rotations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

variable {p q r : SimplexCategory}

/-- The map of framings carries the constant framings over vertices to such framings. -/
def KeepsVertices (α : solidFramings p ⟶ solidFramings q) : Prop :=
  ∀ i g, ∃ i' g', ∀ J, α.app (op J) (ContinuousMap.const _ g, OrderHom.const _ i) =
    (ContinuousMap.const _ g', OrderHom.const _ i')

/-- Composites of such maps are such maps. -/
theorem KeepsVertices.comp {α : solidFramings p ⟶ solidFramings q}
    {β : solidFramings q ⟶ solidFramings r} (hα : KeepsVertices α) (hβ : KeepsVertices β) :
    KeepsVertices (α ≫ β) := fun i g => by
  obtain ⟨i', g', h⟩ := hα i g
  obtain ⟨i'', g'', h'⟩ := hβ i' g'
  exact ⟨i'', g'', fun J => (congrArg (β.app (op J)) (h J)).trans (h' J)⟩

/-- Operators of simplices are such maps. -/
theorem keepsVertices_map (θ : p ⟶ q) : KeepsVertices (solidFramings.map θ) :=
  fun i g => ⟨θ.toOrderHom i, g, fun _ => rfl⟩

/-- Turns are such maps. -/
theorem keepsVertices_turn (h : C(ExtSimplex p.len, Matrix.rotationGroup 3)) :
    KeepsVertices (solidFramings.turn h) := fun i g => ⟨i, g * h (ExtSimplex.vertex i), fun _ =>
  Prod.ext (ContinuousMap.ext fun s => congrArg (fun t => g * h t)
    (ExtSimplex.map_fun_const i s)) rfl⟩

/-- The category of the families of graphical calculi over a simplex and all maps between them:
families of rigid braided monoidal (∞,1)-categories and of functors. -/
abbrev CalculusFunctors (p : SimplexCategory) : Type 1 :=
  ObjectProperty.FullSubcategory (IsCalculusFamily (p := p))

namespace CalculusFunctors

/-- Families of calculi and of functors restrict along maps of framings. -/
def restrict (α : solidFramings p ⟶ solidFramings q) (hα : KeepsVertices α) :
    CalculusFunctors q ⥤ CalculusFunctors p :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    (Functor.whiskeringLeft _ _ SSet.{0}).obj (CategoryOfElements.map α)) fun F =>
      F.property.restrict α hα

/-- Restriction along a composite. -/
theorem nerveMap_restrict_comp {α : solidFramings p ⟶ solidFramings q}
    {β : solidFramings q ⟶ solidFramings r} (hα : KeepsVertices α) (hβ : KeepsVertices β)
    {γ : solidFramings p ⟶ solidFramings r} (h : α ≫ β = γ) (hγ : KeepsVertices γ) :
    nerveMap (restrict β hβ) ≫ nerveMap (restrict α hα) = nerveMap (restrict γ hγ) := by
  subst h
  rfl

/-- Restriction along the identity. -/
theorem nerveMap_restrict_id {α : solidFramings p ⟶ solidFramings p} (h : α = 𝟙 _)
    (hα : KeepsVertices α) : nerveMap (restrict α hα) = 𝟙 _ := by
  subst h
  rfl

end CalculusFunctors

/-- The strings of functors between families of calculi, over all simplices. -/
def functorNerves : SimplexCategoryᵒᵖ ⥤ SSet.{1} where
  obj p := nerve (CalculusFunctors p.unop)
  map θ := nerveMap (CalculusFunctors.restrict _ (keepsVertices_map θ.unop))

/-- The (∞,1)-category of rigid braided monoidal (∞,1)-categories and their functors, as a
simplicial space: the spaces of strings of functors.  It is a complete Segal space
(`Supplements.isCompleteSegalSpace_braidedSpace`), and the functors between two categories are the
coherent transformations between their double deloopings
(`Supplements.exists_isWeakEquivalence_coherentNat_braidedSpace`). -/
def braidedSpace : SimplicialObject SSet.{1} :=
  functorNerves.flip

/-- A family of rotations over a simplex turns the framings of the strings of functors over it. -/
def functorNerves.turn {p : SimplexCategoryᵒᵖ} (g : rotations.obj p) :
    functorNerves.obj p ⟶ functorNerves.obj p :=
  nerveMap (CalculusFunctors.restrict _
    (keepsVertices_turn (ULift.down g : C(ExtSimplex p.unop.len, Matrix.rotationGroup 3))))

/-- The turns respect operators of simplices. -/
theorem functorNerves.map_turn {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) (g : rotations.obj p) :
    functorNerves.map θ ≫ turn (rotations.map θ g) = turn g ≫ functorNerves.map θ :=
  (CalculusFunctors.nerveMap_restrict_comp _ _ (solidFramings.turn_map θ.unop (ULift.down g))
    ((keepsVertices_map _).comp (keepsVertices_turn _))).trans
      (CalculusFunctors.nerveMap_restrict_comp _ _ rfl _).symm

/-- The action of the rotations on the strings of functors. -/
instance (m : SimplexCategoryᵒᵖ) : ModObj rotations (braidedSpace.obj m) where
  smul :=
    { app p := ↾fun x => (functorNerves.turn x.1).app m x.2
      naturality p q θ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact congrArg (fun f => f.app m x.2) (functorNerves.map_turn θ x.1) }
  one_smul := NatTrans.ext <| funext fun p => by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f => f.app m x.2)
      (CalculusFunctors.nerveMap_restrict_id solidFramings.turn_one (keepsVertices_turn _))
  mul_smul := NatTrans.ext <| funext fun p => by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f => f.app m x.2) (CalculusFunctors.nerveMap_restrict_comp
      (keepsVertices_turn _) (keepsVertices_turn _)
        (solidFramings.turn_mul (ULift.down x.1.1) (ULift.down x.1.2)).symm
          (keepsVertices_turn _)).symm

/-- Operators of strings are equivariant. -/
instance {m m' : SimplexCategoryᵒᵖ} (σ : m ⟶ m') : IsModHom rotations (braidedSpace.map σ) where
  smul_hom := NatTrans.ext <| funext fun p => by
    apply ConcreteCategory.hom_ext
    intro x
    exact NatTrans.naturality_apply (functorNerves.turn x.1) σ x.2

/-- The rigid braided monoidal (∞,1)-categories are the strings without functors. -/
def brdStrings : Brd ≅ braidedSpace.obj (op ⦋0⦌) :=
  NatIso.ofComponents fun p =>
    (show {F // IsCalculusFamily F} ≃ (nerve (CalculusFunctors p.unop)) _⦋0⦌ from
      { toFun F := nerveEquiv.symm ⟨F.1, F.2⟩
        invFun s := ⟨(nerveEquiv s).obj, (nerveEquiv s).property⟩
        left_inv _ := rfl
        right_inv s := nerveEquiv.symm_apply_apply s }).toIso

/-- The rotations act on them in the same way. -/
instance : IsModHom rotations brdStrings.hom where
  smul_hom := NatTrans.ext <| funext fun p => by
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext₀ (C := CalculusFunctors p.unop) rfl

/-- The (∞,1)-category of homotopy fixed points of the rotations on rigid braided monoidal
(∞,1)-categories, as a simplicial space.  Its objects are the ribbon (∞,1)-categories, and its
arrows are the functors with the structure of a homotopy fixed point.  It is a complete Segal space
(`Supplements.isCompleteSegalSpace_fixedPointSpace`). -/
def fixedPointSpace : SimplicialObject SSet.{1} where
  obj m := homotopyFixedPoints rotations (braidedSpace.obj m)
  map σ := FusionFieldTheory.mapFixedPoints (braidedSpace.map σ)
  map_id m := by
    refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact congrArg (fun f => f.app c (x.1.app c b g)) (braidedSpace.map_id m)
  map_comp σ τ := by
    refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact congrArg (fun f => f.app c (x.1.app c b g)) (braidedSpace.map_comp σ τ)

/-- A homotopy fixed point of the rotations on `Brd`, as an object. -/
def fixedPointSpace.point (x : (homotopyFixedPoints rotations Brd) _⦋0⦌) :
    (fixedPointSpace _⦋0⦌) _⦋0⦌ :=
  (FusionFieldTheory.mapFixedPoints brdStrings.hom).app _ x

end Supplements

end
