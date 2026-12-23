import Canon.AlgebraicTopology.SimplicialSet.Cone
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Ordinal sums read backwards

Reading a map of finite ordinals backwards turns the ordinal sum of two maps into their sum in the
other order.  So the simplices of a simplicial set on an ordinal sum `a + b` are the simplices of
its opposite on `b + a`.

## Main definitions and results

* `Published2.OrdinalSum.revHom`: a map of finite ordinals read backwards.
* `Published2.OrdinalSum.reverse`: the simplices of the opposite on an ordinal sum.
* `Published2.OrdinalSum.map_reverse`: they restrict to sub-sums in the same way.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite AugmentedSimplexCategory SSet

namespace Published2.OrdinalSum

/-- A map of finite ordinals read backwards. -/
def revHom {a b : AugmentedSimplexCategory} (f : a ⟶ b) : a ⟶ b :=
  match a, b, f with
  | WithInitial.of _, WithInitial.of _, f => SimplexCategory.rev.map f
  | WithInitial.star, _, f => f

/-- The identity read backwards. -/
theorem revHom_id (a : AugmentedSimplexCategory) : revHom (𝟙 a) = 𝟙 a := by
  cases a with
  | star => rfl
  | of n => exact SimplexCategory.rev.map_id n

/-- Reading backwards respects composition. -/
theorem revHom_comp {a b c : AugmentedSimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    revHom (f ≫ g) = revHom f ≫ revHom g := by
  cases a with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of l =>
    cases b with
    | star => exact f.elim
    | of m =>
      cases c with
      | star => exact g.elim
      | of n => exact SimplexCategory.rev.map_comp f g

/-- Reading backwards twice gives the map back. -/
theorem revHom_revHom {a b : AugmentedSimplexCategory} (f : a ⟶ b) : revHom (revHom f) = f := by
  cases a with
  | star => rfl
  | of m =>
    cases b with
    | star => exact f.elim
    | of n => exact SimplexCategory.rev_map_rev_map f

/-- The two ordinal sums of two finite ordinals are the same. -/
def swap (a b : AugmentedSimplexCategory) : b ⊗ a ⟶ a ⊗ b :=
  match a, b with
  | WithInitial.of m, WithInitial.of n =>
    (SimplexCategory.mkHom ⟨Fin.cast (by simp [add_comm]), fun _ _ h ↦ h⟩ :
      tensorObjOf n m ⟶ tensorObjOf m n)
  | WithInitial.of m, WithInitial.star => 𝟙 (WithInitial.of m)
  | WithInitial.star, WithInitial.of n => 𝟙 (WithInitial.of n)
  | WithInitial.star, WithInitial.star => 𝟙 WithInitial.star

/-- The two identifications are inverse. -/
theorem swap_swap (a b : AugmentedSimplexCategory) : swap a b ≫ swap b a = 𝟙 (b ⊗ a) := by
  cases a <;> cases b <;> rfl

/-- The inclusion of the first part of a sum, read backwards, is that of the second part. -/
theorem revHom_inl_swap (a b : AugmentedSimplexCategory) :
    revHom (inl b a) ≫ swap a b = inr a b := by
  cases b with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of n =>
    cases a with
    | star =>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.rev_rev i))
    | of m =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
      refine Eq.trans ?_ (congrArg Fin.val (inr'_eval m n i)).symm
      change (Fin.rev ((inl' n m).toOrderHom i.rev)).val = m.len + 1 + i.val
      rw [inl'_eval, Fin.val_rev]
      simp
      omega

/-- The inclusion of the second part of a sum, read backwards, is that of the first part. -/
theorem revHom_inr_swap (a b : AugmentedSimplexCategory) :
    revHom (inr b a) ≫ swap a b = inl a b := by
  cases a with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of m =>
    cases b with
    | star =>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.rev_rev i))
    | of n =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
      refine Eq.trans ?_ (congrArg Fin.val (inl'_eval m n i)).symm
      change (Fin.rev ((inr' n m).toOrderHom i.rev)).val = i.val
      rw [inr'_eval, Fin.val_rev]
      simp
      omega

/-- An ordinal sum of maps, read backwards, is the sum in the other order. -/
theorem revHom_tensorHom_swap {a a' b b' : AugmentedSimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    revHom (g ⊗ₘ f) ≫ swap a b = swap a' b' ≫ (revHom f ⊗ₘ revHom g) := by
  refine (revHom_revHom _).symm.trans ((congrArg revHom
    (tensorObj_hom_ext _ _ ?_ ?_)).trans (revHom_revHom _))
  · refine (revHom_revHom _).symm.trans ((congrArg revHom ?_).trans (revHom_revHom _))
    simp only [revHom_comp, revHom_revHom, reassoc_of% revHom_inl_swap, inr_comp_tensorHom]
    rw [← Category.assoc, ← revHom_comp, inl_comp_tensorHom, revHom_comp, Category.assoc,
      revHom_inl_swap]
  · refine (revHom_revHom _).symm.trans ((congrArg revHom ?_).trans (revHom_revHom _))
    simp only [revHom_comp, revHom_revHom, reassoc_of% revHom_inr_swap, inl_comp_tensorHom]
    rw [← Category.assoc, ← revHom_comp, inr_comp_tensorHom, revHom_comp, Category.assoc,
      revHom_inr_swap]

/-- The simplices of the opposite of `X` are those of `X`, in dimension `-1` too. -/
noncomputable def augOp (X : SSet.{u}) (b : AugmentedSimplexCategory) :
    X.trivAugmentationPresheaf.obj (op b) ≃ X.op.trivAugmentationPresheaf.obj (op b) :=
  match b with
  | WithInitial.of _ => SSet.opObjEquiv.symm
  | WithInitial.star => Equiv.refl _

/-- They restrict along a map as those of `X` along the map read backwards. -/
theorem map_augOp (X : SSet.{u}) {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    (z : X.trivAugmentationPresheaf.obj (op b)) :
    X.op.trivAugmentationPresheaf.map f.op (augOp X b z) =
      augOp X a (X.trivAugmentationPresheaf.map (revHom f).op z) := by
  cases a with
  | star => exact Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  | of m =>
    cases b with
    | star => exact f.elim
    | of n => rfl

/-- A map of simplicial sets acts on the opposites by the same map on simplices. -/
theorem augOp_naturality {X Y : SSet.{u}} (p : X ⟶ Y) {b : AugmentedSimplexCategory}
    (z : X.trivAugmentationPresheaf.obj (op b)) :
    augOp Y b ((trivAugmentationPresheafMap p).app (op b) z) =
      (trivAugmentationPresheafMap (SSet.opFunctor.map p)).app (op b) (augOp X b z) := by
  cases b with
  | star => rfl
  | of n => rfl

/-- The simplices of `X` on an ordinal sum are the simplices of the opposite of `X` on the sum in
the other order. -/
noncomputable def reverse (X : SSet.{u}) (a b : AugmentedSimplexCategory) :
    X.trivAugmentationPresheaf.obj (op (a ⊗ b)) ≃
      X.op.trivAugmentationPresheaf.obj (op (b ⊗ a)) where
  toFun z := augOp X (b ⊗ a) (X.trivAugmentationPresheaf.map (swap a b).op z)
  invFun w := X.trivAugmentationPresheaf.map (swap b a).op ((augOp X (b ⊗ a)).symm w)
  left_inv z := by
    dsimp only
    rw [Equiv.symm_apply_apply, ← Functor.map_comp_apply, ← op_comp, swap_swap, op_id,
      Functor.map_id_apply]
  right_inv w := by
    dsimp only
    rw [← Functor.map_comp_apply, ← op_comp, swap_swap, op_id, Functor.map_id_apply,
      Equiv.apply_symm_apply]

/-- A simplex on a sum, read backwards, restricts along the sum of two maps read backwards. -/
theorem map_reverse (X : SSet.{u}) {a a' b b' : AugmentedSimplexCategory} (f : a' ⟶ a)
    (g : b' ⟶ b) (z : X.trivAugmentationPresheaf.obj (op (a ⊗ b))) :
    X.op.trivAugmentationPresheaf.map (g ⊗ₘ f).op (reverse X a b z) =
      reverse X a' b' (X.trivAugmentationPresheaf.map (revHom f ⊗ₘ revHom g).op z) := by
  refine (map_augOp X _ _).trans (congrArg (augOp X (b' ⊗ a')) ?_)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    revHom_tensorHom_swap]

/-- The second part of a simplex read backwards is the first part of the simplex. -/
theorem map_inr_reverse (X : SSet.{u}) {a b : AugmentedSimplexCategory}
    (z : X.trivAugmentationPresheaf.obj (op (a ⊗ b))) :
    X.op.trivAugmentationPresheaf.map (inr b a).op (reverse X a b z) =
      augOp X a (X.trivAugmentationPresheaf.map (inl a b).op z) := by
  refine (map_augOp X _ _).trans (congrArg (augOp X a) ?_)
  rw [← Functor.map_comp_apply, ← op_comp, revHom_inr_swap]

/-- The first part of a simplex read backwards is the second part of the simplex. -/
theorem map_inl_reverse (X : SSet.{u}) {a b : AugmentedSimplexCategory}
    (z : X.trivAugmentationPresheaf.obj (op (a ⊗ b))) :
    X.op.trivAugmentationPresheaf.map (inl b a).op (reverse X a b z) =
      augOp X b (X.trivAugmentationPresheaf.map (inr a b).op z) := by
  refine (map_augOp X _ _).trans (congrArg (augOp X b) ?_)
  rw [← Functor.map_comp_apply, ← op_comp, revHom_inl_swap]

/-- The first part of a simplex read forwards is the second part of the simplex. -/
theorem augOp_map_inl_reverse_symm (X : SSet.{u}) {a b : AugmentedSimplexCategory}
    (w : X.op.trivAugmentationPresheaf.obj (op (b ⊗ a))) :
    augOp X a (X.trivAugmentationPresheaf.map (inl a b).op ((reverse X a b).symm w)) =
      X.op.trivAugmentationPresheaf.map (inr b a).op w := by
  rw [← map_inr_reverse, Equiv.apply_symm_apply]

/-- Restriction in the second part of a simplex read backwards. -/
theorem map_whiskerLeft_reverse (X : SSet.{u}) {a a' : AugmentedSimplexCategory} (f : a' ⟶ a)
    (b : AugmentedSimplexCategory) (z : X.trivAugmentationPresheaf.obj (op (a ⊗ b))) :
    X.op.trivAugmentationPresheaf.map (b ◁ f).op (reverse X a b z) =
      reverse X a' b (X.trivAugmentationPresheaf.map (revHom f ▷ b).op z) := by
  rw [← id_tensorHom, ← tensorHom_id, map_reverse, revHom_id]

/-- Restriction in the first part of a simplex read forwards. -/
theorem map_whiskerLeft_reverse_symm (X : SSet.{u}) {a a' : AugmentedSimplexCategory} (f : a' ⟶ a)
    (b : AugmentedSimplexCategory) (w : X.op.trivAugmentationPresheaf.obj (op (b ⊗ a))) :
    X.trivAugmentationPresheaf.map (f ▷ b).op ((reverse X a b).symm w) =
      (reverse X a' b).symm (X.op.trivAugmentationPresheaf.map (b ◁ revHom f).op w) := by
  have h := map_whiskerLeft_reverse X (revHom f) b ((reverse X a b).symm w)
  rw [Equiv.apply_symm_apply, revHom_revHom] at h
  rw [h, Equiv.symm_apply_apply]

/-- Restriction in the first part of a simplex read backwards. -/
theorem map_whiskerRight_reverse (X : SSet.{u}) (a : AugmentedSimplexCategory)
    {b b' : AugmentedSimplexCategory} (g : b' ⟶ b)
    (z : X.trivAugmentationPresheaf.obj (op (a ⊗ b))) :
    X.op.trivAugmentationPresheaf.map (g ▷ a).op (reverse X a b z) =
      reverse X a b' (X.trivAugmentationPresheaf.map (a ◁ revHom g).op z) := by
  rw [← id_tensorHom, ← tensorHom_id, map_reverse, revHom_id]

variable {L L' C : SSet.{u}} {p : L ⟶ C} {q : L' ⟶ C.op}

/-- The simplices of an opposite `L'` of `L` are those of `L`. -/
noncomputable def ofOp (e : L' ≅ L.op) (b : AugmentedSimplexCategoryᵒᵖ) :
    L'.trivAugmentationPresheaf.obj b ≃ L.trivAugmentationPresheaf.obj b :=
  (((SimplicialObject.trivAugmentation _ ⋙ equivAugmentedSimplicialObject.inverse).mapIso
    e).app b).toEquiv.trans (augOp L b.unop).symm

/-- They restrict along a map as those of `L` along the map read backwards. -/
theorem ofOp_map (e : L' ≅ L.op) {b c : AugmentedSimplexCategoryᵒᵖ} (f : b ⟶ c)
    (σ : L'.trivAugmentationPresheaf.obj b) :
    ofOp e c (L'.trivAugmentationPresheaf.map f σ) =
      L.trivAugmentationPresheaf.map (revHom f.unop).op (ofOp e b σ) := by
  refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (map_augOp L f.unop _))
  rw [ofOp, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact NatTrans.naturality_apply (trivAugmentationPresheafMap e.hom) f σ

/-- The simplices of `L` restrict as those of its opposite along the map read backwards. -/
theorem ofOp_symm_map (e : L' ≅ L.op) {b c : AugmentedSimplexCategoryᵒᵖ} (f : b ⟶ c)
    (σ : L.trivAugmentationPresheaf.obj b) :
    (ofOp e c).symm (L.trivAugmentationPresheaf.map f σ) =
      L'.trivAugmentationPresheaf.map (revHom f.unop).op ((ofOp e b).symm σ) := by
  rw [Equiv.symm_apply_eq, ofOp_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op, revHom_revHom,
    Quiver.Hom.op_unop]

/-- A diagram `p` and an opposite `q` of it agree on simplices. -/
theorem augOp_ofOp (e : L' ≅ L.op) (h : e.hom ≫ SSet.opFunctor.map p = q)
    (b : AugmentedSimplexCategoryᵒᵖ) (σ : L'.trivAugmentationPresheaf.obj b) :
    augOp C b.unop ((trivAugmentationPresheafMap p).app b (ofOp e b σ)) =
      (trivAugmentationPresheafMap q).app b σ := by
  rw [← h]
  refine (augOp_naturality p _).trans ?_
  rw [ofOp, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((SimplicialObject.trivAugmentation _ ⋙
    equivAugmentedSimplicialObject.inverse).map_comp e.hom _) b) σ).symm

end Published2.OrdinalSum
