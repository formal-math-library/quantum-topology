import Canon.Lemmas.Links.Proofs.TensorCat.VectTensoring
import Canon.Lemmas.TensorCat.Dual.VectAction

/-!
# The action of vector spaces given by a tensoring

Let `M` be a `k`-linear category with finite direct sums, `T : M × Vect → M` a functor that is right
exact and linear in each variable, and `p m : T (m, k) ≅ m` a natural isomorphism. Then `T` is an
action of the monoidal category of finite-dimensional vector spaces on `M`: the associativity is
`TensorCat.vectActionMulNat`, and `TensorCat.vectTensoringEndCoreMonoidal` is the monoidal functor
from vector spaces to the endofunctors of `M`. Every such action is isomorphic to the canonical one,
which is `Published.TensorCategory.vectLeftAction` for actions on the left and
`Published.TensorCategory.vectRightAction` for actions on the right.

## Main definitions

* `Published.Links.VectAction.copowerIso`: the isomorphism `V ⊙ m ≅ T (m, V)`.

## Main results

* `Published.Links.VectAction.actionAssocIso_left`,
  `Published.Links.VectAction.actionAssocIso_right`: it takes the associativity isomorphisms of the
  canonical actions to `TensorCat.vectActionMulNat`.
* `Published.Links.VectAction.existsUnique_isMonoidal`: the monoidal functor of the canonical right
  action is isomorphic to `TensorCat.vectTensoringEndCoreMonoidal`, by one isomorphism only.
* `Published.Links.VectAction.nonempty_unique_leftLinear`: in the same way the canonical left action
  is isomorphic to the left action given by `TensorCat.vectTensoringEndCoreMonoidal`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct TensorCat Published.TensorCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published.Links.VectAction

universe w

variable {k : Type w} [Field k] {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [HasFiniteBiproducts M] {T : M ⥤ FGModuleCat.{w} k ⥤ M} (hT : IsRightExactBilinear k T)
  (p : ∀ m : M, (T.obj m).obj (𝟙_ (FGModuleCat.{w} k)) ≅ m)

/-- The isomorphism `V ⊙ m ≅ T (m, V)` for a tensoring `T` by vector spaces: it takes `v ⊙ m` to the
morphism `m ≅ T (m, k) ⟶ T (m, V)` given by `v`. -/
def copowerIso (m : M) (V : FGModuleCat.{w} k) : copower V m ≅ (T.obj m).obj V :=
  haveI := fun m => (hT.1 m).1
  haveI := fun m => (hT.1 m).2.1
  (VectTensoring.compIso p m V).symm

/-- The isomorphism `copowerIso` on the morphism `v ⊙ m` given by a vector. -/
@[reassoc]
theorem copowerι_iso (m : M) (V : FGModuleCat.{w} k) (v : V) :
    copowerι V m v ≫ (copowerIso hT p m V).hom = (p m).inv ≫ (T.obj m).map (vectorHom V v) :=
  have := fun m => (hT.1 m).1
  have := fun m => (hT.1 m).2.1
  VectTensoring.copowerι_compIso_inv p m V v

/-- The isomorphisms `copowerIso` are natural in the vector space. -/
theorem copowerMap_iso_left (m : M) {V W : FGModuleCat.{w} k} (a : V ⟶ W) :
    copowerMap a (𝟙 m) ≫ (copowerIso hT p m W).hom =
      (copowerIso hT p m V).hom ≫ (T.obj m).map a :=
  copower_hom_ext fun v => by
    rw [copowerι_map_assoc, Category.id_comp, copowerι_iso, copowerι_iso_assoc, ← Functor.map_comp,
      vectorHom_comp]

/-- The isomorphisms `copowerIso` are determined by their naturality in the vector space and by the
case of the vector space `k`. -/
theorem eq_copowerIso (m : M) (φ : (V : FGModuleCat.{w} k) → (copower V m ⟶ (T.obj m).obj V))
    (h1 : copowerι (𝟙_ (FGModuleCat.{w} k)) m (1 : k) ≫ φ (𝟙_ (FGModuleCat.{w} k)) = (p m).inv)
    (h2 : ∀ {V W : FGModuleCat.{w} k} (a : V ⟶ W),
      copowerMap a (𝟙 m) ≫ φ W = φ V ≫ (T.obj m).map a) (V : FGModuleCat.{w} k) :
    φ V = (copowerIso hT p m V).hom :=
  copower_hom_ext fun v => by
    have h3 : copowerι V m v =
        copowerι (𝟙_ (FGModuleCat.{w} k)) m (1 : k) ≫ copowerMap (vectorHom V v) (𝟙 m) := by
      rw [copowerι_map, Category.id_comp, vectorHom_apply_one]
    rw [copowerι_iso, h3, Category.assoc, h2, reassoc_of% h1]

variable (hp : ∀ {m m' : M} (f : m ⟶ m'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p m').hom = (p m).hom ≫ f)

include hp in
/-- The isomorphisms `copowerIso` are natural in the object of `M`. -/
theorem copowerMap_iso_right {m m' : M} (f : m ⟶ m') (V : FGModuleCat.{w} k) :
    copowerMap (𝟙 V) f ≫ (copowerIso hT p m' V).hom =
      (copowerIso hT p m V).hom ≫ (T.map f).app V :=
  copower_hom_ext fun v => by
    rw [copowerι_map_assoc, copowerι_iso, copowerι_iso_assoc, (T.map f).naturality,
      ← unitIso_inv_naturality_assoc p hp]
    rfl

include hp in
omit [HasFiniteBiproducts M] in
/-- The multiplication takes the morphisms given by two vectors `v` and `w` to the morphism given by
`v ⊗ w`. -/
@[reassoc]
theorem vectorHom_mul (m : M) (V W : FGModuleCat.{w} k) (v : V) (w : W) :
    (p m).inv ≫ (T.obj m).map (vectorHom V v) ≫ (p ((T.obj m).obj V)).inv ≫
        (T.obj ((T.obj m).obj V)).map (vectorHom W w) ≫ vectActionMul hT p m V W =
      (p m).inv ≫ (T.obj m).map (vectorHom (V ⊗ W) (v ⊗ₜ[k] w)) := by
  have h : (p ((T.obj m).obj V)).inv ≫ vectActionMul hT p m V (𝟙_ (FGModuleCat.{w} k)) =
      (T.obj m).map (ρ_ V).inv := by
    rw [← cancel_mono ((T.obj m).map (ρ_ V).hom), Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact vectActionMul_right_unitality hT p hp m V
  rw [vectActionMul_naturality_right, reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp,
    vectorHom_tmul_right]

include hp in
/-- **The associativity of a tensoring, on the right.** The isomorphisms `V ⊙ m ≅ T (m, V)` take the
associativity isomorphism of the canonical right action `Published.TensorCategory.vectRightAction`
to the morphism `T (T (m, V), W) ⟶ T (m, V ⊗ W)` of `TensorCat.vectActionMulNat`. -/
theorem actionAssocIso_right (m : M) (V W : FGModuleCat.{w} k) :
    letI := vectRightAction k M
    (αᵣ m V W).inv ≫ (copowerIso hT p m (V ⊗ W)).hom =
      (copowerIso hT p m V).hom ⊵ᵣ W ≫ (copowerIso hT p _ W).hom ≫
        ((vectActionMulNat hT p m).app V).app W := by
  change (copowerAssocRight V W m).inv ≫ _ = copowerMap (𝟙 W) _ ≫ _
  refine copower_hom_ext fun w => copower_hom_ext fun v => ?_
  rw [copowerι_assocRight_inv_assoc, copowerι_iso, copowerι_map_assoc, copowerι_iso_assoc,
    copowerι_iso_assoc]
  exact (vectorHom_mul hT p hp m V W v w).symm

include hp in
/-- **The associativity of a tensoring, on the left.** The isomorphisms `V ⊙ m ≅ T (m, V)` take the
associativity isomorphism of the canonical left action `Published.TensorCategory.vectLeftAction` to
the morphism `T (T (m, W), V) ⟶ T (m, W ⊗ V)` of `TensorCat.vectActionMulNat`, followed by the
exchange of `W` and `V`. -/
theorem actionAssocIso_left (m : M) (V W : FGModuleCat.{w} k) :
    letI := vectLeftAction k M
    (αₗ V W m).inv ≫ (copowerIso hT p m (V ⊗ W)).hom =
      V ⊴ₗ (copowerIso hT p m W).hom ≫ (copowerIso hT p _ V).hom ≫
        ((vectActionMulNat hT p m).app W).app V ≫ (T.obj m).map (β_ W V).hom := by
  change (copowerAssocLeft V W m).inv ≫ _ = copowerMap (𝟙 V) _ ≫ _
  refine copower_hom_ext fun v => copower_hom_ext fun w => ?_
  rw [copowerι_assocLeft_inv_assoc, copowerι_iso, copowerι_map_assoc, copowerι_iso_assoc,
    copowerι_iso_assoc]
  refine .trans ?_ (vectorHom_mul_assoc hT p hp m W V w v _).symm
  rw [← Functor.map_comp, vectorHom_comp]
  rfl

attribute [local instance] endofunctorMonoidalCategory

/-- **The monoidal functor of a tensoring.** The functor `V ↦ V ⊙ -` from vector spaces to the
endofunctors of `M`, which is monoidal by the canonical right action
`Published.TensorCategory.vectRightAction`, is isomorphic to `V ↦ T (-, V)`, which is monoidal by
`TensorCat.vectTensoringEndCoreMonoidal`, and there is only one monoidal isomorphism. -/
theorem existsUnique_isMonoidal :
    letI := vectRightAction k M
    letI := (vectTensoringEndCoreMonoidal hT p hp).toMonoidal
    ∃! e : MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M ≅ T.flip,
      NatTrans.IsMonoidal e.hom := by
  let := vectRightAction k M
  let := (vectTensoringEndCoreMonoidal hT p hp).toMonoidal
  refine ⟨NatIso.ofComponents
    (fun V => NatIso.ofComponents (fun m => copowerIso hT p m V)
      fun f => copowerMap_iso_right hT p hp f V)
    fun a => NatTrans.ext (funext fun m => copowerMap_iso_left hT p m a), ⟨?_, fun V W => ?_⟩,
    fun e he => ?_⟩
  · ext m
    change copowerι (𝟙_ (FGModuleCat.{w} k)) m (1 : k) ≫
      (copowerIso hT p m (𝟙_ (FGModuleCat.{w} k))).hom = (p m).inv
    have := (hT.1 m).2.1
    rw [copowerι_iso, vectorHom_unit, one_smul, CategoryTheory.Functor.map_id, Category.comp_id]
  · ext m
    refine (actionAssocIso_right hT p hp m V W).trans ?_
    change copowerMap (𝟙 W) _ ≫ _ ≫ _ = ((copowerIso hT p (copower V m) W).hom ≫
      (T.map (copowerIso hT p m V).hom).app W) ≫ vectActionMul hT p m V W
    rw [← copowerMap_iso_right hT p hp, Category.assoc]
    rfl
  · ext V m
    exact eq_copowerIso hT p m (fun V => (e.hom.app V).app m)
      (congrArg (fun t => t.app m) he.unit)
      (fun a => congrArg (fun t => t.app m) (e.hom.naturality a)) V

/-- The canonical left action of vector spaces is linear. -/
theorem isLinear_vectLeftAction :
    letI := vectLeftAction k M
    IsLinearLeftAction k (FGModuleCat.{w} k) M :=
  let := vectLeftAction k M
  { add_actionHomLeft := fun a b X => copowerMap_add_left a b (𝟙 X)
    smul_actionHomLeft := fun c _ _ a X => copowerMap_smul_left c a (𝟙 X)
    actionHomRight_add := fun V _ _ f g => copowerMap_add_right (𝟙 V) f g
    actionHomRight_smul := fun c V _ _ f => copowerMap_smul_right c (𝟙 V) f }

omit [HasFiniteBiproducts M] in
/-- The left action of vector spaces given by a tensoring is linear. -/
theorem isLinear_vectLeftActionOfTensoring :
    letI := vectLeftActionOfTensoring hT p hp
    IsLinearLeftAction k (FGModuleCat.{w} k) M :=
  let := vectLeftActionOfTensoring hT p hp
  { add_actionHomLeft := fun _ _ X => (hT.1 X).1.map_add
    smul_actionHomLeft := fun c _ _ a X => (hT.1 X).2.1.map_smul a c
    actionHomRight_add := fun V _ _ _ _ => (hT.2 V).1.map_add
    actionHomRight_smul := fun c V _ _ f => (hT.2 V).2.1.map_smul f c }

/-- **The left action of a tensoring.** The identity of `M` is in exactly one way an isomorphism of
module categories from the canonical left action `Published.TensorCategory.vectLeftAction` to the
left action by `T`, which is given by the monoidal functor
`TensorCat.vectTensoringEndCoreMonoidal`. -/
theorem nonempty_unique_leftLinear :
    Nonempty (Unique (@Functor.LeftLinear M M _ _ (𝟭 M) (FGModuleCat.{w} k) _ _
      (vectLeftAction k M) (vectLeftActionOfTensoring hT p hp))) :=
  @TensorCategory.nonempty_unique_leftLinear k _ M _ _ _ (vectLeftAction k M)
    isLinear_vectLeftAction M _ _ _ (𝟭 M) _ _ (vectLeftActionOfTensoring hT p hp)
    (isLinear_vectLeftActionOfTensoring hT p hp)

end Published.Links.VectAction
