/-
Right module categories as bimodule categories over finite-dimensional vector spaces: two
descriptions of the middle associators.
-/
import Canon.Lemmas.Links.TensorCategory.VectActionExact
import Canon.Lemmas.Links.TensorCategory.VectModule
import Canon.Lemmas.TensorCat.Dual.VectBimodule
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Published.TensorCategory.VectBimodule
import Canon.TensorCat.BimoduleFunctor

/-!
# Right module categories as bimodule categories over vector spaces

Let `M` be a `k`-linear right module category over `A`, where the objects of `A` act by right exact
linear functors. The category `Vect` of finite-dimensional vector spaces acts on `M` from the left,
and the two actions commute. For the canonical action of `Vect`, the middle associators are given by
the universal property of `V ⊙ X`. For any action of `Vect` that is linear and right exact in each
variable, they are the only isomorphisms natural in the vector space that are given at `k` by the
unit isomorphisms. The first description is a case of the second.

## Main results

* `Published.Links.VectBimodule.toStructure_vectBimoduleCategoryLeft`: for the canonical action of
  `Vect`, the two descriptions give the same bimodule category.
* `Published.Links.VectBimodule.fromCanonical`: for every other action of `Vect`, the bimodule
  category is equivalent to the canonical one.
-/

noncomputable section

namespace Published.Links.VectBimodule

open CategoryTheory Limits MonoidalCategory TensorCat Published.TensorCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A bimodule category, as one structure together with its two actions. -/
def toStructure {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] (B : BimoduleCategory C D M) : BimoduleStructure C D M where
  middle := B.middleAssocIso
  middle_hom_naturality := B.middleAssocIso_hom_naturality
  pentagon_left := B.pentagon_left
  pentagon_right := B.pentagon_right

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]

section Canonical

open MonoidalRightAction

variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [HasFiniteBiproducts M]
  [MonoidalRightAction A M] [∀ a : A, (actionRight M a).Additive]
  [∀ a : A, (actionRight M a).Linear k] [∀ a : A, PreservesFiniteColimits (actionRight M a)]

omit [HasFiniteBiproducts M] in
/-- The functors `- ⊙ᵣ a` are right exact and linear. -/
theorem isRightExactLinear_actionRight (a : A) :
    IsRightExactLinear k ((MonoidalRightAction.curriedAction A M).obj a) :=
  ⟨inferInstanceAs (actionRight M a).Additive, inferInstanceAs ((actionRight M a).Linear k),
    inferInstanceAs (PreservesFiniteColimits (actionRight M a))⟩

omit [MonoidalRightAction A M] [∀ a : A, (actionRight M a).Additive]
  [∀ a : A, (actionRight M a).Linear k] [∀ a : A, PreservesFiniteColimits (actionRight M a)] in
/-- The inclusion `v ⊙ X` comes from the morphism `k ⟶ V` that takes `1` to `v`. -/
theorem unit_inv_comp_vectorHom (V : FGModuleCat.{w} k) (X : M) (v : V) :
    letI := vectLeftAction k M
    (λₗ[FGModuleCat.{w} k] X).inv ≫ vectorHom V v ⊵ₗ X = copowerι V X v :=
  (copowerι_map (vectorHom V v) (𝟙 X) (1 : k)).trans ((Category.id_comp _).trans
    (congrArg (copowerι V X) (vectorHom_apply_one v)))

/-- For the canonical action of `Vect`, the two middle associators agree. -/
theorem vectMiddleLeft_eq (V : FGModuleCat.{w} k) (X : M) (a : A) :
    letI := vectLeftAction k M
    vectMiddleLeft (isRightExactBilinear_vectLeftAction k M) isRightExactLinear_actionRight V X a =
      copowerMiddle V X a := by
  let := vectLeftAction k M
  refine Iso.ext (map_copower_hom_ext (actionRight M a) fun v => ?_)
  refine Eq.trans ?_ (copowerι_middle_hom V X a v).symm
  show copowerι V X v ⊵ᵣ a ≫ _ = _
  rw [← unit_inv_comp_vectorHom, ← unit_inv_comp_vectorHom, comp_actionHomLeft, Category.assoc,
    vectMiddleLeft_naturality, vectMiddleLeft_unit, Category.assoc, inv_hom_actionHomLeft_assoc]

/-- For the canonical action of finite-dimensional vector spaces, the bimodule category
`TensorCat.vectBimoduleCategoryLeft` is `Published.TensorCategory.vectBimodule`. -/
theorem toStructure_vectBimoduleCategoryLeft :
    letI := vectLeftAction k M
    toStructure (vectBimoduleCategoryLeft (isRightExactBilinear_vectLeftAction k M)
      isRightExactLinear_actionRight) = vectBimodule k A M := by
  simp only [toStructure, vectBimodule]
  congr
  funext V X a
  exact vectMiddleLeft_eq V X a

end Canonical

section Functor

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction A N]

omit [MonoidalRightAction A M] in
/-- An action that is right exact and linear in each variable is linear in each variable. -/
theorem isLinearLeftAction
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M)) :
    IsLinearLeftAction k (FGModuleCat.{w} k) M where
  add_actionHomLeft _ _ m := (h.2 m).1.map_add
  smul_actionHomLeft c _ _ f m := (h.2 m).2.1.map_smul f c
  actionHomRight_add V _ _ _ _ := (h.1 V).1.map_add
  actionHomRight_smul c V _ _ f := (h.1 V).2.1.map_smul f c

variable
  (hlM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
  (hrM : ∀ a : A, IsRightExactLinear k ((MonoidalRightAction.curriedAction A M).obj a))
  (hlN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
  (hrN : ∀ a : A, IsRightExactLinear k ((MonoidalRightAction.curriedAction A N).obj a))

/-- A right exact linear functor that commutes with the two actions commutes with the middle
associators. -/
theorem middle_comp (F : M ⥤ N) (hF : IsRightExactLinear k F) [F.LeftLinear (FGModuleCat.{w} k)]
    [F.RightLinear A] (V : FGModuleCat.{w} k) (X : M) (a : A) :
    F.map (vectMiddleLeft hlM hrM V X a).hom ≫ δₗ F V (X ⊙ᵣ a) ≫ V ⊴ₗ δᵣ F X a =
      δᵣ F (V ⊙ₗ X) a ≫ δₗ F V X ⊵ᵣ a ≫ (vectMiddleLeft hlN hrN V (F.obj X) a).hom := by
  refine FiniteModules.eq_of_naturality_of_unit (G := vectThenActRight (k := k) X a ⋙ F)
    (G' := actRightThenVect (F.obj X) a) (((hlM.2 X).comp (hrM a)).comp hF)
    (a := fun V => F.map (vectMiddleLeft hlM hrM V X a).hom ≫ δₗ F V (X ⊙ᵣ a) ≫ V ⊴ₗ δᵣ F X a)
    (b := fun V => δᵣ F (V ⊙ₗ X) a ≫ δₗ F V X ⊵ᵣ a ≫
      (vectMiddleLeft hlN hrN V (F.obj X) a).hom) (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change F.map ((g ⊵ₗ X) ⊵ᵣ a) ≫ F.map (vectMiddleLeft hlM hrM V' X a).hom ≫
        δₗ F V' (X ⊙ᵣ a) ≫ V' ⊴ₗ δᵣ F X a =
      (F.map (vectMiddleLeft hlM hrM V X a).hom ≫ δₗ F V (X ⊙ᵣ a) ≫ V ⊴ₗ δᵣ F X a) ≫
        g ⊵ₗ (F.obj X ⊙ᵣ a)
    rw [← F.map_comp_assoc, vectMiddleLeft_naturality, F.map_comp_assoc, δₗ_naturality_left_assoc,
      ← MonoidalLeftAction.action_exchange, Category.assoc, Category.assoc]
  · change F.map ((g ⊵ₗ X) ⊵ᵣ a) ≫ δᵣ F (V' ⊙ₗ X) a ≫ δₗ F V' X ⊵ᵣ a ≫
        (vectMiddleLeft hlN hrN V' (F.obj X) a).hom =
      (δᵣ F (V ⊙ₗ X) a ≫ δₗ F V X ⊵ᵣ a ≫ (vectMiddleLeft hlN hrN V (F.obj X) a).hom) ≫
        g ⊵ₗ (F.obj X ⊙ᵣ a)
    rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      δₗ_naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc, vectMiddleLeft_naturality,
      Category.assoc, Category.assoc]
  · change F.map (vectMiddleLeft hlM hrM (𝟙_ (FGModuleCat.{w} k)) X a).hom ≫
        δₗ F (𝟙_ (FGModuleCat.{w} k)) (X ⊙ᵣ a) ≫ 𝟙_ (FGModuleCat.{w} k) ⊴ₗ δᵣ F X a =
      δᵣ F (𝟙_ (FGModuleCat.{w} k) ⊙ₗ X) a ≫ δₗ F (𝟙_ (FGModuleCat.{w} k)) X ⊵ᵣ a ≫
        (vectMiddleLeft hlN hrN (𝟙_ (FGModuleCat.{w} k)) (F.obj X) a).hom
    rw [vectMiddleLeft_unit, vectMiddleLeft_unit, F.map_comp_assoc, ← δₗ_unitality_inv_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, δₗ_unitality_hom, ← δᵣ_naturality_left_assoc,
      MonoidalLeftAction.actionUnitIso_inv_naturality]

/-- A right exact linear functor that commutes with the right actions of `A` is a functor of
bimodule categories from `Vect` to `A`. -/
def bimoduleFunctor (F : M ⥤ N) (hF : IsRightExactLinear k F) [F.RightLinear A] :
    letI := vectBimoduleCategoryLeft hlM hrM
    letI := vectBimoduleCategoryLeft hlN hrN
    BimoduleFunctor k (FGModuleCat.{w} k) A M N :=
  letI := isLinearLeftAction hlM
  letI := isLinearLeftAction hlN
  letI := vectBimoduleCategoryLeft hlM hrM
  letI := vectBimoduleCategoryLeft hlN hrN
  haveI := hF.1
  haveI := hF.2.1
  letI := vectLeftLinear (k := k) F
  { toFunctor := F
    isRightExactLinear := hF
    middle := middle_comp hlM hrM hlN hrN F hF }

/-- Let `Vect` act on `M` from the left, right exactly and linearly in each variable. The identity
functor of `M` is a functor of bimodule categories, from the one with the canonical action of `Vect`
to the one with the given action. -/
def fromCanonical [HasFiniteBiproducts M] :
    @BimoduleFunctor k _ (FGModuleCat.{w} k) A _ _ _ _ M M _ _ _ (vectLeftAction k M) _
      (@vectBimoduleCategoryLeft k _ A _ _ M _ _ _ (vectLeftAction k M) _
        (isRightExactBilinear_vectLeftAction k M) hrM) _ _ _ _ _
      (vectBimoduleCategoryLeft hlM hrM) :=
  @bimoduleFunctor k _ A _ _ M _ _ _ (vectLeftAction k M) _ M _ _ _ _ _
    (isRightExactBilinear_vectLeftAction k M) hrM hlM hrM (𝟭 M)
    ⟨inferInstance, inferInstance, inferInstance⟩ rightLinearId

end Functor

end Published.Links.VectBimodule
