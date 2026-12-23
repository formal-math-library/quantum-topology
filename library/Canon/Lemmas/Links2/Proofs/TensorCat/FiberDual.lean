import Canon.Lemmas.TensorCat.FiberDual
import Canon.Published2.GradedVect.FiberDual

/-!
# Graded vector spaces and the dual category of the representations of a group

The proofs and the official definition describe the representations of a group `G` as acting on
vector spaces in the same way, and both assign to a graded vector space `V` a module endofunctor of
vector spaces.  In the proofs this is a direct sum of copies of the identity functor, one for each
vector of the basis of `V`; officially it is the tensor product with `V`.

* `Published2.Links.TensorCat.fiberAction_eq`: the two module categories are equal.
* `Published2.Links.TensorCat.nonempty_fiberDual_iso`: the two functors from graded vector spaces to
  the dual category are isomorphic.
-/

namespace Published2.Links.TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite _root_.TensorCat

open scoped TensorProduct

universe u

section Transport

variable {k C M J : Type*} [Semiring k] [Category C] [MonoidalCategory C] [Category M]
  [Preadditive M] [Linear k M] [Category J]

private theorem nonempty_iso_of_eq {A B : MonoidalLeftAction C M} (h : A = B)
    (D : J ⥤ (@ModuleEnd k _ C _ _ M _ _ _ A)ᴹᵒᵖ) (D' : J ⥤ (@ModuleEnd k _ C _ _ M _ _ _ B)ᴹᵒᵖ)
    (e : ∀ V, @ModuleEnd.toFunctor k _ C _ _ M _ _ _ A (D.obj V).unmop ≅
      @ModuleEnd.toFunctor k _ C _ _ M _ _ _ B (D'.obj V).unmop)
    (he : ∀ {V W} (f : V ⟶ W),
      @ModuleEnd.natTrans k _ C _ _ M _ _ _ A _ _ (D.map f).unmop ≫ (e W).hom =
        (e V).hom ≫ @ModuleEnd.natTrans k _ C _ _ M _ _ _ B _ _ (D'.map f).unmop)
    (hμ : ∀ V c m, A.actionHomRight c ((e V).hom.app m) ≫
        eqToHom (congrArg (fun A : MonoidalLeftAction C M => A.actionObj c _) h) ≫
          (@ModuleEnd.leftLinear k _ C _ _ M _ _ _ B (D'.obj V).unmop).μₗ c m =
      (@ModuleEnd.leftLinear k _ C _ _ M _ _ _ A (D.obj V).unmop).μₗ c m ≫ (e V).hom.app _ ≫
        (@ModuleEnd.toFunctor k _ C _ _ M _ _ _ B (D'.obj V).unmop).map
          (eqToHom (congrArg (fun A : MonoidalLeftAction C M => A.actionObj c m) h))) :
    Nonempty (D' ≅ h ▸ D) := by
  subst h
  refine ⟨(NatIso.ofComponents (fun V => (ModuleEnd.isoMk (e V) fun c m => ?_).mop) fun f =>
    Quiver.Hom.unmop_inj (ModuleEnd.natTrans_injective _ _ (he f))).symm⟩
  have h := hμ V c m
  simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at h
  change _ ≫ Functor.LaxLeftLinear.μₗ _ _ _ = Functor.LaxLeftLinear.μₗ _ _ _ ≫ _ at h
  rw [← cancel_epi (Functor.LaxLeftLinear.μₗ (D.obj V).unmop.toFunctor c m), ← reassoc_of% h]
  simp

end Transport

variable {k : Type u} [Field k] {G : Type u} [Group G] {ι κ : Type} [Fintype ι] [Fintype κ]

attribute [local instance] Abelian.hasFiniteBiproducts

private def piBicone [DecidableEq ι] (m : FGModuleCat.{u} k) : Bicone fun _ : ι => m where
  pt := FGModuleCat.of k (ι → m)
  π i := FGModuleCat.ofHom (LinearMap.proj i)
  ι i := FGModuleCat.ofHom (LinearMap.single k (fun _ => m) i)
  ι_π i j := by
    split_ifs with h
    · subst h
      exact FGModuleCat.hom_ext (LinearMap.ext fun v => Pi.single_eq_same (M := fun _ => m) i v)
    · exact FGModuleCat.hom_ext
        (LinearMap.ext fun v => Pi.single_eq_of_ne (M := fun _ => m) (Ne.symm h) v)

/-- The direct sum of copies of `m` is the space of families of vectors of `m`. -/
private noncomputable def copowerIso (m : FGModuleCat.{u} k) :
    (copower (FGModuleCat.{u} k) ι).obj m ≅ FGModuleCat.of k (ι → m) := by
  classical
  exact (biproduct.uniqueUpToIso _ (isBilimitOfTotal (piBicone m) (FGModuleCat.hom_ext
    (LinearMap.ext fun v => by
      rw [fgModuleCat_sum_hom_apply]
      exact Finset.univ_sum_single v)))).symm

private theorem copowerIso_apply (m : FGModuleCat.{u} k) (v : (copower (FGModuleCat.{u} k) ι).obj m)
    (i : ι) : ((copowerIso m).hom.hom.hom v : ι → m) i = (copowerProj i m).hom.hom v := by
  classical
  exact congrArg (fun f => f.hom.hom v)
    ((Iso.eq_inv_comp (copowerIso m)).1 (biproduct.lift_π (piBicone m).π i).symm)

private theorem copowerMatrix_comp (A : Matrix ι κ k) (m : FGModuleCat.{u} k) :
    (copowerMatrix A).app m ≫ (copowerIso m).hom =
      (copowerIso m).hom ≫ FGModuleCat.ofHom (VecG.matAct m A) := by
  classical
  refine FGModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
  have h : (copowerMatrix A).app m ≫ copowerProj j m = ∑ i, A i j • copowerProj i m := by
    refine copower_hom_ext fun i => ?_
    rw [copowerIncl_matrix_proj, Preadditive.comp_sum]
    simp [copowerIncl_proj]
  refine (copowerIso_apply _ _ j).trans ((congrArg (fun g => g.hom.hom v) h).trans ?_)
  rw [fgModuleCat_sum_hom_apply]
  refine .trans ?_ (VecG.matAct_apply _ _ _).symm
  exact Finset.sum_congr rfl fun i _ => congrArg (A i j • ·) (copowerIso_apply _ v i).symm

private theorem copowerIso_gradedHom (d : ι → G) (X : FDRep k G) (m : FGModuleCat.{u} k) (x : X.V)
    (w : (copower (FGModuleCat.{u} k) ι).obj m) (i : ι) :
    ((copowerIso (X.V ⊗ m)).hom.hom.hom ((gradedHom d X m).hom.hom (x ⊗ₜ[k] w)) :
      ι → (X.V ⊗ m : FGModuleCat.{u} k)) i =
        X.ρ (d i) x ⊗ₜ[k] ((copowerIso m).hom.hom.hom w : ι → m) i := by
  refine (copowerIso_apply _ _ i).trans
    ((congrArg (fun g => g.hom.hom (x ⊗ₜ[k] w)) (gradedHom_proj d X m i)).trans ?_)
  rw [copowerIso_apply]
  rfl

variable (k G)

/-- **The fibre action.**  The action `TensorCat.fiberAction` of the representations of a group on
vector spaces, which the proofs use, is the official one, `fiberAction`. -/
theorem fiberAction_eq :
    _root_.TensorCat.fiberAction (FGModuleCat.{u} k) G = Published2.fiberAction k G := by
  have ha : (Published2.fiberAction k G).actionAssocIso =
      fun (X Y : FDRep k G) (m : FGModuleCat.{u} k) => α_ X.V Y.V m := by
    funext X Y m
    ext : 1
    change 𝟙 (X.V ⊗ Y.V) ▷ m ≫ (α_ X.V Y.V m).hom = _
    simp
  have hu : (Published2.fiberAction k G).actionUnitIso = fun m : FGModuleCat.{u} k => λ_ m := by
    funext m
    ext : 1
    change 𝟙 (𝟙_ (FGModuleCat.{u} k)) ▷ m ≫ (λ_ m).hom = _
    simp
  have h : (_root_.TensorCat.fiberAction (FGModuleCat.{u} k) G).toMonoidalLeftActionStruct =
      (Published2.fiberAction k G).toMonoidalLeftActionStruct := by
    change _ = { (Published2.fiberAction k G).toMonoidalLeftActionStruct with
      actionAssocIso := (Published2.fiberAction k G).actionAssocIso
      actionUnitIso := (Published2.fiberAction k G).actionUnitIso }
    rw [ha, hu]
    rfl
  generalize _root_.TensorCat.fiberAction (FGModuleCat.{u} k) G = A at h
  generalize Published2.fiberAction k G = B at h
  cases A
  cases B
  cases h
  rfl

/-- **The functor to the dual category.**  The functor `TensorCat.fiberDualFunctor` of the proofs,
from graded vector spaces to the dual category of the representations of `G`, is isomorphic to the
official functor `GradedVect.fiberDual`.  Here the dual categories for the two equal actions of the
representations on vector spaces are identified. -/
theorem nonempty_fiberDual_iso :
    Nonempty (GradedVect.fiberDual k G ≅ fiberAction_eq k G ▸ fiberDualFunctor k G) := by
  refine nonempty_iso_of_eq (fiberAction_eq k G) (fiberDualFunctor k G) (GradedVect.fiberDual k G)
    (fun V => NatIso.ofComponents copowerIso fun f =>
      FGModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_))
    (fun f => NatTrans.ext (funext (copowerMatrix_comp (VecG.mat f))))
    fun V X m => FGModuleCat.hom_ext (TensorProduct.ext' fun x w => funext fun i =>
      (copowerIso_gradedHom V.1.deg X m x w i).symm)
  exact (copowerIso_apply _ _ i).trans ((congrArg (fun g => g.hom.hom v)
    (copower_map_proj i f)).trans (congrArg f.hom.hom (copowerIso_apply _ v i)).symm)

end Published2.Links.TensorCat
