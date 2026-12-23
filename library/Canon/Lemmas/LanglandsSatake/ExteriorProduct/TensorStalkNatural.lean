import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionMap
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductFlat
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalk
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Tactic.Clean
import Mathlib.Tactic.Clean
import Mathlib.Util.TermReduce

/-!
# Naturality of the stalks of tensor products and inverse images

The identification of the stalks of the tensor product over the functions with the tensor products
of the stalks is natural, and so is that of the stalks of an inverse image with base changes. At a
point of a product this makes the tensor product of two inverse images from the factors exact in
each of them.

## Main results

* `LanglandsSatake.stalkTensorMap_naturality`
* `LanglandsSatake.exists_transferStalkEquiv`
* `LanglandsSatake.baseChange_rTensor_exact`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm moduleStalk_map_germ)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- A map of D-modules on the stalks at a point, linear over the functions. -/
def stalkLinearMap {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ N)
    (x : X.left) :
    ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[X.left.presheaf.stalk x]
      ↑(TopCat.Presheaf.stalk N.val.presheaf x) where
  toFun t := (DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map φ.val t
  map_add' t t' := map_add _ t t'
  map_smul' r t := map_smul ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map
    φ.val).hom (stalkCoeff X x r) t

theorem stalkLinearMap_germ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ N)
    {x : X.left} {U : X.left.Opens} (hx : x ∈ U) (m : M.val.obj (op U)) :
    stalkLinearMap φ x (moduleGerm M.val U x hx m) =
      moduleGerm N.val U x hx (φ.val.app (op U) m) :=
  moduleStalk_map_germ φ.val hx m

/-- The tensor product of two maps on stalks. -/
def stalkProductMap {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M')
    (ψ : N ⟶ N') (x : X.left) : StalkProduct M N x →+ StalkProduct M' N' x :=
  (TensorProduct.map (stalkLinearMap φ x) (stalkLinearMap ψ x)).toAddMonoidHom

/-- The map of the tensor products over the functions. -/
abbrev tensorMap {K K' L L' : OperatorComplex X} (φ : K ⟶ K') (ψ : L ⟶ L') :
    (bidifferentialBimodule X).sheafTensor.obj (pairs K L).val ⟶
      (bidifferentialBimodule X).sheafTensor.obj (pairs K' L').val :=
  (bidifferentialBimodule X).sheafTensor.map (((externalTensor X).map
    (show (K, L) ⟶ (K', L') from (φ, ψ))).f 0).val

/-- A sheafified map of presheaves of modules on the image of a section of the presheaf. -/
theorem sheafification_map_toSheafify {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R₀ : Cᵒᵖ ⥤ RingCat.{u}} {R : Sheaf J RingCat.{u}} (α : R₀ ⟶ R.obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
    {M M' : PresheafOfModules.{u} R₀} (g : M ⟶ M') {U : Cᵒᵖ} (z : M.presheaf.obj U) :
    ((PresheafOfModules.sheafification α).map g).val.app U
        ((toSheafify J M.presheaf).app U z) =
      (toSheafify J M'.presheaf).app U (g.app U z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality J ((PresheafOfModules.toPresheaf _).map g)) U) z).symm

/-- The sheafified map of tensors of sections in degree zero, for any functor in place of
sheafification. -/
theorem externalFunctor_map_f_zero
    (F : PresheafOfModules.{u} (biOperatorPresheaf X) ⥤ SheafOfModules.{u} (biOperatorSheaf X))
    [F.PreservesZeroMorphisms] {K K' L L' : OperatorComplex X} (φ : K ⟶ K') (ψ : L ⟶ L') :
    ((externalFunctor X ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (show (K, L) ⟶ (K', L') from (φ, ψ))).f 0 = F.map (externalMapObj φ ψ 0) :=
  rfl

/-- Maps of tensors of sections in the sheaf of pairs. -/
theorem externalPairSection_map {K K' L L' : OperatorComplex X} (φ : K ⟶ K') (ψ : L ⟶ L')
    {U : X.left.Opens} (a : DSections (K.X 0) U) (b : DSections (L.X 0) U) :
    (((externalTensor X).map (show (K, L) ⟶ (K', L') from (φ, ψ))).f 0).val.app (op U)
        (externalPairSection K L U ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from b))) =
      externalPairSection K' L' U
        ((show (linearSections X U).obj (K'.X 0) from (φ.f 0).val.app (op U) a) ⊗ₜ[k]
          (show (linearSections X U).obj (L'.X 0) from (ψ.f 0).val.app (op U) b)) := zeta% clean% by
  refine (congrArg (fun h => h.val.app (op U)
    (externalPairSection K L U ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
      (show (linearSections X U).obj (L.X 0) from b))))
    (externalFunctor_map_f_zero (biModuleSheafify X) φ ψ)).trans ?_
  refine (sheafification_map_toSheafify (J := Opens.grothendieckTopology X.left)
    (toBiOperatorSheaf X) (externalMapObj φ ψ 0)
    (pairSummand K L U ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
      (show (linearSections X U).obj (L.X 0) from b)))).trans ?_
  exact congrArg ((toSheafify (Opens.grothendieckTopology X.left)
    (externalPresheaf K' L' 0)).app (op U)) (externalMapSections_tmul φ ψ (add_zero 0) a b)

/-- **The stalks of tensor products are tensor products of stalks, naturally.** -/
theorem stalkTensorMap_naturality {K K' L L' : OperatorComplex X} (φ : K ⟶ K') (ψ : L ⟶ L')
    (x : X.left) (t : StalkProduct (K.X 0) (L.X 0) x) :
    (DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map (tensorMap φ ψ).val
        (stalkTensorMap K L x t) =
      stalkTensorMap K' L' x (stalkProductMap (φ.f 0) (ψ.f 0) x t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    obtain ⟨U, hx, m, n, -, rfl, rfl, -⟩ := exists_two_germs (K.X 0) (L.X 0) a b 0
    refine (congrArg _ (tensorGermPairing_germ K L hx m n)).trans ?_
    refine Eq.trans ?_ (congrArg (stalkTensorMap K' L' x) (congrArg₂ (fun p q =>
      (p ⊗ₜ[X.left.presheaf.stalk x] q : StalkProduct (K'.X 0) (L'.X 0) x))
      (stalkLinearMap_germ (φ.f 0) hx m) (stalkLinearMap_germ (ψ.f 0) hx n)).symm)
    refine Eq.trans ?_ (tensorGermPairing_germ K' L' hx _ _).symm
    rw [tensorTmul_apply, tensorTmul_apply]
    refine (mulTensorStalk_naturality hx _ _).symm.trans (congrArg _ ?_)
    exact (moduleStalk_map_germ _ hx _).trans (congrArg _ (externalPairSection_map φ ψ m n))

section Pullback

variable (f : X ⟶ Y)

/-- `1 ⊗ m` is natural in the module. -/
theorem map_transferUnitOn {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (g : M ⟶ M')
    {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (m : DSections M V) :
    ((transferBimodule f).sheafTensorOnSheaves.map g).val.app (op W) (transferUnitOn f M h m) =
      transferUnitOn f M' h (g.val.app (op V) m) :=
  ((transferBimodule f).sheafTensor_map_tensorSection g
    ((transferBimodule f).tmul (M := M.val) ⟨V, h⟩ (pullbackOperator f W) m)).trans
      (congrArg ((transferBimodule f).tensorSection M' W)
        ((transferBimodule f).tensorMapApp_tmul g.val ⟨V, h⟩ (pullbackOperator f W) m))

variable [CharZero k] [Smooth Y.hom]

/-- **The stalks of inverse images are base changes, naturally and linearly over the functions.** -/
theorem exists_transferStalkEquiv (x : X.left) :
    letI := (f.left.stalkMap x).hom.toAlgebra
    ∃ e : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y),
      X.left.presheaf.stalk x ⊗[Y.left.presheaf.stalk (f.left x)]
          ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left x)) ≃ₗ[X.left.presheaf.stalk x]
        ↑(TopCat.Presheaf.stalk (transferPullback f M).val.presheaf x),
      ∀ (M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)) (g : M ⟶ M') t,
        e M' ((stalkLinearMap g (f.left x)).baseChange (X.left.presheaf.stalk x) t) =
          stalkLinearMap ((transferBimodule f).sheafTensorOnSheaves.map g) x (e M t) := by
  let := (f.left.stalkMap x).hom.toAlgebra
  refine ⟨fun M => AddEquiv.toLinearEquiv
    (AddEquiv.ofBijective ((transferUnit f M).stalkBaseChange x)
      (bijective_stalkBaseChange_transferUnit f M x)) fun b y => ?_, fun M M' g t => ?_⟩
  · change (transferUnit f M).stalkBaseChange x (b • y) =
      stalkCoeff X x b • (transferUnit f M).stalkBaseChange x y
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
    | tmul b' y =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, DModuleMap.stalkBaseChange_tmul,
        DModuleMap.stalkBaseChange_tmul, map_mul, mul_smul]
  · change (transferUnit f M').stalkBaseChange x _ =
      stalkLinearMap _ x ((transferUnit f M).stalkBaseChange x t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b y =>
      rw [LinearMap.baseChange_tmul, DModuleMap.stalkBaseChange_tmul,
        DModuleMap.stalkBaseChange_tmul]
      refine Eq.trans ?_ (map_smul (stalkLinearMap _ x) b _).symm
      refine congrArg (fun q : ↑(TopCat.Presheaf.stalk (transferPullback f M').val.presheaf x) =>
        stalkCoeff X x b • q) ?_
      obtain ⟨V, hV, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) y
      refine (congrArg ((transferUnit f M').stalkHom x) (stalkLinearMap_germ g hV m)).trans ?_
      refine ((transferUnit f M').stalkHom_germ x hV _).trans ?_
      refine Eq.trans ?_ (congrArg (stalkLinearMap _ x)
        ((transferUnit f M).stalkHom_germ x hV m)).symm
      refine Eq.trans ?_ (stalkLinearMap_germ _ _ _).symm
      exact congrArg _ (map_transferUnitOn f g le_rfl m).symm

end Pullback

/-- Base changing an exact sequence and tensoring with a module flat over the base gives a short
exact one. -/
theorem baseChange_rTensor_exact {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    (P : Type u) [AddCommGroup P] [Module C P] [Module R P] [IsScalarTower R C P]
    [Module.Flat R P] {M M' M'' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup M''] [Module R M''] (g : M →ₗ[R] M') (g' : M' →ₗ[R] M'')
    (hg : Function.Injective g) (hg' : Function.Surjective g') (h : Function.Exact g g') :
    Function.Injective ((g.baseChange C).rTensor P) ∧
      Function.Surjective ((g'.baseChange C).rTensor P) ∧
        Function.Exact ((g.baseChange C).rTensor P) ((g'.baseChange C).rTensor P) := by
  have hs : Function.Surjective (g'.baseChange C) := g'.lTensor_surjective C hg'
  have he : Function.Exact (g.baseChange C) (g'.baseChange C) := lTensor_exact C h hg'
  exact ⟨injective_baseChange_rTensor P g hg, LinearMap.rTensor_surjective P hs,
    rTensor_exact P he hs⟩

end LanglandsSatake

end
