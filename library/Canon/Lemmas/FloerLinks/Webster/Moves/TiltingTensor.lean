/-
Derived tensor products with tilting bimodules are equivalences.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.HomTotal
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolutionExt
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingBimodule
import Canon.Lemmas.FloerLinks.Webster.TiltingEquivalence

/-!
# Derived tensor products with tilting bimodules

If the bimodule `G` of two blocks of tensor product algebras is tilting on both sides, every
derived tensor product with `G` is an equivalence of the derived categories on `C↑`. A resolution
of `G` by bimodules projective on the right gives the finite complexes of adjoint functors of
Rickard's criterion. The units are invertible as `G` has no self-extensions on the right and the
endomorphisms are the first algebra; the right adjoint detects quasi-isomorphisms as the same
holds on the left.

## Main results

* `FloerLinks.Webster.isEquivalence_of_isTiltingBimodule`
-/

universe u v

open CategoryTheory Limits MulOpposite ComplexShape
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

attribute [local instance] RestrictScalars.moduleOrig Abelian.hasFiniteBiproducts

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- The actions of a bimodule commute in either order. -/
instance smulCommClass_right_left (G : GradedBimodule 𝒜 ℬ ℤ) :
    SMulCommClass Bᵐᵒᵖ A G.carrier :=
  SMulCommClass.symm A Bᵐᵒᵖ G.carrier

/-- A finitely generated module over `A ⊗ B` has finite dimension as a bimodule. -/
theorem finite_bimoduleOfLeft [Module.Finite k A] [Module.Finite k B]
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) [hN : Module.Finite (A ⊗[k] B) N] :
    Module.Finite k (RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier) := by
  have : Module.Finite (A ⊗[k] B) (RestrictScalars k (A ⊗[k] B) N) := hN
  have : Module.Finite k (RestrictScalars k (A ⊗[k] B) N) := Module.Finite.trans (A ⊗[k] B) _
  exact Module.Finite.of_surjective
    ({ toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      RestrictScalars k (A ⊗[k] B) N →ₗ[k] RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier)
    fun x => ⟨x, rfl⟩

variable (W : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ)
  (G : GradedBimodule 𝒜 ℬ ℤ) (u : resBimodule ψ hψ W 0 ⟶ G)
  (hu : ∀ x, u.1 ((W.d 1 0).1 x) = 0)

/-- The augmentation of the right modules. -/
def rightAugmentation : rightComplex ψ hψ W ⟶
    (CochainComplex.singleFunctor (ModuleCat.{u} Bᵐᵒᵖ) 0).obj (ModuleCat.of Bᵐᵒᵖ G.carrier) :=
  HomologicalComplex.mkHomToSingle (ModuleCat.ofHom (toRightHom u).1) fun i hi => by
    obtain rfl : i = -1 := by change i + 1 = 0 at hi; omega
    exact ModuleCat.hom_ext (LinearMap.ext hu)

/-- The augmentation in degree zero. -/
theorem rightAugmentation_f_zero (x : (rightComplex ψ hψ W).X 0) :
    (rightAugmentation ψ hψ W G u hu).f 0 x =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (ModuleCat.of Bᵐᵒᵖ G.carrier)).inv (u.1 x) := by
  simp only [rightAugmentation]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.mkHomToSingle_f (K := rightComplex ψ hψ W) (j := 0) _ _)) x

variable (hzero : ∀ q : ℤ, q < 0 → Subsingleton (W.X q))
  (hsurj : Function.Surjective u.1) (h₀ : ∀ x, u.1 x = 0 → ∃ y, (W.d 1 0).1 y = x)
  (hex : ∀ i j l : ℤ, 1 ≤ j → j + 1 = i → l + 1 = j → ∀ x, (W.d j l).1 x = 0 →
    ∃ y, (W.d i j).1 y = x)

include hzero hsurj h₀ hex in
/-- The right modules of a resolution resolve that of the bimodule. -/
theorem quasiIso_rightAugmentation : QuasiIso (rightAugmentation ψ hψ W G u hu) := by
  refine quasiIso_of_augmented _
    (fun i hi => ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi))
    (fun i hi => hzero (-i) (by omega)) ?_ (fun x hx => ?_) fun i j l hj hij hjl x hx => ?_
  · intro y
    obtain ⟨x, hx⟩ := hsurj
      ((HomologicalComplex.singleObjXSelf (up ℤ) 0 (ModuleCat.of Bᵐᵒᵖ G.carrier)).hom y)
    refine ⟨x, ?_⟩
    refine (rightAugmentation_f_zero ψ hψ W G u hu x).trans ?_
    rw [hx]
    exact Iso.hom_inv_id_apply _ _
  · replace hx := (rightAugmentation_f_zero ψ hψ W G u hu x).symm.trans hx
    refine h₀ x ?_
    have h := congrArg
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (ModuleCat.of Bᵐᵒᵖ G.carrier)).hom hx
    refine Eq.trans (Iso.inv_hom_id_apply
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (ModuleCat.of Bᵐᵒᵖ G.carrier)) (u.1 x)).symm ?_
    exact h.trans (map_zero _)
  · exact hex (-i) (-j) (-l) (by omega) (by omega) (by omega) x hx

include hzero in
/-- The right modules of a resolution by bimodules projective on the right are K-projective. -/
theorem isKProjective_rightComplex
    (hproj : ∀ q, Module.Projective Bᵐᵒᵖ (resBimodule ψ hψ W q).carrier) :
    (rightComplex ψ hψ W).IsKProjective := by
  have : ∀ p, Projective ((rightComplex ψ hψ W).X p) := fun p =>
    (IsProjective.iff_projective _).1 (hproj (-p))
  have : (rightComplex ψ hψ W).IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => by
      have : Subsingleton ((rightComplex ψ hψ W).X i) := hzero (-i) (by omega)
      exact ModuleCat.isZero_of_subsingleton _
  exact CochainComplex.isKProjective_of_projective _ 0

end Generic

open KLR KLR.CupCap QuantumGroup
open KLR.TensorProductAlgebra (flipHom flip_flip)

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {G : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}

section Criterion

variable {W : ChainComplex (GradedModuleCatB
    (Submodule.tensorGrading (grading C Q D ls ν) (grading C Q D ls' ν'))) ℤ}
  [hW : ∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
    (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q).carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)]
  {u : resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W 0 ⟶ G}
  (hu : ∀ x, u.1 ((W.d 1 0).1 x) = 0)
  (hsurj : Function.Surjective u.1) (h₀ : ∀ x, u.1 x = 0 → ∃ y, (W.d 1 0).1 y = x)
  (hex : ∀ i j m : ℤ, 1 ≤ j → j + 1 = i → m + 1 = j → ∀ x, (W.d j m).1 x = 0 →
    ∃ y, (W.d i j).1 y = x)

omit [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)] in
/-- A projective module of a block is finitely generated projective on the other side. -/
theorem finite_projective_toRight (M : Mod C Q D ls ν) (hM : Projective M) :
    Module.Finite (TensorProductAlgebra Q ls ν)ᵐᵒᵖ
      ((FoamCat.Webster.toRight (flipHom Q ls) (unop_flipHom_mem C Q D)).obj M.obj : Type _) ∧
    Module.Projective (TensorProductAlgebra Q ls ν)ᵐᵒᵖ
      ((FoamCat.Webster.toRight (flipHom Q ls) (unop_flipHom_mem C Q D)).obj M.obj : Type _) := by
  have := (projective_mod_iff C Q D ls ν M).1 hM
  have : Module.Finite (TensorProductAlgebra Q ls ν) M.obj :=
    (finiteModules_iff_finite C Q D ls ν _).1 M.2
  exact ⟨finite_toRight (flipHom Q ls) (unop_flipHom_mem C Q D) (flip_flip Q ls) M.obj,
    projective_compHom_opComm (M := M.obj) (flipHom Q ls) (flip_flip Q ls)⟩

include hsurj h₀ hex in
/-- The augmented complex of a projective module is exact. -/
theorem quasiIso_tensorAugmentation (hzero : ∀ q : ℤ, q < 0 → Subsingleton (W.X q))
    (M : Mod C Q D ls ν) (hM : Projective M) :
    QuasiIso ((tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D)
      W G u hu).app M) := by
  obtain ⟨_, _⟩ := finite_projective_toRight M hM
  have := preservesHomology_forget C Q D ls' ν'
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν')]
  refine quasiIso_of_augmented _
    (fun i hi => ModuleCat.subsingleton_of_isZero (Functor.map_isZero
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν')
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 ((tensorWith G).obj M) i hi)))
    (fun i hi => ?_) (fun y => ?_) (fun x hx => ?_) fun i j m hj hij hjm x hx => ?_
  · have : Subsingleton (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W (-i)).carrier :=
      hzero (-i) (by omega)
    exact ModuleCat.subsingleton_of_isZero (Functor.map_isZero
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν')
      (isZero_finiteBimoduleFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D)
        (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W (-i)) M))
  · let e := HomologicalComplex.singleObjXSelf (up ℤ) 0 ((tensorWith G).obj M)
    obtain ⟨x, hx⟩ := surjective_tensor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) M
      hsurj (e.hom.hom.1 y)
    refine ⟨x, (congrArg (fun f => f.hom.1 x) (tensorAugmentation_f_zero (flipHom Q ls)
      (unop_flipHom_mem C Q D) (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu M)).trans ?_⟩
    show e.inv.hom.1 (((bimoduleTensorMap (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) u).app M).hom.1 x) = y
    rw [hx]
    exact congrArg (fun f => f.hom.1 y) e.hom_inv_id
  · let e := HomologicalComplex.singleObjXSelf (up ℤ) 0 ((tensorWith G).obj M)
    refine exact_tensor_of_projective (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) M
      (w := resMap (flipHom Q ls') (unop_flipHom_mem C Q D) W 1 0) (w' := u) h₀ x ?_
    let z := ((bimoduleTensorMap (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls') (unop_flipHom_mem C Q D) u).app M).hom.1 x
    have h := congrArg e.hom.hom.1 ((congrArg (fun f => f.hom.1 x)
      (tensorAugmentation_f_zero (flipHom Q ls)
      (unop_flipHom_mem C Q D) (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu M)).symm.trans hx)
    exact (congrArg (fun f => f.hom.1 z) e.inv_hom_id).symm.trans (h.trans (map_zero e.hom.hom.1))
  · exact exact_tensor_of_projective (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) M
      (w := resMap (flipHom Q ls') (unop_flipHom_mem C Q D) W (-i) (-j))
      (w' := resMap (flipHom Q ls') (unop_flipHom_mem C Q D) W (-j) (-m))
      (hex (-i) (-j) (-m) (by omega) (by omega) (by omega)) x hx

variable (hzero : ∀ q : ℤ, q < 0 → Subsingleton (W.X q))
  (hproj : ∀ q, Module.Projective (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ
    (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q).carrier)
  (hG : IsTiltingBimodule (TensorProductAlgebra Q ls ν) (TensorProductAlgebra Q ls' ν') G.carrier)

include hzero hproj hG hu hsurj h₀ hex in
/-- The coaugmented complex of a projective module is exact. -/
theorem quasiIso_transposedAugmentation (M : Mod C Q D ls ν) (hM : Projective M) :
    QuasiIso ((transposedAugmentation
      (tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D) W G u hu)
      (resolutionEquiv (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D)
        (flip_flip Q ls) (flip_flip Q ls') W)
      (resolutionEquiv_naturality_left (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
      (resolutionEquiv_naturality_right (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
      (resolutionEquiv_d (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)).app M) := by
  obtain ⟨_, _⟩ := finite_projective_toRight M hM
  have := preservesHomology_forget C Q D ls ν
  have := isKProjective_rightComplex (flipHom Q ls') (unop_flipHom_mem C Q D) W hzero hproj
  have := quasiIso_rightAugmentation (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu hzero hsurj
    h₀ hex
  let e := HomologicalComplex.singleObjXSelf (up ℤ) 0 M
  let σ := resolutionEquiv (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
    (unop_flipHom_mem C Q D)
    (flip_flip Q ls) (flip_flip Q ls') W 0 M
      ((tensorWith G).obj M)
    (augmentationZero (tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) W G u hu) M)
  have hσ : ∀ m p, asHomMap (σ.hom.1 m) p = bimoduleTmul (flipHom Q ls) (unop_flipHom_mem C Q D)
    (flipHom Q ls')
      (unop_flipHom_mem C Q D) G M.obj m (u.1 p) := fun m p => by
    refine (bimoduleHomEquiv_apply (flipHom Q ls) _ (flipHom Q ls') _ _ (flip_flip Q ls)
      (flip_flip Q ls') _ m p).trans ?_
    rw [show augmentationZero (tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls')
        (unop_flipHom_mem C Q D) W G u hu) M = (bimoduleTensorMap (flipHom Q ls)
          (unop_flipHom_mem C Q D) (flipHom Q ls')
          (unop_flipHom_mem C Q D) u).app M by
      rw [augmentationZero, tensorAugmentation_f_zero]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Iso.inv_hom_id _)).trans (Category.comp_id _))]
    rfl
  have hf0 := transposedAugmentation_f_zero
    (tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu)
    (resolutionEquiv (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls') (unop_flipHom_mem C Q D)
      (flip_flip Q ls) (flip_flip Q ls') W)
    (resolutionEquiv_naturality_left (flipHom Q ls) _
      (flipHom Q ls') _ _ _ W)
    (resolutionEquiv_naturality_right (flipHom Q ls) _
      (flipHom Q ls') _ _ _ W)
    (resolutionEquiv_d (flipHom Q ls) _
      (flipHom Q ls') _ _ _ W) M
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)]
  refine quasiIso_of_coaugmented _
    (fun i hi => ModuleCat.subsingleton_of_isZero (Functor.map_isZero
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 M i hi)))
    (fun i hi => ?_) ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (fun y hy => ?_)
    fun i j m hj hij hjm y hy => ?_
  · have : Subsingleton (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W i).carrier := hzero
      i hi
    exact ModuleCat.subsingleton_of_isZero (Functor.map_isZero
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
      (isZero_bimoduleHomFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D)
        (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W i) ((tensorWith G).obj M)))
  · have hx' : σ.hom.1 (e.hom.hom.1 x) = 0 :=
      ((congrArg (fun f => f.hom.1 x) hf0).symm).trans hx
    have hm : e.hom.hom.1 x = 0 := eq_zero_of_tmul_eq_zero (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls')
      (unop_flipHom_mem C Q D) M (G := G)
      (fun a ha => hG.right_end.injective (LinearMap.ext fun p => (ha p).trans
        (zero_smul (TensorProductAlgebra Q ls ν) p).symm)) _ fun p => by
        obtain ⟨p', rfl⟩ := hsurj p
        exact (hσ _ p').symm.trans (congrArg (fun f => asHomMap f p') hx')
    exact (congrArg (fun f => f.hom.1 x) e.hom_inv_id).symm.trans
      ((congrArg e.inv.hom.1 hm).trans (map_zero e.inv.hom.1))
  · have hy' := (smul_eq_zero_iff_eq (1 : ℤ).negOnePow).1
      ((units_smul_apply (1 : ℤ).negOnePow _ y).symm.trans hy)
    refine (exists_tmul_eq_of_projective (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) (flip_flip Q ls') M
      (w := resMap (flipHom Q ls') (unop_flipHom_mem C Q D) W 1 0) u (fun f hf => ?_) y hy').elim
        fun m hm => ?_
    · have hker : LinearMap.ker (toRightHom u).1 ≤ LinearMap.ker f := fun x hx => by
        obtain ⟨z, rfl⟩ := h₀ x hx
        exact LinearMap.congr_fun hf z
      obtain ⟨a, ha⟩ := hG.right_end.surjective
        ((Submodule.liftQ _ f hker).comp
          (LinearMap.quotKerEquivOfSurjective (toRightHom u).1 hsurj).symm.toLinearMap)
      refine ⟨a, fun x => ?_⟩
      have := LinearMap.congr_fun ha ((toRightHom u).1 x)
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.quotKerEquivOfSurjective_symm_apply] at this
      exact this.symm
    · refine ⟨e.inv.hom.1 m, (congrArg (fun f => f.hom.1 (e.inv.hom.1 m)) hf0).trans ?_⟩
      show σ.hom.1 (e.hom.hom.1 (e.inv.hom.1 m)) = _
      rw [show e.hom.hom.1 (e.inv.hom.1 m) = m from congrArg (fun f => f.hom.1 m) e.inv_hom_id]
      exact LinearMap.ext fun p => (hσ m p).trans (hm p).symm
  · have hy' := (smul_eq_zero_iff_eq m.negOnePow).1
      ((units_smul_apply m.negOnePow _ y).symm.trans hy)
    refine (exists_hom_lift_of_projective (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) (flip_flip Q ls') M (G := G)
      (w := resMap (flipHom Q ls') (unop_flipHom_mem C Q D) W m j)
      (w' := resMap (flipHom Q ls') (unop_flipHom_mem C Q D) W j i) (fun f hf => ?_) y hy').elim fun
        g hg => ?_
    · obtain ⟨a, rfl⟩ : ∃ a, i = -a := ⟨-i, (neg_neg i).symm⟩
      obtain ⟨b, rfl⟩ : ∃ b, j = -b := ⟨-j, (neg_neg j).symm⟩
      obtain ⟨c, rfl⟩ : ∃ c, m = -c := ⟨-m, (neg_neg m).symm⟩
      obtain ⟨g, hg⟩ := exists_comp_eq_of_isExtOrthogonal (X := ModuleCat.of _ G.carrier)
        hG.right_ext (rightComplex (flipHom Q ls') (unop_flipHom_mem C Q D) W)
        (rightAugmentation (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu)
        (i := c) (j := b) (l := a) (by omega) (by omega) (by omega) (ModuleCat.ofHom f)
        (ModuleCat.hom_ext hf)
      exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
    · refine ⟨(j.negOnePow : ℤ) • g, (units_smul_apply j.negOnePow _ _).trans ?_⟩
      rw [map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      exact hg

include hu hzero hsurj h₀ hex hproj hG in
/-- The totalised maps out of the resolution detect quasi-isomorphisms. -/
theorem totalReflectsQuasiIso_homComplexFunctor
    [HasTotals (homComplexFunctor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) W)]
    (s : Finset ℤ) (hs : ∀ N p, p ∉ s → IsZero (((homComplexFunctor (flipHom Q ls)
      (unop_flipHom_mem C Q D) (flipHom Q ls') (unop_flipHom_mem C Q D) W).obj N).X (-p))) :
    TotalReflectsQuasiIso (homComplexFunctor (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls') (unop_flipHom_mem C Q D) W) := by
  intro Y Y' g hg
  have := preservesHomology_forget C Q D ls ν
  have := preservesHomology_forget C Q D ls' ν'
  have := finite_block C Q ls ν
  have : IsNoetherianRing (TensorProductAlgebra Q ls ν) := IsNoetherianRing.of_finite k _
  have : Module.Finite (TensorProductAlgebra Q ls ν) G.carrier :=
    Module.Finite.of_restrictScalars_finite k (TensorProductAlgebra Q ls ν)
      (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)
  have := isKProjective_rightComplex (flipHom Q ls') (unop_flipHom_mem C Q D) W hzero hproj
  have := quasiIso_rightAugmentation (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu hzero hsurj
    h₀ hex
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)] at hg
  have h := quasiIso_of_isHomQuasiIso (A := TensorProductAlgebra Q ls ν) (X := G.carrier)
    hG.left_dimension hG.left_ext hG.left_end (rightComplex (flipHom Q ls') (unop_flipHom_mem C Q D)
      W)
    (rightAugmentation (flipHom Q ls') (unop_flipHom_mem C Q D) W G u hu)
    (((rightForget (flipHom Q ls') (unop_flipHom_mem C Q D)).mapHomologicalComplex (up ℤ)).map g)
    (isHomQuasiIso_of_finTot (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
      (rightForget (flipHom Q ls') (unop_flipHom_mem C Q D))
      (homMapEquiv (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls') (unop_flipHom_mem C Q D)
        W)
      (homMapEquiv_map (flipHom Q ls) _ (flipHom Q ls') _ W)
      (homMapEquiv_d (flipHom Q ls) _ (flipHom Q ls') _ W) s hs g hg)
  rw [CochainComplex.quasiIso_iff_relativeBoundary] at h
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν'),
    CochainComplex.quasiIso_iff_relativeBoundary]
  exact h

include hu hzero hsurj h₀ hex hproj hG in
/-- A left derived functor of tensoring with a tilting bimodule with such a resolution is an
equivalence. -/
theorem isEquivalence_of_rightResolution (hres : HasUpperResolutions C Q D ls ν) (d : ℕ)
    (hd : ∀ q : ℤ, (d : ℤ) < q → Subsingleton (W.X q))
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsLeftDerived (tensorWith G) (isDegreeBounded_tensorWith C Q D G) K) :
    K.IsEquivalence := by
  let Ψ := tensorComplexFunctor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
    (unop_flipHom_mem C Q D) W
  let Φ := homComplexFunctor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
    (unop_flipHom_mem C Q D) W
  let s := Finset.Icc (-(d : ℤ)) 0
  have hsub : ∀ q : ℤ, q ∉ s → Subsingleton (W.X (-q)) := fun q hq => by
    rw [Finset.mem_Icc] at hq
    by_cases h : -q < 0
    · exact hzero _ h
    · exact hd _ (by omega)
  have hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q) := fun M q hq =>
    haveI : Subsingleton (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W (-q)).carrier :=
      hsub q hq
    isZero_finiteBimoduleFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) _ M
  have hΦ : ∀ (N : Mod C Q D ls' ν') (p : ℤ), p ∉ s → IsZero ((Φ.obj N).X (-p)) := fun N p hp =>
    haveI : Subsingleton (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W (-p)).carrier :=
      hsub p hp
    isZero_bimoduleHomFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) _ N
  have : HasTotals Ψ :=
    ⟨fun X => hasTotal_of_finite _ (finite_of_secondSupport s fun p q hq => hΨ (X.X p) q hq)⟩
  have : HasTotals Φ :=
    ⟨fun Y => hasTotal_of_finite _ (finite_of_secondSupport (s.image (- ·)) fun p q hq => by
      have := hΦ (Y.X p) (-q) fun h => hq (Finset.mem_image.2 ⟨-q, h, neg_neg q⟩)
      rwa [neg_neg] at this)⟩
  have := preservesHomology_forget C Q D ls ν
  have := preservesHomology_forget C Q D ls' ν'
  have : ∀ q, (Φ ⋙ HomologicalComplex.eval _ (up ℤ) q).PreservesHomology := fun q =>
    Functor.preservesHomology_of_map_exact _ fun S hS => by
      have := hproj q
      rw [← ShortComplex.exact_map_iff_of_faithful _ (TensorProductAlgebra.FMod.forget (form C D)
        (symmetrizer C D) Q ls' ν'),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
      rw [← ShortComplex.exact_map_iff_of_faithful _ (TensorProductAlgebra.FMod.forget (form C D)
        (symmetrizer C D) Q ls ν), ShortComplex.moduleCat_exact_iff]
      exact exists_bimoduleHom_lift (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D)
        (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q) hS
  refine isEquivalence_of_finite_resolution (Ψ := Ψ) (Φ := Φ)
    (tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) W G u hu) s
    (resolutionEquiv (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D)
      (flip_flip Q ls) (flip_flip Q ls') W)
    (resolutionEquiv_naturality_left (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
    (resolutionEquiv_naturality_right (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
    (resolutionEquiv_d (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
    hres (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) hΨ hΦ (fun q => ?_) (fun q => ?_)
    (fun M hM => quasiIso_tensorAugmentation hu hsurj h₀ hex hzero M hM)
    (fun M hM => quasiIso_transposedAugmentation hu hsurj h₀ hex hzero hproj hG M hM)
    (totalReflectsQuasiIso_homComplexFunctor hu hsurj h₀ hex hzero hproj hG s hΦ) hK
  · exact isDegreeBounded_tensorWith C Q D (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W
      (-q))
  · obtain ⟨r, hr⟩ := exists_bimoduleHom_deg_eq_bot (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls')
      (unop_flipHom_mem C Q D) (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q)
    exact ⟨r, fun N j h => hr N j h⟩

end Criterion

/-- **Tilting bimodules give equivalences**: a derived tensor product with a bimodule of two
blocks that is tilting on both sides is an equivalence. -/
theorem isEquivalence_of_isTiltingBimodule (hres : HasUpperResolutions C Q D ls ν)
    (hG : IsTiltingBimodule (TensorProductAlgebra Q ls ν) (TensorProductAlgebra Q ls' ν') G.carrier)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor G K) : K.IsEquivalence := by
  obtain ⟨_, hK⟩ := hK
  have := finite_block C Q ls ν
  have := finite_block C Q ls' ν'
  have hψ := unop_flipHom_mem C Q D (ls := ls') (ν := ν')
  have hinv := flip_flip Q ls' (ν := ν')
  obtain ⟨f, hf⟩ := exists_bijective_toBimodule (flipHom Q ls') hψ hinv G
  obtain ⟨d, hd⟩ := hG.right_dimension
  let e : bimoduleRightPart (flipHom Q ls') hψ (leftOfBimodule (flipHom Q ls') hψ G) ≅
      ModuleCat.of (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ G.carrier :=
    (LinearEquiv.ofBijective (toRightHom f).1 hf).toModuleIso
  have : HasProjectiveDimensionLT
      (ModuleCat.of (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ G.carrier) (d + 1) :=
    hasProjectiveDimensionLT_of_ge _ d (d + 1) d.le_succ
  obtain ⟨W, ε, hε, hterm, hzero, hsurj, h₀, hex⟩ := exists_rightResolution (flipHom Q ls') hψ hinv
    (leftOfBimodule (flipHom Q ls') hψ G) (finite_leftOfBimodule (flipHom Q ls') hψ G) d
    (hasProjectiveDimensionLT_of_iso e.symm (d + 1))
  have : ∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q).carrier) := fun q => by
    have := (hterm q).1
    exact finite_bimoduleOfLeft (flipHom Q ls') _ (W.X q)
  refine isEquivalence_of_rightResolution (W := W) (u := bimoduleMap (flipHom Q ls') hψ ε ≫ f)
    (fun x => ?_) (hf.2.comp hsurj) (fun x hx => h₀ x (hf.1 (hx.trans (map_zero f.1).symm))) hex
    (fun q hq => hzero q (Or.inl hq)) (fun q => (hterm q).2) hG hres d
    (fun q hq => hzero q (Or.inr hq)) hK
  exact (congrArg f.1 (congrArg (fun g => g.1 x) hε)).trans (map_zero f.1)

end FloerLinks.Webster

end
