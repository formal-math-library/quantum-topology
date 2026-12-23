import Canon.Lemmas.ClassicalLanglands.Fourier.AbelianSetup
import Canon.ClassicalLanglands.ConnectionAlong
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Modules of one factor are flat over the other

If `A` is the pushout of `B₁` and `B₂` over a field, `R₁`, `R₂` are localisations of the factors
and `C` is a flat `A`-algebra over both, then for every `R₂`-module `N` the module `C ⊗ N` is flat
over `R₁`. So at a point `z` of `X × Y` over `x` and `y` the base change to `O_z` of any module
over `O_y` is flat over `O_x`, and tensoring it over `O_z` with base changes from `O_x` keeps
injective maps.

## Main results

* `LanglandsSatake.flat_tensor_localization`
* `LanglandsSatake.injective_baseChange_rTensor`
* `LanglandsSatake.flat_stalk_baseChange_snd`
-/

noncomputable section

open TensorProduct

universe u

namespace LanglandsSatake

/-- The tensor product of a flat module with a module flat over a smaller ring is flat over it. -/
theorem flat_tensor_of_flat (R : Type u) {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (C F : Type u) [AddCommGroup C] [Module A C] [Module R C] [IsScalarTower R A C]
    [Module.Flat A C] [AddCommGroup F] [Module A F] [Module R F] [IsScalarTower R A F]
    [Module.Flat R F] : Module.Flat R (C ⊗[A] F) := by
  refine Module.Flat.iff_lTensor_preserves_injective_linearMap.2 fun M M' _ _ _ _ g hg => ?_
  let eM := AlgebraTensorModule.assoc R A A C F M
  let eM' := AlgebraTensorModule.assoc R A A C F M'
  have hF : Function.Injective (AlgebraTensorModule.lTensor A F g) :=
    Module.Flat.lTensor_preserves_injective_linearMap g hg
  have hC := Module.Flat.lTensor_preserves_injective_linearMap (M := C) _ hF
  have h : ∀ z, eM' (g.lTensor (C ⊗[A] F) z) =
      (AlgebraTensorModule.lTensor A F g).lTensor C (eM z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w m =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, add_tmul, LinearMap.lTensor_tmul] at ha hb ⊢
        rw [ha, hb]
      | tmul c f => simp [eM, eM']
  refine fun a b hab => eM.injective (hC ?_)
  exact (h a).symm.trans ((congrArg eM' hab).trans (h b))

/-- **The base change of a module of one factor is flat over the other factor.** -/
theorem flat_tensor_localization (k B₁ B₂ A : Type u) [Field k] [CommRing B₁] [Algebra k B₁]
    [CommRing B₂] [Algebra k B₂] [CommRing A] [Algebra k A] [Algebra B₁ A] [Algebra B₂ A]
    [IsScalarTower k B₁ A] [IsScalarTower k B₂ A] [Algebra.IsPushout k B₁ B₂ A]
    {R₁ R₂ C : Type u} [CommRing R₁] [Algebra B₁ R₁] [CommRing R₂] [Algebra B₂ R₂]
    [CommRing C] [Algebra A C] [Algebra B₁ C] [Algebra B₂ C] [IsScalarTower B₁ A C]
    [IsScalarTower B₂ A C] [Algebra R₁ C] [Algebra R₂ C] [IsScalarTower B₁ R₁ C]
    [IsScalarTower B₂ R₂ C] [Module.Flat A C] (S₁ : Submonoid B₁) [IsLocalization S₁ R₁]
    (S₂ : Submonoid B₂) [IsLocalization S₂ R₂]
    (N : Type u) [AddCommGroup N] [Module R₂ N] : Module.Flat R₁ (C ⊗[R₂] N) := by
  let : Module B₂ N := Module.compHom N (algebraMap B₂ R₂)
  have : IsScalarTower B₂ R₂ N := .of_algebraMap_smul fun _ _ => rfl
  let : Module k N := Module.compHom N (algebraMap k B₂)
  have : IsScalarTower k B₂ N := .of_algebraMap_smul fun _ _ => rfl
  have : Algebra.IsPushout k B₁ B₂ A := ‹_›
  have : Module.Flat B₁ (A ⊗[B₂] N) :=
    Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange k B₁ B₂ A N)
  have : Module.Flat B₁ (C ⊗[A] (A ⊗[B₂] N)) := flat_tensor_of_flat B₁ C _
  have : Module.Flat B₁ (C ⊗[B₂] N) :=
    Module.Flat.of_linearEquiv
      ((AlgebraTensorModule.cancelBaseChange B₂ A A C N).symm.restrictScalars B₁)
  have := IsLocalization.tensorProduct_compatibleSMul S₂ R₂ C N
  have : SMulCommClass R₂ B₁ C := ⟨fun r b c => by rw [Algebra.smul_def b, Algebra.smul_def b,
    mul_smul_comm]⟩
  have : Module.Flat B₁ (C ⊗[R₂] N) :=
    Module.Flat.of_linearEquiv (TensorProduct.equivOfCompatibleSMul B₂ R₂ B₁ C N)
  exact (Module.flat_iff_of_isLocalization R₁ S₁ _).2 this

/-- Tensoring with a module flat over a ring keeps injective maps between base changes from it. -/
theorem injective_baseChange_rTensor {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    (P : Type u) [AddCommGroup P] [Module C P] [Module R P] [IsScalarTower R C P]
    [Module.Flat R P] {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (g : M →ₗ[R] M') (hg : Function.Injective g) :
    Function.Injective ((g.baseChange C).rTensor P) := by
  let e := (TensorProduct.comm C (C ⊗[R] M) P).trans
    (AlgebraTensorModule.cancelBaseChange R C C P M)
  let e' := (TensorProduct.comm C (C ⊗[R] M') P).trans
    (AlgebraTensorModule.cancelBaseChange R C C P M')
  have hP : Function.Injective (AlgebraTensorModule.lTensor C P g) :=
    Module.Flat.lTensor_preserves_injective_linearMap g hg
  have h : e'.toLinearMap ∘ₗ (g.baseChange C).rTensor P =
      AlgebraTensorModule.lTensor C P g ∘ₗ e.toLinearMap := by
    ext m p
    simp [e, e']
  refine fun a b hab => e.injective (hP ?_)
  exact (LinearMap.congr_fun h a).symm.trans
    ((congrArg e' hab).trans (LinearMap.congr_fun h b))

section Scheme

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- Pulling sections back fixes the constants
(`ClassicalLanglands.pullSection_algebraMap`, which is stated beside the connections on line
bundles). -/
theorem pullSection_algebraMap_eq {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
    {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (c : k) :
    pullSection p h (algebraMap k Γ(X.left, U) c) = algebraMap k Γ(Z.left, V) c := by
  change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U _) ≫
    p.left.appLE U V h).hom c = _
  simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE, Over.w]
  rfl

/-- The functions on a product of affine opens around the images of a point map flatly to its
stalk, and are the pushout of those on the factors. -/
theorem exists_isPushout_germ {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
    (H : IsPullback p.left q.left X.hom Y.hom) (z : Z.left) :
    ∃ (U : X.left.Opens) (E : Y.left.Opens) (_ : IsAffineOpen U) (_ : IsAffineOpen E)
      (hU : p.left z ∈ U) (hE : q.left z ∈ E),
      letI W : Z.left.Opens := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ E
      letI := (pullSection p (inf_le_left : W ≤ _)).toAlgebra
      letI := (pullSection q (inf_le_right : W ≤ _)).toAlgebra
      haveI : IsScalarTower k Γ(X.left, U) Γ(Z.left, W) :=
        .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
      haveI : IsScalarTower k Γ(Y.left, E) Γ(Z.left, W) :=
        .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
      Algebra.IsPushout k Γ(X.left, U) Γ(Y.left, E) Γ(Z.left, W) ∧
        (Z.left.presheaf.germ W z ⟨hU, hE⟩).hom.Flat := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p.left z ∈ (⊤ : X.left.Opens) from trivial)
  obtain ⟨E, hE, hyE, -⟩ := exists_isAffineOpen_mem_and_subset
    (show q.left z ∈ (⊤ : Y.left.Opens) from trivial)
  let W : Z.left.Opens := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ E
  let := (pullSection p (inf_le_left : W ≤ _)).toAlgebra
  let := (pullSection q (inf_le_right : W ≤ _)).toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(Z.left, W) :=
    .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
  have : IsScalarTower k Γ(Y.left, E) Γ(Z.left, W) :=
    .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
  have hW : IsAffineOpen W := by
    refine Scheme.Modules.isAffineOpen_preimage_inf_of_isPullback
      (g := Y.hom) (f := X.hom) H.flip U (fun W' hW' => ?_) E hE
    have : IsAffine (U : Scheme) := hU
    have : IsAffineHom (U.ι ≫ X.hom) := inferInstance
    have h := hW'.preimage (U.ι ≫ X.hom)
    rwa [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h
  have hiso := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := E) (UX := U) (UY := W)
    le_top le_top rfl (isAffineOpen_top _) hE hU
  have hpo := (isIso_pushoutSection_iff H le_top le_top (show W = _ from rfl)).1 hiso
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm
  refine ⟨U, E, hU, hE, hxU, hyE, CommRingCat.isPushout_iff_isPushout.1 <|
      hpo.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          ext x
          exact congrArg _ (e.inv_hom_id_apply x).symm)
        (by
          ext x
          exact congrArg _ (e.inv_hom_id_apply x).symm) rfl rfl, ?_⟩
  let := TopCat.Presheaf.algebra_section_stalk (U := W) Z.left.presheaf ⟨z, hxU, hyE⟩
  have := hW.isLocalization_stalk ⟨z, hxU, hyE⟩
  exact IsLocalization.flat (Z.left.presheaf.stalk z)
    (hW.primeIdealOf ⟨z, hxU, hyE⟩).asIdeal.primeCompl

/-- If near `z` the functions of `Z` are the pushout of those of `X` and `Y` along `p` and `q`,
the base change to `O_z` of a module of `Y` is flat over `X`. -/
theorem flat_stalk_baseChange_of_isPushout {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
    (q : Z ⟶ Y) {U : X.left.Opens} {E : Y.left.Opens} {W : Z.left.Opens} (hU : IsAffineOpen U)
    (hE : IsAffineOpen E) (hp : W ≤ p.left ⁻¹ᵁ U) (hq : W ≤ q.left ⁻¹ᵁ E) {z : Z.left} (hz : z ∈ W)
    (hpush :
      letI := (pullSection p hp).toAlgebra
      letI := (pullSection q hq).toAlgebra
      haveI : IsScalarTower k Γ(X.left, U) Γ(Z.left, W) :=
        .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
      haveI : IsScalarTower k Γ(Y.left, E) Γ(Z.left, W) :=
        .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
      Algebra.IsPushout k Γ(X.left, U) Γ(Y.left, E) Γ(Z.left, W))
    (hflat : (Z.left.presheaf.germ W z hz).hom.Flat) (N : Type u) [AddCommGroup N]
    [Module (Y.left.presheaf.stalk (q.left z)) N] :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    Module.Flat (X.left.presheaf.stalk (p.left z))
      (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)] N) := by
  let C := Z.left.presheaf.stalk z
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  let := TopCat.Presheaf.algebra_section_stalk X.left.presheaf ⟨p.left z, hp hz⟩
  let := TopCat.Presheaf.algebra_section_stalk Y.left.presheaf ⟨q.left z, hq hz⟩
  let := TopCat.Presheaf.algebra_section_stalk Z.left.presheaf ⟨z, hz⟩
  let gW := (Z.left.presheaf.germ W z hz).hom
  let := (pullSection p hp).toAlgebra
  let := (pullSection q hq).toAlgebra
  let : Algebra Γ(X.left, U) C := (gW.comp (pullSection p hp)).toAlgebra
  let : Algebra Γ(Y.left, E) C := (gW.comp (pullSection q hq)).toAlgebra
  have : IsScalarTower Γ(X.left, U) Γ(Z.left, W) C := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(Y.left, E) Γ(Z.left, W) C := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k Γ(X.left, U) Γ(Z.left, W) :=
    .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
  have : IsScalarTower k Γ(Y.left, E) Γ(Z.left, W) :=
    .of_algebraMap_eq fun c => (pullSection_algebraMap_eq _ _ c).symm
  have hsec : ∀ {T : Over (Spec (CommRingCat.of k))} (f : Z ⟶ T) {V : T.left.Opens}
      (h : W ≤ f.left ⁻¹ᵁ V) (a : Γ(T.left, V)), gW (pullSection f h a) =
        f.left.stalkMap z (T.left.presheaf.germ V (f.left z) (h hz) a) :=
    fun f V h a => by
      rw [Scheme.Hom.germ_stalkMap_apply]
      exact TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE h) z _ _
  have : IsScalarTower Γ(X.left, U) (X.left.presheaf.stalk (p.left z)) C :=
    .of_algebraMap_eq fun a => hsec p hp a
  have : IsScalarTower Γ(Y.left, E) (Y.left.presheaf.stalk (q.left z)) C :=
    .of_algebraMap_eq fun a => hsec q hq a
  have : Algebra.IsPushout k Γ(X.left, U) Γ(Y.left, E) Γ(Z.left, W) := hpush
  have : Module.Flat Γ(Z.left, W) C := hflat
  have := hU.isLocalization_stalk ⟨p.left z, hp hz⟩
  have := hE.isLocalization_stalk ⟨q.left z, hq hz⟩
  exact flat_tensor_localization k Γ(X.left, U) Γ(Y.left, E) Γ(Z.left, W)
    (hU.primeIdealOf ⟨p.left z, hp hz⟩).asIdeal.primeCompl
    (hE.primeIdealOf ⟨q.left z, hq hz⟩).asIdeal.primeCompl N

/-- **At a point of a product the base change of a module of the second factor is flat over the
first.** -/
theorem flat_stalk_baseChange_snd {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
    (H : IsPullback p.left q.left X.hom Y.hom) (z : Z.left) (N : Type u) [AddCommGroup N]
    [Module (Y.left.presheaf.stalk (q.left z)) N] :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    Module.Flat (X.left.presheaf.stalk (p.left z))
      (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)] N) := by
  obtain ⟨U, E, hU, hE, hxU, hyE, hpush, hflat⟩ := exists_isPushout_germ H z
  exact flat_stalk_baseChange_of_isPushout _ _ hU hE inf_le_left inf_le_right ⟨hxU, hyE⟩ hpush
    hflat N

/-- The projections of a product over the field form a cartesian square on schemes. -/
theorem isPullback_prod_left (X Y : Over (Spec (CommRingCat.of k))) :
    IsPullback (Limits.prod.fst : X ⨯ Y ⟶ X).left (Limits.prod.snd : X ⨯ Y ⟶ Y).left X.hom Y.hom :=
  by
    have h : ∀ T : Over (Spec (CommRingCat.of k)), (Over.mkIdTerminal.from T).left = T.hom :=
      fun T => (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from T))
    have H := (IsPullback.of_is_product' (Limits.prodIsProd X Y) Over.mkIdTerminal).map
      (Over.forget (Spec (CommRingCat.of k)))
    simp only [Over.forget_map, h] at H
    exact H

end Scheme

end LanglandsSatake
