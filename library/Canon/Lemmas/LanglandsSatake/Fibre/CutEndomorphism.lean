/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.LanglandsSatake.Fibre.LocalisationStalk
import Canon.Lemmas.LanglandsSatake.Fibre.TorsionDerivative
import Canon.Lemmas.LanglandsSatake.VectorFieldCalculus
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Tactic.Clean
import Mathlib.Util.TermReduce

/-!
# The cut of the functions is a universal class

Let a vector field with `v s = 1` exist near every zero of `s`. The extension of `O` by the
operators killing `1` has a germ over `1` that `v` carries to the germ of `(v s) / s`. So a map
out of `O ⊗ (O[1/s]/O)` to a torsion module is zero as soon as it kills the cut class of `O`. If
one class has the universal property among torsion modules, the cut of `O` is that class followed
by an endomorphism, onto by this criterion, hence bijective on stalks: the cut has it too.

## Main results

* `LanglandsSatake.eq_zero_of_cut_comp_eq_zero`
* `LanglandsSatake.bijective_cut_comp_of_universal`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules Abelian

open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

/-- A functor that preserves epimorphisms kills the quotients of what it kills. -/
private theorem isZero_obj_of_epi {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesEpimorphisms] {A B : C} (f : A ⟶ B) [Epi f] (h : IsZero (F.obj A)) :
    IsZero (F.obj B) :=
  h.of_epi (F.map f)

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {x : X.left}

/-- Maps of D-modules commute on stalks with germs of operators. -/
theorem stalkLinearMap_operatorGerm_smul {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) {U : X.left.Opens} (hx : x ∈ U) (v : differentialOperatorsOn X U)
    (t : StalkModule X M x) :
    stalkLinearMap f x (operatorGerm X x hx v • t) =
      operatorGerm X x hx v • (show StalkModule X N x from stalkLinearMap f x t) :=
  map_smul ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map f.val).hom
    (operatorGerm X x hx v) t

/-- Maps of D-modules on stalks compose. -/
theorem stalkLinearMap_comp_apply {M N P : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (g : N ⟶ P) (t : StalkModule X M x) :
    stalkLinearMap (f ≫ g) x t = stalkLinearMap g x (stalkLinearMap f x t) :=
  ConcreteCategory.congr_hom ((stalkAb (differentialOperatorSheaf X) x).map_comp f g) t

/-- The germ of `1` from any open. -/
theorem stalkOne_eq_moduleGerm {U : X.left.Opens} (hx : x ∈ U) :
    stalkOne X x = moduleGerm (structureModule X).val U x hx
      (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))) := by
  refine (moduleGerm_restrict X (structureModule X) x (V := ⊤) trivial (le_top : U ≤ ⊤) hx
    (1 : Γ(X.left, ⊤))).symm.trans ?_
  exact congrArg _ (map_one (restrictSections X (le_top : U ≤ ⊤)))

variable (s : Γ(X.left, ⊤))

section Field

variable {U : X.left.Opens} {v : differentialOperatorsOn X U} (hv : IsVectorField v)
  (hvs : v.1 ⟨U, le_rfl⟩ (restrictSections X (le_top : U ≤ ⊤) s) = 1) (hx : x ∈ U)

/-- Two operations given on germs by operations that commute up to the identity do so too. -/
private theorem apply_apply_eq_add_of_germ {A T : Type*} [AddMonoid A] [AddMonoid T] (g : A →+ T)
    {c D : T → T} {α δ : A → A} (hc : ∀ m, c (g m) = g (α m)) (hD : ∀ m, D (g m) = g (δ m)) {m : A}
    (h : δ (α m) = m + α (δ m)) : D (c (g m)) = g m + c (D (g m)) := by
  rw [hc, hD, h, map_add, hD, hc]

omit hv hvs in
/-- The function `1` acts as the identity. -/
private theorem functionSMul_one (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (m : DSections M U) : functionSMul M 1 m = m :=
  (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op U) => P • m)
    (map_one (mulOn X U))).trans (one_smul _ m)

include hv hvs in
/-- A vector field with `v s = 1` commutes with `s` up to the identity. -/
theorem operatorGerm_smul_cutGerm_smul {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (t : StalkModule X M x) :
    operatorGerm X x hx v • (cutGerm s x • t) =
      t + cutGerm s x • (show StalkModule X M x from operatorGerm X x hx v • t) := by
  obtain ⟨U₀, hx₀, m₀, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) t
  have hxW : x ∈ U₀ ⊓ U := ⟨hx₀, hx⟩
  have hs : cutGerm s x = X.left.presheaf.germ (U₀ ⊓ U) x hxW
      (restrictSections X (le_top : U₀ ⊓ U ≤ ⊤) s) :=
    (TopCat.Presheaf.germ_res_apply X.left.presheaf
      (homOfLE (le_top : U₀ ⊓ U ≤ ⊤)) x hxW s).symm
  have hva : (restrictOperators X (inf_le_right : U₀ ⊓ U ≤ U) v).1 ⟨U₀ ⊓ U, le_rfl⟩
      (restrictSections X (le_top : U₀ ⊓ U ≤ ⊤) s) = 1 := by
    have h := v.2.1 ⟨U, le_rfl⟩ ⟨U₀ ⊓ U, inf_le_right⟩ inf_le_right
      (restrictSections X (le_top : U ≤ ⊤) s)
    rw [restrictSections_restrictSections, hvs, map_one] at h
    exact h.symm
  rw [← DerivedTensor.moduleGerm_res (inf_le_left : U₀ ⊓ U ≤ U₀) hxW m₀, hs,
    ← operatorGerm_restrict X x hx (inf_le_right : U₀ ⊓ U ≤ U) hxW v]
  refine apply_apply_eq_add_of_germ (moduleGerm M.val (U₀ ⊓ U) x hxW)
    (D := fun t => operatorGerm X x hxW (restrictOperators X (inf_le_right : U₀ ⊓ U ≤ U) v) • t)
    (germ_smul_moduleGerm M hxW _) (fun n => (DerivedTensor.moduleGerm_smul hxW _ n).symm)
    ((operatorSMul_functionSMul (hv.restrict inf_le_right) _ _).trans ?_)
  rw [hva, functionSMul_one]
  rfl

include hv in
/-- A vector field kills the germ of `1`. -/
theorem operatorGerm_smul_stalkOne : operatorGerm X x hx v • stalkOne X x = 0 := by
  rw [stalkOne_eq_moduleGerm hx]
  refine (DerivedTensor.moduleGerm_smul hx _ _).symm.trans ((congrArg _ ?_).trans (map_zero _))
  exact (by simpa using hv ⟨U, le_rfl⟩ 1 1 : v.1 ⟨U, le_rfl⟩ 1 = 0)

variable [CharZero k]

include hv hvs in
/-- The logarithm of `s` on `v` is `1 / s`. -/
theorem cutGerm_smul_logLocal (hP : v ∈ augmentationSections X U) :
    cutGerm s x • (show StalkModule X (localFunctions s) x from
        moduleGerm (localFunctions s).val U x hx ((logLocal s).val.app (op U)
          (show (augmentationIdeal X).val.obj (op U) from (⟨v, hP⟩ : augmentationSections X U)))) =
      stalkLinearMap (localFunctionsUnit s) x (stalkOne X x) := by
  rw [stalkOne_eq_moduleGerm hx, stalkLinearMap_germ, ← pow_one (cutGerm s x)]
  refine (pow_cutGerm_smul s hx 1 _).trans (congrArg _ ?_)
  refine eq_of_restrict_affine (W := X.left.basicOpen s ⊓ U) fun V hV => ?_
  change restrictSections X hV (localValue s _) = restrictSections X hV (localValue s _)
  rw [functionOperator_smul_localFunctions, map_mul, pow_one, restrict_logLocal]
  refine Eq.trans ?_ (congrArg (restrictSections X hV)
    (map_one (restrictSections X (inf_le_right : X.left.basicOpen s ⊓ U ≤ U)))).symm
  rw [map_one, logValue, logDerivative_of_leibniz _ _ fun a b =>
    hv ⟨V.1, hV.trans inf_le_right⟩ a b]
  have hg : (↑(cutUnit s (hV.trans inf_le_left)) : Γ(X.left, V.1)) =
      restrictSections X (le_top : V.1 ≤ ⊤) s := IsUnit.unit_spec _
  have hvg : v.1 ⟨V.1, hV.trans inf_le_right⟩ (restrictSections X (le_top : V.1 ≤ ⊤) s) = 1 := by
    have h := v.2.1 ⟨U, le_rfl⟩ ⟨V.1, hV.trans inf_le_right⟩ (hV.trans inf_le_right)
      (restrictSections X (le_top : U ≤ ⊤) s)
    rw [restrictSections_restrictSections, hvs, map_one] at h
    exact h.symm
  rw [restrictSections_restrictSections, restrictSections_restrictSections, coe_operatorAt, hg,
    hvg, mul_one, ← hg, Units.mul_inv]

variable [Smooth X.hom]

include hv hvs in
/-- **The germ of the logarithm.** A germ over `1` of the extension of `O` that `v` carries to the
germ of `1 / s`. -/
theorem exists_logGerm :
    ∃ (ê : StalkModule X ((localisationExtension s).obj (structureModule X)) x)
      (y : StalkModule X ((localisation s).obj (structureModule X)) x),
      stalkLinearMap ((localisationInclusion s).app (structureModule X)) x y =
          operatorGerm X x hx v • ê ∧
        cutGerm s x • y =
          stalkLinearMap ((localisationUnit s).app (structureModule X)) x
            (stalkOne X x) := zeta% clean% by
  have hP : v ∈ augmentationSections X U := fun W => by simpa using hv W 1 1
  let P : (augmentationIdeal X).val.obj (op U) := (⟨v, hP⟩ : augmentationSections X U)
  let inl' := localExtensionInclusion s
  let inr' : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ localExtension s :=
    pushout.inr (logLocal s) (augmentationInclusion X)
  let one : StalkModule X (SheafOfModules.unit (differentialOperatorSheaf X)) x :=
    moduleGerm (SheafOfModules.unit (differentialOperatorSheaf X)).val U x hx
      (show (differentialOperatorSheaf X).obj.obj (op U) from 1)
  let ε : StalkModule X (localExtension s) x := stalkLinearMap inr' x one
  let lam : StalkModule X (localFunctions s) x :=
    moduleGerm (localFunctions s).val U x hx ((logLocal s).val.app (op U) P)
  have hε : operatorGerm X x hx v • ε = stalkLinearMap inl' x lam := by
    refine (stalkLinearMap_operatorGerm_smul inr' hx v one).symm.trans ?_
    have h : operatorGerm X x hx v • one =
        moduleGerm (SheafOfModules.unit (differentialOperatorSheaf X)).val U x hx
          ((augmentationInclusion X).val.app (op U) P) :=
      (DerivedTensor.moduleGerm_smul hx _ _).symm.trans
        (congrArg _ (mul_one (show (differentialOperatorSheaf X).obj.obj (op U) from v)))
    refine (congrArg (stalkLinearMap inr' x) h).trans ((stalkLinearMap_germ inr' hx _).trans ?_)
    refine Eq.trans ?_ (stalkLinearMap_germ inl' hx _).symm
    exact congrArg (fun f : augmentationIdeal X ⟶ localExtension s =>
      moduleGerm (localExtension s).val U x hx (f.val.app (op U) P))
      (pushout.condition (f := logLocal s) (g := augmentationInclusion X)).symm
  refine ⟨tensorStalkEquiv (structureModule X) (localExtension s) x (stalkOne X x ⊗ₜ ε),
    tensorStalkEquiv (structureModule X) (localFunctions s) x (stalkOne X x ⊗ₜ lam), ?_, ?_⟩
  · refine (tensorStalkEquiv_map_right (structureModule X) inl' x _).trans ?_
    refine Eq.trans ?_
      (operatorGerm_smul_tensorStalkMap (structureModule X) (localExtension s) hv hx _ _).symm
    rw [operatorGerm_smul_stalkOne hv hx, TensorProduct.zero_tmul, zero_add, LinearMap.lTensor_tmul]
    exact congrArg (fun q => tensorStalkEquiv (structureModule X) (localExtension s) x
      (stalkOne X x ⊗ₜ q)) hε.symm
  · refine (map_smul_tensorStalkEquiv _ _ x _ _).symm.trans ?_
    refine Eq.trans ?_ (stalkAb_map_localisationUnit s x (K := structureModule X) _).symm
    rw [← TensorProduct.tmul_smul]
    refine congrArg (fun q => tensorStalkEquiv (structureModule X) (localFunctions s) x
      (stalkOne X x ⊗ₜ q)) ((cutGerm_smul_logLocal s hv hvs hx hP).trans ?_)
    exact congrArg (stalkLinearMap (localFunctionsUnit s) x)
      (one_smul (X.left.presheaf.stalk x) (stalkOne X x)).symm

end Field

variable [CharZero k]

/-- Non-zero integers act bijectively on stalks. -/
theorem bijective_nsmul_stalk (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {n : ℕ}
    (hn : n ≠ 0) : Function.Bijective fun t : StalkModule X M x => n • t := by
  have h : IsUnit (n : X.left.presheaf.stalk x) := by
    have := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn : (n : k) ≠ 0)).map
      ((X.left.presheaf.germ ⊤ x trivial).hom.comp (algebraMap k Γ(X.left, ⊤)))
    rwa [map_natCast] at this
  obtain ⟨a, ha⟩ := h
  refine Function.bijective_iff_has_inverse.2 ⟨fun t => (↑a⁻¹ : X.left.presheaf.stalk x) • t,
    fun t => ?_, fun t => ?_⟩
  · change (↑a⁻¹ : X.left.presheaf.stalk x) • n • t = t
    rw [← Nat.cast_smul_eq_nsmul (X.left.presheaf.stalk x) n t, ← ha, smul_smul, a.inv_mul,
      one_smul]
  · change n • (↑a⁻¹ : X.left.presheaf.stalk x) • t = t
    rw [← Nat.cast_smul_eq_nsmul (X.left.presheaf.stalk x) n, ← ha, smul_smul, a.mul_inv,
      one_smul]

variable [Smooth X.hom] [Mono ((localisationUnit s).app (structureModule X))]

/-- The germs of the cut of `O` killed by `s` are the multiples of that of `1 / s`. -/
theorem exists_smul_eq_of_cutGerm_smul_eq_zero
    {y : StalkModule X ((localisation s).obj (structureModule X)) x}
    (hy : cutGerm s x • y =
      stalkLinearMap ((localisationUnit s).app (structureModule X)) x (stalkOne X x))
    {c : StalkModule X ((cutTarget s).obj (structureModule X)) x} (hc : cutGerm s x • c = 0) :
    ∃ a : X.left.presheaf.stalk x,
      c = a • stalkLinearMap ((cutProjection s).app (structureModule X)) x y := by
  let u := stalkLinearMap ((localisationUnit s).app (structureModule X)) x
  let q := stalkLinearMap ((cutProjection s).app (structureModule X)) x
  have hS := (shortExact_cutSequence s (K := structureModule X)).map_of_exact
    (stalkAb (differentialOperatorSheaf X) x)
  obtain ⟨y', rfl⟩ : ∃ y', q y' = c := (AddCommGrpCat.epi_iff_surjective _).1 hS.epi_g c
  have hex : Function.Exact u q := (ShortComplex.ab_exact_iff_function_exact _).1 hS.exact
  obtain ⟨t, ht⟩ := (hex _).1 ((map_smul q (cutGerm s x) y').trans hc)
  obtain ⟨b, rfl⟩ := (stalkStructureEquiv X x).surjective t
  refine ⟨b, (congrArg q ?_).trans (map_smul q b y)⟩
  refine (bijective_cutGerm_smul_localisation s x).1 ?_
  change cutGerm s x • y' = cutGerm s x • b • y
  rw [smul_comm, hy, ← ht]
  exact map_smul u b (stalkOne X x)

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (hv : ∀ x : X.left, IsUnit (cutGerm s x) ∨ ∃ (U : X.left.Opens) (v : differentialOperatorsOn X U),
    x ∈ U ∧ IsVectorField v ∧
      v.1 ⟨U, le_rfl⟩ (restrictSections X (le_top : U ≤ ⊤) s) = 1)

include hv in
/-- **A map killing the cut of `O` is zero**, into a torsion module. -/
theorem eq_zero_of_cut_comp_eq_zero {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : IsZero ((localisation s).obj N)) (ψ : (cutTarget s).obj (structureModule X) ⟶ N)
    (h : (cut s (structureModule X)).comp (Ext.mk₀ ψ) (add_zero 1) = 0) : ψ = 0 := by
  rw [cut, cutClass, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀] at h
  obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁
    (shortExact_localisationSequence s (structureModule X)) _ _ (add_zero 1) h
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 g
  rw [Ext.mk₀_comp_mk₀] at hg
  have hg' := (Ext.mk₀_bijective _ _).1 hg
  have htC := (isZero_localisation_obj_iff s).1
    (isZero_localisation_cutTarget s (structureModule X))
  have htN := (isZero_localisation_obj_iff s).1 hN
  refine hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun z => ?_
  rw [Functor.map_zero]
  change stalkLinearMap ψ x z = 0
  rcases hv x with hu | ⟨U, v, hx, hvf, hvs⟩
  · obtain ⟨n, hn⟩ := htC x z
    rw [(hu.pow n).smul_eq_zero.1 hn, map_zero]
  · obtain ⟨ê, y, hiy, hy⟩ := exists_logGerm s hvf hvs hx
    let D := operatorGerm X x hx v
    let c := stalkLinearMap g x ê
    let q := stalkLinearMap ((cutProjection s).app (structureModule X)) x
    have hD : D • c = stalkLinearMap ψ x (q y) := by
      refine (stalkLinearMap_operatorGerm_smul g hx v ê).symm.trans ?_
      rw [← hiy, ← stalkLinearMap_comp_apply, ← stalkLinearMap_comp_apply]
      exact congrArg (fun f : (localisation s).obj (structureModule X) ⟶ N =>
        stalkLinearMap f x y) hg'
    have hq : cutGerm s x • q y = 0 := by
      rw [← map_smul, hy, ← stalkLinearMap_comp_apply, localisationUnit_comp_cutQuotient]
      exact ConcreteCategory.congr_hom
        ((stalkAb (differentialOperatorSheaf X) x).map_zero _ _) _
    have hc : c = 0 := eq_zero_of_smul_derivative_eq_zero (cutGerm s x)
      (δ := DistribSMul.toAddMonoidHom (StalkModule X N x) D)
      (operatorGerm_smul_cutGerm_smul s hvf hvs hx) (fun _ hn => bijective_nsmul_stalk N hn)
      (htN x c) (show cutGerm s x • D • c = 0 by rw [hD, ← map_smul, hq, map_zero])
    rw [hc, smul_zero] at hD
    refine map_eq_zero_of_torsion (cutGerm s x)
      (δ := DistribSMul.toAddMonoidHom
        (StalkModule X ((cutTarget s).obj (structureModule X)) x) D)
      (δ' := DistribSMul.toAddMonoidHom (StalkModule X N x) D)
      (operatorGerm_smul_cutGerm_smul s hvf hvs hx) (operatorGerm_smul_cutGerm_smul s hvf hvs hx)
      (fun _ hn => bijective_nsmul_stalk N hn) (stalkLinearMap ψ x).toAddMonoidHom
      (map_smul (stalkLinearMap ψ x) (cutGerm s x)) (stalkLinearMap_operatorGerm_smul ψ hx v)
      (fun b hb => ?_) (htC x z)
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_cutGerm_smul_eq_zero s hy hb
    exact (map_smul (stalkLinearMap ψ x) a _).trans ((congrArg (a • ·) hD.symm).trans (smul_zero a))

include hv in
/-- **The cut of `O` is universal among torsion modules as soon as some class is.** -/
theorem bijective_cut_comp_of_universal
    (e : Ext.{w} (structureModule X) ((cutTarget s).obj (structureModule X)) 1)
    (heC : Function.Surjective fun f : Ext.{w} ((cutTarget s).obj (structureModule X))
      ((cutTarget s).obj (structureModule X)) 0 => e.comp f (add_zero 1))
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {n : ℕ}
    (he : Function.Bijective fun f : Ext.{w} ((cutTarget s).obj (structureModule X)) N n =>
      e.comp f (add_comm 1 n)) :
    Function.Bijective fun f : Ext.{w} ((cutTarget s).obj (structureModule X)) N n =>
      (cut s (structureModule X)).comp f (add_comm 1 n) := by
  obtain ⟨f₀, hf₀⟩ := heC (cut s (structureModule X))
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 f₀
  have hC := isZero_localisation_cutTarget s (structureModule X)
  have : Epi φ := Preadditive.epi_of_isZero_cokernel φ <| by
    have hπ : cokernel.π φ = 0 := eq_zero_of_cut_comp_eq_zero s hv
      (isZero_obj_of_epi (localisation s) (cokernel.π φ) hC) _ <| by
        rw [← hf₀, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, cokernel.condition,
          Ext.mk₀_zero, Ext.comp_zero]
    exact IsZero.of_epi_eq_zero (cokernel.π φ) hπ
  have htC := (isZero_localisation_obj_iff s).1 hC
  have : IsIso φ := isIso_of_stalkAb _ fun x => (ConcreteCategory.isIso_iff_bijective _).2 <| by
    have hsurj : Function.Surjective (stalkLinearMap φ x) := (AddCommGrpCat.epi_iff_surjective _).1
      ((stalkAb (differentialOperatorSheaf X) x).map_epi φ)
    change Function.Bijective (stalkLinearMap φ x)
    rcases hv x with hu | ⟨U, v, hx, hvf, hvs⟩
    · have h0 : ∀ c : StalkModule X ((cutTarget s).obj (structureModule X)) x, c = 0 := fun c =>
        (hu.pow (htC x c).choose).smul_eq_zero.1 (htC x c).choose_spec
      exact ⟨fun a b _ => (h0 a).trans (h0 b).symm, hsurj⟩
    · obtain ⟨ê, y, -, hy⟩ := exists_logGerm s hvf hvs hx
      refine bijective_of_surjective_torsion (cutGerm s x)
        (δ := DistribSMul.toAddMonoidHom
          (StalkModule X ((cutTarget s).obj (structureModule X)) x) (operatorGerm X x hx v))
        (operatorGerm_smul_cutGerm_smul s hvf hvs hx) (fun _ hn => bijective_nsmul_stalk _ hn)
        (stalkLinearMap φ x).toAddMonoidHom (map_smul (stalkLinearMap φ x) (cutGerm s x))
        (stalkLinearMap_operatorGerm_smul φ hx v) hsurj (htC x) (map_smul (stalkLinearMap φ x))
        ?_ fun c hc => exists_smul_eq_of_cutGerm_smul_eq_zero s hy hc
      rw [← map_smul, hy, ← stalkLinearMap_comp_apply, localisationUnit_comp_cutQuotient]
      exact ConcreteCategory.congr_hom
        ((stalkAb (differentialOperatorSheaf X) x).map_zero _ _) _
  have hpre : Function.Bijective fun f : Ext.{w} ((cutTarget s).obj (structureModule X)) N n =>
      (Ext.mk₀ φ).comp f (zero_add n) :=
    Function.bijective_iff_has_inverse.2 ⟨fun f => (Ext.mk₀ (inv φ)).comp f (zero_add n),
      fun f => by simp only [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp],
      fun f => by simp only [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_)) (he.comp hpre)
  change e.comp ((Ext.mk₀ φ).comp f (zero_add n)) (add_comm 1 n) = _
  rw [← hf₀, Ext.comp_assoc_of_second_deg_zero]

end LanglandsSatake

end
