/-
Extensions of the sheaves of an affine chart by a quasi-coherent module.
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ExtVanishing
import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom

/-!
# Extensions on an affine chart by a quasi-coherent D-module

On an affine open `U` with Noetherian differential operators the extensions of the sections
supported in `U` of a module `M` localising on `U` with finitely generated sections by a
quasi-coherent module `A` are those of the modules of sections.  The class of such `M` is closed
under the extensions that are exact on the sections over `U`.

## Main results

* `LanglandsSatake.nonempty_linearEquiv_ext_supported`: the comparison.
* `LanglandsSatake.isChartModule_middle`: the middle term of an extension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens}

section Middle

variable {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}

omit [CharZero k] in
/-- In a short exact sequence a section killed by the second map comes from the first. -/
theorem exists_sectionsMapLinear_eq_of_shortExact (hS : S.ShortExact) (V : X.left.Opens)
    (s : sectionsModule X S.X₂ V) (hs : sectionsMapLinear S.g V s = 0) :
    ∃ s', sectionsMapLinear S.f V s' = s :=
  have := hS.mono_f
  (ShortComplex.moduleCat_exact_iff _).1
    (hS.exact.map_of_mono_of_preservesKernel (sectionsAt V) inferInstance inferInstance) s hs

omit [CharZero k] in
/-- The first map of a short exact sequence is injective on sections. -/
theorem injective_sectionsMapLinear_of_shortExact (hS : S.ShortExact) (V : X.left.Opens) :
    Function.Injective (sectionsMapLinear S.f V) :=
  have := hS.mono_f
  (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((sectionsAt V).map S.f)))

omit [CharZero k] in
/-- The composite of a short complex vanishes on sections. -/
theorem sectionsMapLinear_shortComplex_zero (V : X.left.Opens) (s : sectionsModule X S.X₁ V) :
    sectionsMapLinear S.g V (sectionsMapLinear S.f V s) = 0 := by
  have h : (sectionsAt V).map S.f ≫ (sectionsAt V).map S.g = 0 := by
    rw [← Functor.map_comp, S.zero, Functor.map_zero]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) s

omit [CharZero k] in
/-- The middle term lifts sections from a basic open, up to a power. -/
theorem exists_lift_middle (hS : S.ShortExact)
    (hsurj : Function.Surjective (sectionsMapLinear S.g U))
    (h₁ : ((forgetAction X).obj S.X₁).IsLocalizingOn U)
    (h₃ : ((forgetAction X).obj S.X₃).IsLocalizingOn U) (g : Γ(X.left, U))
    (y : sectionsModule X S.X₂ (X.left.basicOpen g)) :
    ∃ (j : ℕ) (t : sectionsModule X S.X₂ U),
      restrictModule X S.X₂ (X.left.basicOpen_le g) t =
        mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y := by
  have e₁ := exists_lift_of_isLocalizingOn U h₃ g (sectionsMapLinear S.g (X.left.basicOpen g) y)
  obtain ⟨j, a, ha⟩ := e₁
  obtain ⟨t, ht⟩ := hsurj a
  let y' : sectionsModule X S.X₂ (X.left.basicOpen g) :=
    mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y
  have h₀ : sectionsMapLinear S.g (X.left.basicOpen g)
      (restrictModule X S.X₂ (X.left.basicOpen_le g) t - y') = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.2 ((restrictModule_sectionsMapLinear S.g _ t).symm.trans
      ((congrArg _ ht).trans (ha.trans (sectionsMapLinear_smul S.g _ _ y).symm))))
  obtain ⟨z, hz⟩ := exists_sectionsMapLinear_eq_of_shortExact hS _ _ h₀
  have e₂ := exists_lift_of_isLocalizingOn U h₁ g z
  obtain ⟨i, b, hb⟩ := e₂
  refine ⟨i + j, mulOn X U (g ^ i) • t - sectionsMapLinear S.f U b, ?_⟩
  have h₁' : restrictModule X S.X₂ (X.left.basicOpen_le g) (sectionsMapLinear S.f U b) =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) •
        (restrictModule X S.X₂ (X.left.basicOpen_le g) t - y') :=
    (restrictModule_sectionsMapLinear S.f _ b).trans ((congrArg _ hb).trans
      ((sectionsMapLinear_smul S.f _ _ z).trans (congrArg _ hz)))
  refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) (restrictModule_mulOn_pow_smul U _ g i t)
    h₁').trans ?_)
  refine (smul_sub _ _ _).symm.trans ?_
  refine (congrArg _ (sub_sub_cancel _ _)).trans ?_
  exact (mulOn_smul_smul _ _ _ _).trans (congrArg (fun a => mulOn X _ a • y) (pow_add _ _ _).symm)

omit [CharZero k] in
/-- The middle term has the torsion of a localisation. -/
theorem exists_torsion_middle (hS : S.ShortExact)
    (h₁ : ((forgetAction X).obj S.X₁).IsLocalizingOn U)
    (h₃ : ((forgetAction X).obj S.X₃).IsLocalizingOn U) (g : Γ(X.left, U))
    (t : sectionsModule X S.X₂ U) (ht : restrictModule X S.X₂ (X.left.basicOpen_le g) t = 0) :
    ∃ j : ℕ, mulOn X U (g ^ j) • t = 0 := by
  have e₁ := exists_torsion_of_isLocalizingOn U h₃ g (sectionsMapLinear S.g U t)
    ((restrictModule_sectionsMapLinear S.g _ t).trans ((congrArg _ ht).trans (map_zero _)))
  obtain ⟨i, hi⟩ := e₁
  obtain ⟨s, hs⟩ := exists_sectionsMapLinear_eq_of_shortExact hS U (mulOn X U (g ^ i) • t)
    ((sectionsMapLinear_smul S.g U _ t).trans hi)
  have hs0 : restrictModule X S.X₁ (X.left.basicOpen_le g) s = 0 :=
    injective_sectionsMapLinear_of_shortExact hS _
      ((restrictModule_sectionsMapLinear S.f _ s).symm.trans ((congrArg _ hs).trans
        ((restrictModule_mulOn_pow_smul U _ g i t).trans ((congrArg _ ht).trans
          ((smul_zero _).trans (map_zero _).symm)))))
  have e₂ := exists_torsion_of_isLocalizingOn U h₁ g s hs0
  obtain ⟨j, hj⟩ := e₂
  refine ⟨j + i, ?_⟩
  refine (congrArg (fun a => mulOn X U a • t) (pow_add g j i)).trans ?_
  refine (mulOn_smul_smul _ _ _ _).symm.trans ?_
  exact (congrArg _ hs.symm).trans ((sectionsMapLinear_smul S.f U _ s).symm.trans
    ((congrArg _ hj).trans (map_zero _)))

omit [CharZero k] in
/-- The middle term of an extension exact on the sections over an open is a chart module there if
the outer terms are. -/
theorem isChartModule_middle (hS : S.ShortExact)
    (hsurj : Function.Surjective (sectionsMapLinear S.g U))
    (h₁ : IsChartModule U S.X₁) (h₃ : IsChartModule U S.X₃) : IsChartModule U S.X₂ := by
  refine ⟨isLocalizingOn_of_mulOn U (exists_lift_middle hS hsurj h₁.1 h₃.1)
    (exists_torsion_middle hS h₁.1 h₃.1), ?_⟩
  have h₁' : Module.Finite (differentialOperatorsOn X U) (sectionsModule X S.X₁ U) := h₁.2
  have h₃' : Module.Finite (differentialOperatorsOn X U) (sectionsModule X S.X₃ U) := h₃.2
  have h₂ : Module.Finite (differentialOperatorsOn X U) (sectionsModule X S.X₂ U) :=
    Module.Finite.of_exact (M := sectionsModule X S.X₁ U) (P := sectionsModule X S.X₃ U)
      (fun s => ⟨exists_sectionsMapLinear_eq_of_shortExact hS U s, by
        rintro ⟨s', rfl⟩
        exact sectionsMapLinear_shortComplex_zero U s'⟩) hsurj
  exact h₂

end Middle

omit [CharZero k] in
/-- A map bijective on the sections inside an open carries chart modules back to its source. -/
theorem isChartModule_of_bijective {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hf : ∀ V ≤ U, Function.Bijective (sectionsMapLinear f V))
    (hN : IsChartModule U N) : IsChartModule U M := by
  have := hN.2
  refine ⟨isLocalizingOn_of_mulOn U (fun g y => ?_) (fun g t ht => ?_),
    Module.Finite.equiv (LinearEquiv.ofBijective _ (hf U le_rfl)).symm⟩
  · have e₁ := exists_lift_of_isLocalizingOn U hN.1 g (sectionsMapLinear f _ y)
    obtain ⟨j, t, ht⟩ := e₁
    obtain ⟨t', rfl⟩ := (hf U le_rfl).2 t
    exact ⟨j, t', (hf _ (X.left.basicOpen_le g)).1
      ((restrictModule_sectionsMapLinear f _ t').symm.trans
        (ht.trans (sectionsMapLinear_smul f _ _ y).symm))⟩
  · have e₁ := exists_torsion_of_isLocalizingOn U hN.1 g (sectionsMapLinear f U t)
      ((restrictModule_sectionsMapLinear f _ t).trans ((congrArg _ ht).trans (map_zero _)))
    obtain ⟨j, hj⟩ := e₁
    exact ⟨j, (hf U le_rfl).1 ((sectionsMapLinear_smul f U _ t).trans
      (hj.trans (map_zero _).symm))⟩

/-- An isomorphism of the sources gives one of the extensions. -/
def extSourceEquiv (k : Type*) [CommRing k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [HasExt C] {M M' : C} (e : M ≅ M') (A : C) (i : ℕ) : Ext M' A i ≃ₗ[k] Ext M A i :=
  LinearEquiv.ofLinearMap ((Ext.mk₀ e.hom).precompOfLinear k A (zero_add i))
    ((Ext.mk₀ e.inv).precompOfLinear k A (zero_add i))
    (LinearMap.ext fun x => by simp)
    (LinearMap.ext fun x => by simp)

/-- An isomorphism of the targets gives one of the extensions. -/
def extTargetEquiv (k : Type*) [CommRing k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [HasExt C] {A A' : C} (e : A ≅ A') (M : C) (i : ℕ) : Ext M A i ≃ₗ[k] Ext M A' i :=
  LinearEquiv.ofLinearMap ((Ext.mk₀ e.hom).postcompOfLinear k M (add_zero i))
    ((Ext.mk₀ e.inv).postcompOfLinear k M (add_zero i))
    (LinearMap.ext fun x => by simp)
    (LinearMap.ext fun x => by simp)

/-- Isomorphic objects on both sides of a comparison of extensions. -/
private theorem nonempty_linearEquiv_ext_of_iso (k : Type*) [Field k] {C D : Type*} [Category* C]
    [Abelian C] [Linear k C] [HasExt.{u} C] [Category* D] [Abelian D] [Linear k D] [HasExt.{u} D]
    {M M' A : C} {N B B' : D} {i : ℕ}
    (h : Nonempty (Ext.{u} M' A (0 + i) ≃ₗ[k] Ext.{u} N B i)) (e : M' ≅ M) (e' : B ≅ B') :
    Nonempty (Ext.{u} M A i ≃ₗ[k] Ext.{u} N B' i) := by
  rw [Nat.zero_add] at h
  exact h.map fun h => (extSourceEquiv k e A i).trans (h.trans (extTargetEquiv k e' N i))

variable [Smooth X.hom] [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing (differentialOperatorsOn X U)]

/-- On an affine open the extensions of the supported sections of a chart module by a
quasi-coherent module are those of the modules of sections. -/
theorem nonempty_linearEquiv_ext_supported (hU : IsAffineOpen U)
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) (i : ℕ) :
    Nonempty (Ext.{u} (sectionsSupportedIn M U) A i ≃ₗ[k]
      Ext.{u} ((sectionsAt U).obj M) ((sectionsAt U).obj A) i) := by
  have hgen : ∀ q, q ≠ 0 → Subsingleton (Ext.{u}
      ((LanglandsStatement.extendByZero U.isOpen.isLocallyClosed).obj
        (freeOn (differentialOperatorSheaf X) U)) A q) := fun q hq => by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    have := Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
      (structureToDifferentialOperatorSheaf X) hU A hA p
    exact Semipurity.subsingleton_localExt_of_subset subset_rfl
  exact nonempty_linearEquiv_ext_of_iso k ((chartConcentration (k := k) U U.isOpen.isLocallyClosed
    A 0 hU subset_rfl hgen).nonempty_linearEquiv i M hM) (extendByZeroIsoSectionsSupportedIn U M)
      (sectionsIso_localExtModule A U)

end LanglandsSatake

end
