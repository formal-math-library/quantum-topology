/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.LanglandsSatake.Fibre.PartRetractionClass
import Canon.Lemmas.LanglandsSatake.Fibre.RetractionCompatibility

/-!
# Classes of smooth retractions

Let `s : B ⟶ V` be a closed immersion of codimension `c` and `r` a smooth retraction of `s`. There
are natural classes `σ_M ∈ Ext^c(r^* M, s_* M)` through which every class of `s_* M` out of `O_V`
factors uniquely, and below the degree `c` there are no such classes. The classes of two retractions
differ by an endomorphism of `O_B`.

## Main results

* `LanglandsSatake.ext_pushforward_eq_zero`: no classes below the codimension.
* `LanglandsSatake.exists_retractionClass_self`: the classes of a retraction.
* `LanglandsSatake.exists_endomorphism_comp_eq`: two retractions.
-/

noncomputable section

universe w w₁ w₂ u

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.Abelian TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

section Abstract

variable {B : Type*} [Category B] [Abelian B] [HasExt.{w₁} B] [EnoughInjectives B]
  {V : Type*} [Category V] [Abelian V] [HasExt.{w₂} V]
  (R : B ⥤ V) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (I : B ⥤ V) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  (J : B ⥤ B) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]

omit [EnoughInjectives B] in
/-- Natural universal classes for a functor `J` isomorphic to the identity give such classes for the
identity. -/
theorem exists_universal_of_iso_id (θ : J ≅ 𝟭 B) {OB : B} {d : ℕ}
    (σ : ∀ M, Ext.{w₂} (R.obj (J.obj M)) (I.obj M) d)
    (hσ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R.map (J.map f))).comp (σ N) (zero_add d) =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hσs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      ((hS.extClass.mapExactFunctor J).mapExactFunctor R).comp (σ S.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (σ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (hσb : ∀ (M : B) (m l : ℕ) (h : m + d = l), Function.Bijective
      fun z : Ext.{w₁} OB (J.obj M) m => (z.mapExactFunctor R).comp (σ M) h) :
    ∃ σ' : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d,
      (∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ' N) (zero_add d) =
        (σ' M).comp (Ext.mk₀ (I.map f)) (add_zero d)) ∧
      (∀ {S : ShortComplex B} (hS : S.ShortExact),
        (hS.extClass.mapExactFunctor R).comp (σ' S.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (σ' S.X₃).comp (hS.extClass.mapExactFunctor I) rfl) ∧
      ∀ (M : B) (m l : ℕ) (h : m + d = l), Function.Bijective
        fun z : Ext.{w₁} OB M m => (z.mapExactFunctor R).comp (σ' M) h := by
  refine ⟨fun M => (Ext.mk₀ (R.map (θ.inv.app M))).comp (σ M) (zero_add d), fun {M N} f => ?_,
    fun {S} hS => ?_, fun M m l h => ?_⟩
  · rw [Ext.mk₀_comp_mk₀_assoc, ← R.map_comp,
      show f ≫ θ.inv.app N = θ.inv.app M ≫ J.map f from θ.inv.naturality f, R.map_comp,
      ← Ext.mk₀_comp_mk₀_assoc, hσ f, Ext.comp_assoc_of_third_deg_zero]
  · have hnat := congrArg (fun z => z.mapExactFunctor R) (extClass_comp_natTrans θ.inv hS)
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hnat
    rw [← Ext.comp_assoc_of_second_deg_zero, hnat, Ext.comp_assoc _ _ _ (zero_add 1)
      (add_comm 1 d) (by omega), hσs hS, ExtExternal.comp_zsmul,
      Ext.comp_assoc _ _ _ (zero_add d) rfl (by omega)]
  · have hb : Function.Bijective fun z : Ext.{w₁} OB M m =>
        z.comp (Ext.mk₀ (θ.inv.app M)) (add_zero m) :=
      ⟨fun x y hxy => by
          simpa using congrArg (fun z => z.comp (Ext.mk₀ (θ.hom.app M)) (add_zero m)) hxy,
        fun y => ⟨y.comp (Ext.mk₀ (θ.hom.app M)) (add_zero m), by simp⟩⟩
    refine Eq.mpr (congrArg Function.Bijective (funext fun z => ?_)) ((hσb M m l h).comp hb)
    simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]

variable (R' : B ⥤ V) [R'.Additive] [PreservesFiniteLimits R'] [PreservesFiniteColimits R']

/-- **Two natural families of classes** into the values of one functor differ by an endomorphism of
the object out of which the second is universal. -/
theorem exists_endomorphism_comp_eq {OV : V} {OB : B} {d : ℕ} (j : OV ⟶ R.obj OB)
    (j' : OV ≅ R'.obj OB)
    (σ : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d)
    (hσ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d) =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hσs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      (hS.extClass.mapExactFunctor R).comp (σ S.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (σ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (σ' : ∀ M, Ext.{w₂} (R'.obj M) (I.obj M) d)
    (hσ' : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R'.map f)).comp (σ' N) (zero_add d) =
      (σ' M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hσs' : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      (hS.extClass.mapExactFunctor R').comp (σ' S.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (σ' S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (hσb' : Function.Surjective fun z : Ext.{w₁} OB OB 0 =>
      (z.mapExactFunctor R').comp (σ' OB) (zero_add d)) :
    ∃ a : OB ⟶ OB, ∀ (M : B) (l n : ℕ) (h : l + d = n) (x : Ext.{w₁} OB M l),
      (Ext.mk₀ j).comp ((x.mapExactFunctor R).comp (σ M) h) (zero_add n) =
        (Ext.mk₀ j'.hom).comp ((((Ext.mk₀ a).comp x (zero_add l)).mapExactFunctor R').comp
          (σ' M) h) (zero_add n) := by
  obtain ⟨z, hz⟩ := hσb' ((Ext.mk₀ (j'.inv ≫ j)).comp (σ OB) (zero_add d))
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  dsimp only at hz
  rw [Ext.mapExactFunctor_mk₀, hσ'] at hz
  refine ⟨a, fun M l n h x => ?_⟩
  rw [comp_commutes_signed R I σ hσ hσs x h, comp_commutes_signed R' I σ' hσ' hσs' _ h,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ExtExternal.comp_zsmul,
    ExtExternal.comp_zsmul]
  refine congrArg _ ?_
  rw [← Ext.comp_assoc (σ' OB) _ _ (add_zero d) (zero_add l) (by omega), hz,
    Ext.comp_assoc _ _ _ (zero_add d) ((add_comm d l).trans h) (by omega),
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id_assoc]

end Abstract

attribute [local instance] SheafOfModules.hasExt

section Vanishing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [QuasiCompact Y.hom] (g : X ⟶ Y)
  [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {c : ℕ}
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c))

include hc in
/-- **Nothing extends the functions by the direct image below the codimension.** -/
theorem ext_pushforward_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {j : ℕ}
    (hj : j < c) (x : Ext (structureModule Y) ((pushforwardDModule g).obj M) j) : x = 0 := by
  classical
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le Y
  let L : (structureModule Y ⟶ structureModule Y) →+
      Ext (structureModule Y) ((pushforwardDModule g).obj M) j :=
    AddMonoidHom.mk' (fun f => (Ext.mk₀ f).comp x (zero_add j))
      fun f f' => by rw [Ext.mk₀_add, Ext.add_comp]
  rw [← Ext.mk₀_id_comp x, ← sum_dimensionProjection Y hs]
  refine (map_sum L _ s).trans (Finset.sum_eq_zero fun p _ => ?_)
  change (Ext.mk₀ (dimensionProjection Y p)).comp x (zero_add j) = 0
  rw [← structureModuleRetraction_sectionsSupportedInι, ← Ext.mk₀_comp_mk₀_assoc]
  have : Subsingleton (Ext (structureModuleOfDim Y p) ((pushforwardDModule g).obj M) j) := by
    by_cases hp : p < c
    · refine subsingleton_ext_pushforward_of_preimage_eq_bot g (eq_bot_iff.2 fun x hx => ?_) M j
      obtain ⟨m, hm⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top x))
      have := dimensionLocus_unique hx (hc m hm)
      omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hp)
      exact ((exists_ext_comp_bijective_dimensionPart g hc n).choose_spec M).2 j hj
  rw [Subsingleton.elim ((Ext.mk₀ (sectionsSupportedInι (structureModule Y)
    (dimensionLocus Y p))).comp x (zero_add j)) 0, Ext.comp_zero]

end Vanishing

section Retraction

attribute [local instance] preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {B V : Over (Spec (CommRingCat.of k))} [Smooth B.hom] [Smooth V.hom]
  (s : B ⟶ V) [IsClosedImmersion s.left] (r : V ⟶ B) [Smooth r.left]
  [PreservesFiniteLimits (pushforwardDModule s)] [PreservesFiniteColimits (pushforwardDModule s)]
  {c : ℕ} (hc : ∀ n, dimensionLocus B n ≤ s.left ⁻¹ᵁ dimensionLocus V (n + c))

include hc in
/-- The classes of a smooth retraction `r` of a closed immersion `s` of constant codimension. -/
theorem exists_retractionClass_self (h : s ≫ r = 𝟙 B) :
    ∃ σ : ∀ M, Ext ((modulePullback r).obj M) ((pushforwardDModule s).obj M) c,
      (∀ {M N} (f : M ⟶ N), (Ext.mk₀ ((modulePullback r).map f)).comp (σ N) (zero_add c) =
        (σ M).comp (Ext.mk₀ ((pushforwardDModule s).map f)) (add_zero c)) ∧
      (∀ {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf B))} (hS : S.ShortExact),
        (hS.extClass.mapExactFunctor (modulePullback r)).comp (σ S.X₁) (add_comm 1 c) =
          ((-1 : ℤ) ^ c) • (σ S.X₃).comp (hS.extClass.mapExactFunctor (pushforwardDModule s)) rfl) ∧
      ∀ M (m l : ℕ) (hl : m + c = l), Function.Bijective fun x : Ext (structureModule B) M m =>
        (x.mapExactFunctor (modulePullback r)).comp (σ M) hl := by
  have : IsClosedImmersion (𝟙 B : B ⟶ B).left := inferInstanceAs (IsClosedImmersion (𝟙 B.left))
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (𝟙 B)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (𝟙 B)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  obtain ⟨θ⟩ := nonempty_pushforwardDModule_id_iso B
  have hr : ∀ b, r.left (s.left b) = b := fun b =>
    congrArg (fun f : B ⟶ B => f.left b) h
  have hs : Set.range s.left ⊆ relativeDimensionPart r (c : ℤ) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := B) b
    refine (mem_relativeDimensionPart_iff r (hc n hn) ((hr b).symm ▸ hn)).2 (by push_cast; ring)
  obtain ⟨σ, hσ, hσs, hσb⟩ := exists_retractionClass_of_part s r (𝟙 B) c h
    (isClosed_relativeDimensionPart r c) hs (smoothOfRelativeDimension_relativeDimensionPart r c)
  exact exists_universal_of_iso_id (modulePullback r) (pushforwardDModule s)
    (pushforwardDModule (𝟙 B)) θ σ hσ hσs fun M m l hl => hσb _ M m l hl

end Retraction

end LanglandsSatake

end
