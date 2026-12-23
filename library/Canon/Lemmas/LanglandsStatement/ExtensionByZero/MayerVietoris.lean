import Canon.Lemmas.Homology.ExtConnectingNatural
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The Mayer–Vietoris sequence of extensions by zero from two opens

For opens `U`, `V` and a sheaf of modules `M` the extensions by zero from `U ⊓ V`, from `U` and
`V`, and from `U ⊔ V` form a short exact sequence, natural in `M`, and all of them are exact in
`M`.

## Main results

* `LanglandsStatement.shortExact_mayerVietoris`: the sequence.
* `LanglandsStatement.extClass_mayerVietoris_anticomm`: its connecting class anticommutes with
  that of a short exact sequence of sheaves.
-/

universe u w

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A map whose values are supported in `U` factors through the sections supported in `U`. -/
theorem exists_lift_sectionsSupportedIn {N M : SheafOfModules.{u} R} (f : N ⟶ M) (U : Opens X)
    (h : ∀ (W : (Opens X)ᵒᵖ) (s : N.val.obj W), f.val.app W s ∈
      (supportedInSubmodule M U).obj W) :
    ∃ g : N ⟶ sectionsSupportedIn M U, g ≫ sectionsSupportedInι M U = f :=
  ⟨⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        (((f.val.app W).hom.codRestrict ((supportedInSubmodule M U).obj W) (h W)).toAddMonoidHom)
      naturality := fun W W' g => by
        ext s
        exact Subtype.ext (PresheafOfModules.naturality_apply f.val g s) }
    (fun W r s => Subtype.ext ((f.val.app W).hom.map_smul r s))⟩, rfl⟩

theorem sectionsSupportedInMap_add {M N : SheafOfModules.{u} R} (f g : M ⟶ N) (U : Opens X) :
    sectionsSupportedInMap (f + g) U = sectionsSupportedInMap f U + sectionsSupportedInMap g U :=
  (cancel_mono (sectionsSupportedInι N U)).1 (by
    simp only [Preadditive.add_comp, sectionsSupportedInMap_ι, Preadditive.comp_add])

variable (U V : Opens X)

/-- The sum of the extensions by zero from two opens. -/
def supportedPair : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj M := sectionsSupportedIn M U ⊞ sectionsSupportedIn M V
  map f := biprod.map (sectionsSupportedInMap f U) (sectionsSupportedInMap f V)
  map_id M := by
    apply biprod.hom_ext <;> rw [Category.id_comp]
    · exact (biprod.map_fst _ _).trans ((congrArg (biprod.fst ≫ ·)
        ((sectionsSupportedInFunctor U).map_id M)).trans (Category.comp_id _))
    · exact (biprod.map_snd _ _).trans ((congrArg (biprod.snd ≫ ·)
        ((sectionsSupportedInFunctor V).map_id M)).trans (Category.comp_id _))
  map_comp f g := by
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc]
      exact congrArg (biprod.fst ≫ ·) ((sectionsSupportedInFunctor U).map_comp f g)
    · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc]
      exact congrArg (biprod.snd ≫ ·) ((sectionsSupportedInFunctor V).map_comp f g)

instance : (supportedPair (R := R) U V).Additive where
  map_add {M N f g} := by
    change biprod.map (sectionsSupportedInMap (f + g) U) (sectionsSupportedInMap (f + g) V) =
      biprod.map (sectionsSupportedInMap f U) (sectionsSupportedInMap f V) +
        biprod.map (sectionsSupportedInMap g U) (sectionsSupportedInMap g V)
    apply biprod.hom_ext <;>
      simp [sectionsSupportedInMap_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The sum of the extensions by zero from two opens keeps short exact sequences short exact. -/
theorem shortExact_map_supportedPair {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) : (S.map (supportedPair U V)).ShortExact := by
  have hU := hS.map_of_exact (sectionsSupportedInFunctor U)
  have hV := hS.map_of_exact (sectionsSupportedInFunctor V)
  have : Mono (sectionsSupportedInMap S.f U) := hU.mono_f
  have : Mono (sectionsSupportedInMap S.f V) := hV.mono_f
  have : Epi (sectionsSupportedInMap S.g U) := hU.epi_g
  have : Epi (sectionsSupportedInMap S.g V) := hV.epi_g
  have hm : Mono (biprod.map (sectionsSupportedInMap S.f U) (sectionsSupportedInMap S.f V)) := by
    refine Preadditive.mono_of_cancel_zero _ fun g hg => biprod.hom_ext _ _ ?_ ?_
    · rw [zero_comp, ← cancel_mono (sectionsSupportedInMap S.f U), zero_comp]
      simpa using congrArg (· ≫ biprod.fst) hg
    · rw [zero_comp, ← cancel_mono (sectionsSupportedInMap S.f V), zero_comp]
      simpa using congrArg (· ≫ biprod.snd) hg
  have he : Epi (biprod.map (sectionsSupportedInMap S.g U) (sectionsSupportedInMap S.g V)) := by
    refine Preadditive.epi_of_cancel_zero _ fun g hg => biprod.hom_ext' _ _ ?_ ?_
    · rw [comp_zero, ← cancel_epi (sectionsSupportedInMap S.g U), comp_zero]
      simpa using congrArg (biprod.inl ≫ ·) hg
    · rw [comp_zero, ← cancel_epi (sectionsSupportedInMap S.g V), comp_zero]
      simpa using congrArg (biprod.inr ≫ ·) hg
  have hk : ∀ {A : SheafOfModules.{u} R}
      (y : A ⟶ sectionsSupportedIn S.X₂ U ⊞ sectionsSupportedIn S.X₂ V),
      y ≫ biprod.map (sectionsSupportedInMap S.g U) (sectionsSupportedInMap S.g V) = 0 →
        ∃ l, l ≫ biprod.map (sectionsSupportedInMap S.f U) (sectionsSupportedInMap S.f V) = y := by
    intro A y hy
    have : Mono (S.map (sectionsSupportedInFunctor U)).f := hU.mono_f
    have : Mono (S.map (sectionsSupportedInFunctor V)).f := hV.mono_f
    have hyU : (y ≫ biprod.fst) ≫ sectionsSupportedInMap S.g U = 0 := by
      simpa using congrArg (· ≫ biprod.fst) hy
    have hyV : (y ≫ biprod.snd) ≫ sectionsSupportedInMap S.g V = 0 := by
      simpa using congrArg (· ≫ biprod.snd) hy
    obtain ⟨a, ha⟩ : ∃ a, a ≫ sectionsSupportedInMap S.f U = y ≫ biprod.fst :=
      ⟨hU.exact.lift (y ≫ biprod.fst) hyU, hU.exact.lift_f (y ≫ biprod.fst) hyU⟩
    obtain ⟨b, hb⟩ : ∃ b, b ≫ sectionsSupportedInMap S.f V = y ≫ biprod.snd :=
      ⟨hV.exact.lift (y ≫ biprod.snd) hyV, hV.exact.lift_f (y ≫ biprod.snd) hyV⟩
    exact ⟨biprod.lift a b, by apply biprod.hom_ext <;> simp [ha, hb]⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι' (hi := hm) _ _ fun y hy =>
      ⟨_, (hk y hy).choose_spec⟩)) hm he

instance : PreservesFiniteLimits (supportedPair (R := R) U V) :=
  (((supportedPair (R := R) U V).exact_tfae.out 0 3 rfl rfl).1
    fun _ hS => shortExact_map_supportedPair U V hS).1

instance : PreservesFiniteColimits (supportedPair (R := R) U V) :=
  (((supportedPair (R := R) U V).exact_tfae.out 0 3 rfl rfl).1
    fun _ hS => shortExact_map_supportedPair U V hS).2

/-- The first map of the Mayer–Vietoris sequence. -/
def mayerVietorisLift (M : SheafOfModules.{u} R) :
    sectionsSupportedIn M (U ⊓ V) ⟶ sectionsSupportedIn M U ⊞ sectionsSupportedIn M V :=
  biprod.lift (sectionsSupportedInOfLE M inf_le_left) (-sectionsSupportedInOfLE M inf_le_right)

/-- The second map of the Mayer–Vietoris sequence. -/
def mayerVietorisDesc (M : SheafOfModules.{u} R) :
    sectionsSupportedIn M U ⊞ sectionsSupportedIn M V ⟶ sectionsSupportedIn M (U ⊔ V) :=
  biprod.desc (sectionsSupportedInOfLE M le_sup_left) (sectionsSupportedInOfLE M le_sup_right)

/-- The first map, natural in the sheaf. -/
def mayerVietorisLeft : sectionsSupportedInFunctor (R := R) (U ⊓ V) ⟶ supportedPair U V where
  app := mayerVietorisLift U V
  naturality M N f := by
    change sectionsSupportedInMap f (U ⊓ V) ≫ mayerVietorisLift U V N =
      mayerVietorisLift U V M ≫
        biprod.map (sectionsSupportedInMap f U) (sectionsSupportedInMap f V)
    apply biprod.hom_ext
    · simp only [mayerVietorisLift, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc]
      rfl
    · simp only [mayerVietorisLift, Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc, Preadditive.comp_neg, Preadditive.neg_comp]
      rfl

/-- The second map, natural in the sheaf. -/
def mayerVietorisRight : supportedPair (R := R) U V ⟶ sectionsSupportedInFunctor (U ⊔ V) where
  app := mayerVietorisDesc U V
  naturality M N f := by
    change biprod.map (sectionsSupportedInMap f U) (sectionsSupportedInMap f V) ≫
        mayerVietorisDesc U V N =
      mayerVietorisDesc U V M ≫ sectionsSupportedInMap f (U ⊔ V)
    apply biprod.hom_ext'
    · simp only [mayerVietorisDesc, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
      rfl
    · simp only [mayerVietorisDesc, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
      rfl

theorem mayerVietorisLift_desc (M : SheafOfModules.{u} R) :
    mayerVietorisLift U V M ≫ mayerVietorisDesc U V M = 0 := by
  refine (cancel_mono (sectionsSupportedInι M _)).1 ?_
  simp [mayerVietorisLift, mayerVietorisDesc, biprod.lift_desc, sectionsSupportedInOfLE_ι]

/-- The Mayer–Vietoris sequence is short exact. -/
theorem shortExact_mayerVietoris (M : SheafOfModules.{u} R) :
    (ShortComplex.mk ((mayerVietorisLeft U V).app M) ((mayerVietorisRight U V).app M)
      (mayerVietorisLift_desc U V M)).ShortExact := by
  have hm : Mono (mayerVietorisLift U V M) :=
    mono_of_mono_fac (biprod.lift_fst (sectionsSupportedInOfLE M inf_le_left)
      (-sectionsSupportedInOfLE M (inf_le_right (a := U) (b := V))))
  have he : Epi (mayerVietorisDesc U V M) := by
    refine Preadditive.epi_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => ?_
    by_cases hx : x ∈ U ⊔ V
    · obtain ⟨W, hxW, hW, h0⟩ : ∃ (W : Opens X), x ∈ W ∧ ∃ hW : W ≤ U ⊔ V,
          sectionsSupportedInOfLE M hW ≫ g = 0 := by
        rcases hx with hx | hx
        · exact ⟨U, hx, le_sup_left, by
            simpa [mayerVietorisDesc] using congrArg (biprod.inl ≫ ·) hg⟩
        · exact ⟨V, hx, le_sup_right, by
            simpa [mayerVietorisDesc] using congrArg (biprod.inr ≫ ·) hg⟩
      have := isIso_stalkAb_sectionsSupportedInι M hxW
      have := isIso_stalkAb_sectionsSupportedInι M (hW hxW)
      have : IsIso ((stalkAb R x).map (sectionsSupportedInOfLE M hW)) :=
        IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
          (congrArg (stalkAb R x).map (sectionsSupportedInOfLE_ι M hW)))
      rw [← cancel_epi ((stalkAb R x).map (sectionsSupportedInOfLE M hW)), ← Functor.map_comp, h0,
        Functor.map_zero, Functor.map_zero, comp_zero]
    · exact (isZero_stalkAb_sectionsSupportedIn M hx).eq_of_src _ _
  have hk : ∀ {A : SheafOfModules.{u} R}
      (y : A ⟶ sectionsSupportedIn M U ⊞ sectionsSupportedIn M V),
      y ≫ mayerVietorisDesc U V M = 0 → ∃ l, l ≫ mayerVietorisLift U V M = y := by
    intro A y hy
    have hsum : (y ≫ biprod.fst) ≫ sectionsSupportedInι M U =
        -((y ≫ biprod.snd) ≫ sectionsSupportedInι M V) := by
      rw [eq_neg_iff_add_eq_zero]
      have h := congrArg (· ≫ sectionsSupportedInι M (U ⊔ V)) hy
      simpa [mayerVietorisDesc, biprod.desc_eq, Preadditive.comp_add, Preadditive.add_comp,
        sectionsSupportedInOfLE_ι] using h
    obtain ⟨l, hl⟩ := exists_lift_sectionsSupportedIn
      ((y ≫ biprod.fst) ≫ sectionsSupportedInι M U) (U ⊓ V) (fun W s x hxW hx => by
        by_cases hxU : x ∈ U
        · refine (?_ : ((y ≫ biprod.fst) ≫ sectionsSupportedInι M U).val.app W s ∈
            (supportedInSubmodule M V).obj W) x hxW fun hxV => hx ⟨hxU, hxV⟩
          rw [hsum]
          exact neg_mem (((y ≫ biprod.snd).val.app W s).2)
        · exact ((y ≫ biprod.fst).val.app W s).2 x hxW hxU)
    refine ⟨l, biprod.hom_ext _ _ ?_ ?_⟩
    · rw [← cancel_mono (sectionsSupportedInι M U)]
      simp [mayerVietorisLift, sectionsSupportedInOfLE_ι, hl]
    · rw [← cancel_mono (sectionsSupportedInι M V)]
      simp only [mayerVietorisLift, Category.assoc, biprod.lift_snd, Preadditive.neg_comp,
        Preadditive.comp_neg, sectionsSupportedInOfLE_ι, hl]
      rw [← Category.assoc, hsum, neg_neg]
      simp
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι' (hi := hm) _ _ fun y hy => ⟨_, (hk y hy).choose_spec⟩)) hm he

/-- The connecting class of the two opens anticommutes with the class of a short exact
sequence. -/
theorem extClass_mayerVietoris_anticomm [HasExt.{w} (SheafOfModules.{u} R)]
    {T : ShortComplex (SheafOfModules.{u} R)} (hT : T.ShortExact) :
    Abelian.Ext.comp (X := sectionsSupportedIn T.X₃ (U ⊔ V))
        (Y := sectionsSupportedIn T.X₃ (U ⊓ V)) (Z := sectionsSupportedIn T.X₁ (U ⊓ V))
        (shortExact_mayerVietoris U V T.X₃).extClass
        (hT.map_of_exact (sectionsSupportedInFunctor (U ⊓ V))).extClass (rfl : 1 + 1 = 2) +
      Abelian.Ext.comp (X := sectionsSupportedIn T.X₃ (U ⊔ V))
        (Y := sectionsSupportedIn T.X₁ (U ⊔ V)) (Z := sectionsSupportedIn T.X₁ (U ⊓ V))
        (hT.map_of_exact (sectionsSupportedInFunctor (U ⊔ V))).extClass
        (shortExact_mayerVietoris U V T.X₁).extClass rfl = 0 :=
  ExtExternal.extClass_anticomm (f := mayerVietorisLeft U V) (g := mayerVietorisRight U V)
    (shortExact_mayerVietoris U V) hT

end LanglandsStatement

end
