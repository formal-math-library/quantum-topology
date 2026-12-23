import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SheafTensor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tensor products of presheaves of groups with sheaves of `ℓ`-adic modules

An exact sequence of presheaves of groups, the last of them without `ℓ`-torsion, has exact tensor
products with each sheaf of `ℓ`-adic modules.

## Main definitions

* `WebsterWilliamson.groupTensor J ℓ`: the tensor product.

## Main results

* `WebsterWilliamson.shortExact_groupTensor`: the tensor products are exact.
-/

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)

section Flat

variable {J} {R : Type} [CommRing R] (N : Sheaf J (ModuleCat.{0} R))

instance : ((sheafTensor J R).flip.obj N).Additive where
  map_add {P Q f g} := by
    refine (congrArg (presheafToSheaf J _).map (?_ : _ = f ▷ N.obj + g ▷ N.obj)).trans
      (Functor.map_add _)
    ext Y : 2
    exact MonoidalPreadditive.add_whiskerRight _ _

/-- The tensor product with a sheaf inverts the maps that become isomorphisms of sheaves. -/
theorem isIso_sheafTensor_map {P Q : Cᵒᵖ ⥤ ModuleCat.{0} R} {f : P ⟶ Q} (hf : J.W f) :
    IsIso (((sheafTensor J R).map f).app N) :=
  (J.W_iff _).1 (MorphismProperty.whiskerRight_mem J.W _ hf N.obj)

/-- The tensor product of a short exact sequence of presheaves with a sheaf is exact if the last
presheaf is flat. -/
theorem shortExact_sheafTensor {S : ShortComplex (Cᵒᵖ ⥤ ModuleCat.{0} R)}
    (hS : ∀ X, (S.map ((evaluation _ _).obj X)).ShortExact)
    (h : ∀ X, Module.Flat R (S.X₃.obj X)) :
    (S.map ((sheafTensor J R).flip.obj N)).ShortExact := by
  have hz : S.f ▷ N.obj ≫ S.g ▷ N.obj = 0 := by
    ext X : 2
    refine (comp_whiskerRight (S.f.app X) (S.g.app X) (N.obj.obj X)).symm.trans ?_
    rw [show S.f.app X ≫ S.g.app X = 0 from congr_app S.zero X]
    exact MonoidalPreadditive.zero_whiskerRight
  have hf (X : Cᵒᵖ) : Function.Injective (S.f.app X) := (hS X).moduleCat_injective_f
  have hg (X : Cᵒᵖ) : Function.Surjective (S.g.app X) := (hS X).moduleCat_surjective_g
  have he (X : Cᵒᵖ) : Function.Exact (S.f.app X) (S.g.app X) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS X).exact
  have h₁ : (ShortComplex.mk (S.f ▷ N.obj) (S.g ▷ N.obj) hz).ShortExact :=
    { exact := exact_of_evaluation fun X ↦
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
          (rTensor_exact (N.obj.obj X) (he X) (hg X))
      mono_f := (NatTrans.mono_iff_mono_app _).2 fun X ↦ (ModuleCat.mono_iff_injective _).2
        ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).1
          (LinearMap.lTensor_injective_of_exact_of_flat (S.g.app X).hom (hg X) (S.f.app X).hom
            (hf X) (he X) (N.obj.obj X)))
      epi_g := (NatTrans.epi_iff_epi_app _).2 fun X ↦ (ModuleCat.epi_iff_surjective _).2
        (LinearMap.rTensor_surjective (N.obj.obj X) (hg X)) }
  exact h₁.map_of_exact (presheafToSheaf J _)

end Flat

variable (ℓ : ℕ) [Fact ℓ.Prime]

instance : Module.Flat ℤ
    ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[ℓ])).obj (.of _ ℤ_[ℓ])) := by
  have : Module.IsTorsionFree ℤ
      ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[ℓ])).obj (.of _ ℤ_[ℓ])) :=
    ⟨fun r hr x y h ↦ mul_left_cancel₀ (M₀ := ℤ_[ℓ]) (Int.cast_ne_zero.2 hr.ne_zero) h⟩
  infer_instance

/-- The tensor product of `ℤ_ℓ` with a group without `ℓ`-torsion is flat. -/
theorem flat_extendScalars {M : ModuleCat.{0} ℤ} (h : Function.Injective fun x : M ↦ ℓ • x) :
    Module.Flat ℤ_[ℓ] ((ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ])).obj M) := by
  let A := (ModuleCat.restrictScalars (Int.castRingHom ℤ_[ℓ])).obj (.of _ ℤ_[ℓ])
  have h₁ := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
    (ℓ • (LinearMap.id : M →ₗ[ℤ] M)) h
  have h₂ : Function.Injective fun x : (ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ])).obj M ↦
      (ℓ : ℤ_[ℓ]) • x := by
    have key (t : A ⊗[ℤ] M) : LinearMap.lTensor A (ℓ • (LinearMap.id : M →ₗ[ℤ] M)) t = ℓ • t :=
      (DFunLike.congr_fun (map_nsmul (LinearMap.lTensorHom A) ℓ LinearMap.id) t).trans
        (congrArg (ℓ • ·) (LinearMap.lTensor_id_apply A M t))
    refine fun x y hxy ↦ h₁ ?_
    refine (key x).trans (Eq.trans ?_ (key y).symm)
    exact ((Nat.cast_smul_eq_nsmul ℤ_[ℓ] ℓ _).symm.trans hxy).trans
      (Nat.cast_smul_eq_nsmul ℤ_[ℓ] ℓ _)
  have : Module.IsTorsionFree ℤ_[ℓ]
      ((ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ])).obj M) := by
    refine ⟨fun r hr ↦ ?_⟩
    rw [PadicInt.unitCoeff_spec hr.ne_zero]
    exact (Units.isSMulRegular _ _).mul (IsSMulRegular.pow _ h₂)
  infer_instance

/-- The tensor product of a presheaf of groups with a sheaf of `ℓ`-adic modules. -/
def groupTensor : (Cᵒᵖ ⥤ ModuleCat.{0} ℤ) ⥤
    Sheaf J (ModuleCat.{0} ℤ_[ℓ]) ⥤ Sheaf J (ModuleCat.{0} ℤ_[ℓ]) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ])) ⋙
    sheafTensor J ℤ_[ℓ]

instance : PreservesFiniteLimits (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((RingHom.flat_algebraMap_iff (R := ℤ) (S := ℤ_[ℓ])).2 inferInstance)

variable {J}

instance : (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])).Additive :=
  (ModuleCat.extendRestrictScalarsAdj _).left_adjoint_additive

instance (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) : ((groupTensor J ℓ).flip.obj N).Additive :=
  inferInstanceAs (((Functor.whiskeringRight _ _ _).obj
    (ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ])) ⋙
      (sheafTensor J ℤ_[ℓ]).flip.obj N).Additive)

theorem isIso_groupTensor_map {P Q : Cᵒᵖ ⥤ ModuleCat.{0} ℤ} {f : P ⟶ Q} (hf : J.W f)
    (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) : IsIso (((groupTensor J ℓ).map f).app N) := by
  have : (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  exact isIso_sheafTensor_map N (J.W_of_preservesSheafification
    (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])) f hf)

variable {A B D : Cᵒᵖ ⥤ ModuleCat.{0} ℤ} {f : A ⟶ B} {g : B ⟶ D}

theorem shortExact_map_groupTensor {S : ShortComplex (Cᵒᵖ ⥤ ModuleCat.{0} ℤ)} (hS : S.ShortExact)
    (h : ∀ X, Function.Injective fun d : S.X₃.obj X ↦ ℓ • d) (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) :
    (S.map ((groupTensor J ℓ).flip.obj N)).ShortExact := by
  let T := ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])
  have : PreservesColimitsOfSize.{0, 0} T :=
    (ModuleCat.extendRestrictScalarsAdj _).leftAdjoint_preservesColimits
  exact shortExact_sheafTensor (S := S.map ((Functor.whiskeringRight _ _ _).obj T)) N
    (fun X ↦ (hS.map_of_exact ((evaluation _ _).obj X)).map_of_exact T)
    fun X ↦ flat_extendScalars ℓ (h X)

theorem W_factorThruCoimage [Presheaf.IsLocallySurjective J g] :
    J.W (Abelian.factorThruCoimage g) := by
  have : Presheaf.IsLocallySurjective J (Abelian.coimage.π g ≫ Abelian.factorThruCoimage g) := by
    rwa [Abelian.coimage.fac]
  have := Presheaf.isLocallySurjective_of_isLocallySurjective J (Abelian.coimage.π g)
    (Abelian.factorThruCoimage g)
  have := Presheaf.isLocallyInjective_of_injective J (Abelian.factorThruCoimage g) fun X ↦
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact J.W_of_isLocallyBijective _

theorem W_kernel_lift (w : f ≫ g = 0) [Presheaf.IsLocallyInjective J f]
    (hfg : ∀ X (b : B.obj X), g.app X b = 0 → Presheaf.imageSieve f b ∈ J X.unop) :
    J.W (kernel.lift g f w) := by
  have : Presheaf.IsLocallyInjective J (kernel.lift g f w ≫ kernel.ι g) := by
    rwa [kernel.lift_ι]
  have := Presheaf.isLocallyInjective_of_isLocallyInjective J (kernel.lift g f w) (kernel.ι g)
  have hi (X : Cᵒᵖ) : Function.Injective ((kernel.ι g).app X) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Presheaf.IsLocallySurjective J (kernel.lift g f w) := ⟨fun {X} k ↦ by
    have h : Presheaf.imageSieve f ((kernel.ι g).app (op X) k) ∈ J X := hfg (op X) _
      (ConcreteCategory.congr_hom (congr_app (kernel.condition g) (op X)) k)
    refine J.superset_covering ?_ h
    rintro Y p ⟨t, ht⟩
    exact ⟨t, hi _ ((ConcreteCategory.congr_hom (congr_app (kernel.lift_ι g f w) (op Y)) t).trans
      (ht.trans (ConcreteCategory.congr_hom ((kernel.ι g).naturality p.op) k).symm))⟩⟩
  exact J.W_of_isLocallyBijective _

/-- An exact sequence of presheaves of groups, the last of them without `ℓ`-torsion, has exact
tensor products. -/
theorem shortExact_groupTensor (w : f ≫ g = 0) [Presheaf.IsLocallyInjective J f]
    [Presheaf.IsLocallySurjective J g]
    (hfg : ∀ X (b : B.obj X), g.app X b = 0 → Presheaf.imageSieve f b ∈ J X.unop)
    (hD : ∀ X, Function.Injective fun d : D.obj X ↦ ℓ • d) (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) :
    ∃ h, (ShortComplex.mk (((groupTensor J ℓ).map f).app N)
      (((groupTensor J ℓ).map g).app N) h).ShortExact := by
  let Φ := (groupTensor J ℓ).flip.obj N
  let m := Abelian.factorThruCoimage g
  have hm (X : Cᵒᵖ) : Function.Injective (m.app X) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  let S : ShortComplex (Cᵒᵖ ⥤ ModuleCat.{0} ℤ) :=
    .mk (kernel.ι g) (Abelian.coimage.π g) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel _
      mono_f := inferInstanceAs (Mono (kernel.ι g))
      epi_g := inferInstanceAs (Epi (cokernel.π _)) }
  have hl (X : Cᵒᵖ) : Function.Injective fun d : S.X₃.obj X ↦ ℓ • d := fun x y h ↦
    hm X (hD X ((map_nsmul (m.app X).hom ℓ x).symm.trans
      ((congrArg (m.app X) h).trans (map_nsmul (m.app X).hom ℓ y))))
  have hT : (S.map Φ).ShortExact := shortExact_map_groupTensor ℓ hS hl N
  have : IsIso (Φ.map (kernel.lift g f w)) := isIso_groupTensor_map ℓ (W_kernel_lift w hfg) N
  have : IsIso (Φ.map m) := isIso_groupTensor_map ℓ W_factorThruCoimage N
  have h : Φ.map f ≫ Φ.map g = 0 := by rw [← Φ.map_comp, w, Φ.map_zero]
  let i := asIso (Φ.map (kernel.lift g f w))
  let j := asIso (Φ.map m)
  let φ : S.map Φ ≅ ShortComplex.mk _ _ h :=
    ShortComplex.isoMk i.symm (Iso.refl _) j
      (((Iso.inv_comp_eq _).2 ((congrArg Φ.map (kernel.lift_ι g f w).symm).trans
        (Φ.map_comp _ _))).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans ((congrArg Φ.map (Abelian.coimage.fac g).symm).trans
        (Φ.map_comp _ _)))
  exact ⟨h, ShortComplex.shortExact_of_iso φ hT⟩

end WebsterWilliamson
