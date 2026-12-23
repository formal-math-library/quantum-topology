/-
Tensor Serre subcategories of tensor categories are tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.CentralSeries
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.FusionSubcategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Tensor Serre subcategories of tensor categories

The full subcategory on a Serre class `P` of an abelian category is abelian, and its inclusion is
exact. If `P` is a tensor Serre subcategory of a tensor category over a field, then the full
subcategory is a tensor category.

* `FurtherNotions.UpperCentral.isClosedUnderFiniteProducts`
* `FurtherNotions.UpperCentral.preservesFiniteLimits_ι`,
  `FurtherNotions.UpperCentral.preservesFiniteColimits_ι`
* `FurtherNotions.UpperCentral.isTensor_fullSubcategory`
-/

namespace FurtherNotions.UpperCentral

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)

omit [Abelian C] in
/-- The essential image of the inclusion of a full subcategory that is closed under isomorphisms is
the subcategory. -/
theorem essImage_ι [P.IsClosedUnderIsomorphisms] : P.ι.essImage = P := by
  ext X
  exact ⟨fun ⟨Y, ⟨e⟩⟩ => P.prop_of_iso e Y.property, fun h => ⟨⟨X, h⟩, ⟨Iso.refl X⟩⟩⟩

section Serre

variable [P.IsSerreClass]

/-- A Serre class is closed under finite products, because a product of two objects is an extension
of one by the other. -/
theorem isClosedUnderFiniteProducts : P.IsClosedUnderFiniteProducts := by
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    exact P.prop_of_iso
      (biprod.isoProd _ _ ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair p.diag)).symm ≪≫
        (limit.isLimit _).conePointUniqueUpToIso p.isLimit)
      (P.prop_biprod (p.prop_diag_obj ⟨WalkingPair.left⟩) (p.prop_diag_obj ⟨WalkingPair.right⟩))⟩
  exact .mk'

attribute [local instance] isClosedUnderFiniteProducts

/-- The inclusion of a Serre class preserves finite limits. -/
theorem preservesFiniteLimits_ι : PreservesFiniteLimits P.ι :=
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) P.ι :=
    fun f => P.preservesKernels_ι f
  Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of a Serre class preserves finite colimits. -/
theorem preservesFiniteColimits_ι : PreservesFiniteColimits P.ι :=
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) P.ι :=
    fun f => P.preservesCokernels_ι f
  Functor.preservesFiniteColimits_of_preservesCokernels P.ι

/-- An object of a Serre class that has finite length has finite length in the full subcategory. -/
theorem hasFiniteLength_fullSubcategory {X : C} (h : HasFiniteLength X) :
    ∀ hX : P X, HasFiniteLength (⟨X, hX⟩ : P.FullSubcategory) := by
  induction h with
  | zero X h =>
    intro hX
    refine .zero _ ((IsZero.iff_id_eq_zero _).2 ?_)
    ext
    exact h.eq_of_src _ _
  | @step X Y Z i p w hi hp _ hZ ih =>
    intro hY
    obtain ⟨hp⟩ := hp
    have : Epi p := ⟨fun _ _ h => Cofork.IsColimit.hom_ext hp h⟩
    have : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
    let f : (⟨X, P.prop_of_mono i hY⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩ := P.homMk i
    let g : (⟨Y, hY⟩ : P.FullSubcategory) ⟶ ⟨Z, P.prop_of_epi p hY⟩ := P.homMk p
    have hfg : f ≫ g = 0 := P.hom_ext w
    have : Simple (P.ι.obj ⟨Z, P.prop_of_epi p hY⟩) := hZ
    exact .step f g hfg (P.ι.mono_of_mono_map hi)
      ⟨isColimitOfReflects P.ι ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hp)⟩ (ih _)
      (P.ι.simple_of_simple_obj _)

end Serre

section Tensor

variable (k : Type w) [Field k] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] [IsTensor k C]

/-- The full subcategory on a tensor Serre subcategory of a tensor category is a tensor category. -/
theorem isTensor_fullSubcategory [P.IsMonoidal] (hP : P.IsSerreTensorSubcategory) :
    IsTensor k P.FullSubcategory :=
  have := hP.1
  have := isClosedUnderFiniteProducts P
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  { abelian := ⟨inferInstance, rfl⟩
    finite_hom := fun X Y =>
      SemisimpleAbelian.finite_hom_fullSubcategory k P X Y (IsLocallyFinite.finite_hom _ _)
    hasFiniteLength := fun X =>
      hasFiniteLength_fullSubcategory P (IsLocallyFinite.hasFiniteLength (k := k) X.obj) X.property
    rigid :=
      let _ := P.rightRigidFullSubcategory fun X hX => (hP.2.2 X hX).1
      let _ : LeftRigidCategory P.FullSubcategory :=
        { leftDual X :=
            { leftDual := ⟨ᘁX.obj, (hP.2.2 X.obj X.property).2⟩
              exact := P.exactPairingFullSubcategory ⟨ᘁX.obj, _⟩ X } }
      ⟨{}⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    unit_end := (bijective_algebraMap_end_fullSubcategory P _).2 IsTensor.unit_end }

end Tensor

end FurtherNotions.UpperCentral
