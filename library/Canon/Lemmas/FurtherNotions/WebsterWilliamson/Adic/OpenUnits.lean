import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits
import Canon.StatementNotions.WebsterWilliamson.Restriction
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The adjoints of the restriction of `ℓ`-adic systems to an open substack

The direct image of an `ℓ`-adic system on an open substack is `ℓ`-adic, and so is its subsystem, the
extension by zero. So the restriction of `ℓ`-adic systems has a right adjoint and an exact left
adjoint, and these are the direct image and the extension by zero of Weil systems.

## Main definitions

* `FurtherNotions.WebsterWilliamson.restrictionIso`,
  `FurtherNotions.WebsterWilliamson.rightAdjointRestrictionIso`,
  `FurtherNotions.WebsterWilliamson.leftAdjointRestrictionIso`: the comparison with Weil systems.

## Main results

* `FurtherNotions.WebsterWilliamson.isModule_rightAdjoint_obj`,
  `FurtherNotions.WebsterWilliamson.isModule_leftAdjoint_obj`: the two extensions are `ℓ`-adic.
-/

open CategoryTheory Functor Limits WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ}

section Weil

/-- A map from the image of an object under an additive functor commutes with the multiples of the
identity. -/
theorem map_nsmul_id_comp_eq {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (G : A ⥤ B) [G.Additive] {X : A} {Y : B} (s : G.obj X ⟶ Y) (n : ℕ) :
    G.map (n • 𝟙 X) ≫ s = s ≫ (n • 𝟙 Y) := by
  rw [G.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, G.map_id, Category.id_comp,
    Category.comp_id]

variable {R : Type} [CommRing R] (U : OpenPart S) {V : WeilSystem (Weil.openSubstack U) F R}

/-- The direct image of an `ℓ`-adic system is `ℓ`-adic. -/
theorem isModule_rightAdjoint_obj (hV : Adic.IsModule ℓ V) :
    Adic.IsModule ℓ ((Weil.restriction F U R).rightAdjoint.obj V) := by
  let adj := Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)
  refine scaledSystemMap_app_eq_zero_iff.1 ((adj.homEquiv _ _).symm.injective ?_)
  rw [adj.homEquiv_counit, adj.homEquiv_counit, Functor.map_zero, zero_comp]
  refine ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (NatTrans.ext (funext fun m ↦ ?_)))
  exact (map_nsmul_id_comp_eq (Weil.sheafRestriction F U R) ((adj.counit.app V).hom.f.app m)
    (ℓ ^ m.unop)).trans ((congrArg _ (hV m.unop)).trans comp_zero)

/-- The extension by zero of an `ℓ`-adic system is `ℓ`-adic, since it is a subsystem of the direct
image. -/
theorem isModule_leftAdjoint_obj (hV : Adic.IsModule ℓ V) :
    Adic.IsModule ℓ ((Weil.restriction F U R).leftAdjoint.obj V) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U R)
  let adj' := Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)
  have : Mono (adj.counit.app ((Weil.restriction F U R).rightAdjoint.obj V)) := inferInstance
  exact (Adic.IsModule ℓ).prop_of_mono ((Weil.restriction F U R).leftAdjoint.map
    (inv (adj'.counit.app V)) ≫ adj.counit.app _) (isModule_rightAdjoint_obj F U hV)

end Weil

variable [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The restriction of `ℓ`-adic systems is that of Weil systems. -/
def restrictionIso : (Adic.IsModule ℓ).ι ⋙ Weil.restriction F U (IntegerRing E) ≅
    Adic.restriction F E U ⋙ (Adic.IsModule ℓ).ι :=
  Iso.refl _

/-- The restriction of `ℓ`-adic systems is left adjoint to the direct image of Weil systems. -/
def restrictionAdjunction : Adic.restriction F E U ⊣ (Adic.IsModule ℓ).lift
    ((Adic.IsModule ℓ).ι ⋙ (Weil.restriction F U (IntegerRing E)).rightAdjoint)
    fun V ↦ isModule_rightAdjoint_obj F U V.property :=
  (Adjunction.ofIsLeftAdjoint (Weil.restriction F U (IntegerRing E))).restrictFullyFaithful
    (Adic.IsModule ℓ).fullyFaithfulι (Adic.IsModule ℓ).fullyFaithfulι (restrictionIso F E U)
    ((Adic.IsModule ℓ).liftCompιIso _ _).symm

/-- The restriction of `ℓ`-adic systems is right adjoint to the extension by zero of Weil
systems. -/
def extensionAdjunction : (Adic.IsModule ℓ).lift
    ((Adic.IsModule ℓ).ι ⋙ (Weil.restriction F U (IntegerRing E)).leftAdjoint)
    (fun V ↦ isModule_leftAdjoint_obj F U V.property) ⊣ Adic.restriction F E U :=
  (Adjunction.ofIsRightAdjoint (Weil.restriction F U (IntegerRing E))).restrictFullyFaithful
    (Adic.IsModule ℓ).fullyFaithfulι (Adic.IsModule ℓ).fullyFaithfulι
    ((Adic.IsModule ℓ).liftCompιIso _ _).symm (restrictionIso F E U)

instance : (Adic.restriction F E U).IsLeftAdjoint := (restrictionAdjunction F E U).isLeftAdjoint

instance : (Adic.restriction F E U).IsRightAdjoint := (extensionAdjunction F E U).isRightAdjoint

/-- The direct image of `ℓ`-adic systems is that of Weil systems. -/
def rightAdjointRestrictionIso : (Adic.restriction F E U).rightAdjoint ⋙ (Adic.IsModule ℓ).ι ≅
    (Adic.IsModule ℓ).ι ⋙ (Weil.restriction F U (IntegerRing E)).rightAdjoint :=
  isoWhiskerRight ((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq (restrictionAdjunction F E U)) _

/-- The extension by zero of `ℓ`-adic systems is that of Weil systems. -/
def leftAdjointRestrictionIso : (Adic.restriction F E U).leftAdjoint ⋙ (Adic.IsModule ℓ).ι ≅
    (Adic.IsModule ℓ).ι ⋙ (Weil.restriction F U (IntegerRing E)).leftAdjoint :=
  isoWhiskerRight ((Adjunction.ofIsRightAdjoint _).leftAdjointUniq (extensionAdjunction F E U)) _

instance : (Adic.restriction F E U).Additive where

instance : PreservesFiniteLimits (Adic.restriction F E U) :=
  have := (extensionAdjunction F E U).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (Adic.restriction F E U) :=
  have := (restrictionAdjunction F E U).leftAdjoint_preservesColimits
  inferInstance

instance : (Adic.restriction F E U).rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint (Adic.restriction F E U)).right_adjoint_additive

instance : (Adic.restriction F E U).leftAdjoint.Additive :=
  (Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).left_adjoint_additive

/-- The extension by zero is exact. -/
instance : PreservesFiniteLimits (Adic.restriction F E U).leftAdjoint :=
  have := preservesFiniteLimits_lift (Adic.IsModule ℓ)
    ((Adic.IsModule ℓ).ι ⋙ (Weil.restriction F U (IntegerRing E)).leftAdjoint)
      fun V ↦ isModule_leftAdjoint_obj F U V.property
  preservesFiniteLimits_of_natIso
    ((Adjunction.ofIsRightAdjoint _).leftAdjointUniq (extensionAdjunction F E U)).symm

instance : PreservesFiniteColimits (Adic.restriction F E U).leftAdjoint :=
  have := (Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).leftAdjoint_preservesColimits
  inferInstance

/-- The restriction of the direct image of a system is the system. -/
instance : IsIso (Adjunction.ofIsLeftAdjoint (Adic.restriction F E U)).counit :=
  let adj := Adjunction.ofIsLeftAdjoint (Weil.restriction F U (IntegerRing E))
  have : (Weil.restriction F U (IntegerRing E)).rightAdjoint.Faithful :=
    adj.faithful_R_of_epi_counit_app
  have : (Weil.restriction F U (IntegerRing E)).rightAdjoint.Full :=
    adj.full_R_of_isSplitMono_counit_app
  have : (Adic.restriction F E U).rightAdjoint.Faithful :=
    .of_comp_iso (rightAdjointRestrictionIso F E U)
  have : (Adic.restriction F E U).rightAdjoint.Full :=
    .of_comp_faithful_iso (rightAdjointRestrictionIso F E U)
  inferInstance

/-- The extension by zero of the restriction of a system is a subsystem. -/
instance (V : Adic.ModuleSystem S F E) :
    Mono ((Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).counit.app V) := by
  rw [← Adjunction.leftAdjointUniq_hom_app_counit _ (extensionAdjunction F E U)]
  have : Mono ((Adic.IsModule ℓ).ι.map ((extensionAdjunction F E U).counit.app V)) := by
    rw [extensionAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
    infer_instance
  have := (Adic.IsModule ℓ).ι.mono_of_mono_map this
  infer_instance

end FurtherNotions.WebsterWilliamson
