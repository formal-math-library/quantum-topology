import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Charts

/-!
# The inverse image of `ℓ`-adic systems under a smooth map

The inverse image of an `ℓ`-adic system under a smooth map of quotient stacks is `ℓ`-adic, and so is
the direct image. So the inverse image of `ℓ`-adic systems is exact, and its right adjoint is the
direct image of Weil systems.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adicInverseImage F hφ E`: the inverse image of `ℓ`-adic systems.
* `FurtherNotions.WebsterWilliamson.adicDirectImageIso F hφ E`: the comparison of the direct images.

## Main results

* `FurtherNotions.WebsterWilliamson.isModule_inverseImage_obj`,
  `FurtherNotions.WebsterWilliamson.isModule_directImage_obj`: the two images are `ℓ`-adic.
-/

open CategoryTheory Functor Limits WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} {φ : Map S T} (hφ : φ.IsSmooth)

section Weil

variable {R : Type} [CommRing R]

/-- The inverse image of an `ℓ`-adic system is `ℓ`-adic. -/
theorem isModule_inverseImage_obj {V : WeilSystem T F R} (hV : Adic.IsModule ℓ V) :
    Adic.IsModule ℓ ((Weil.inverseImage F hφ R).obj V) := fun m ↦
  (Weil.sheafInverseImage F hφ R).nsmul_id_obj_eq_zero (hV m)

/-- The direct image of an `ℓ`-adic system is `ℓ`-adic. -/
theorem isModule_directImage_obj {V : WeilSystem S F R} (hV : Adic.IsModule ℓ V) :
    Adic.IsModule ℓ ((Weil.inverseImage F hφ R).rightAdjoint.obj V) := by
  let adj := Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)
  refine scaledSystemMap_app_eq_zero_iff.1 ((adj.homEquiv _ _).symm.injective ?_)
  rw [adj.homEquiv_counit, adj.homEquiv_counit, Functor.map_zero, zero_comp]
  refine ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (NatTrans.ext (funext fun m ↦ ?_)))
  exact (map_nsmul_id_comp_eq (Weil.sheafInverseImage F hφ R) ((adj.counit.app V).hom.f.app m)
    (ℓ ^ m.unop)).trans ((congrArg _ (hV m.unop)).trans comp_zero)

end Weil

variable [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The inverse image of `ℓ`-adic systems under a smooth map. -/
def adicInverseImage : Adic.ModuleSystem T F E ⥤ Adic.ModuleSystem S F E :=
  (Adic.IsModule ℓ).lift ((Adic.IsModule ℓ).ι ⋙ Weil.inverseImage F hφ (IntegerRing E))
    fun V ↦ isModule_inverseImage_obj F hφ V.property

/-- The inverse image of `ℓ`-adic systems is left adjoint to the direct image of Weil systems. -/
def adicInverseImageAdjunction : adicInverseImage F hφ E ⊣ (Adic.IsModule ℓ).lift
    ((Adic.IsModule ℓ).ι ⋙ (Weil.inverseImage F hφ (IntegerRing E)).rightAdjoint)
    fun V ↦ isModule_directImage_obj F hφ V.property :=
  (Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ (IntegerRing E))).restrictFullyFaithful
    (Adic.IsModule ℓ).fullyFaithfulι (Adic.IsModule ℓ).fullyFaithfulι
    ((Adic.IsModule ℓ).liftCompιIso _ _).symm ((Adic.IsModule ℓ).liftCompιIso _ _).symm

instance : (adicInverseImage F hφ E).IsLeftAdjoint :=
  (adicInverseImageAdjunction F hφ E).isLeftAdjoint

/-- The direct image of `ℓ`-adic systems is that of Weil systems. -/
def adicDirectImageIso : (adicInverseImage F hφ E).rightAdjoint ⋙ (Adic.IsModule ℓ).ι ≅
    (Adic.IsModule ℓ).ι ⋙ (Weil.inverseImage F hφ (IntegerRing E)).rightAdjoint :=
  isoWhiskerRight ((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq
    (adicInverseImageAdjunction F hφ E)) _

instance : (adicInverseImage F hφ E).Additive where

instance : PreservesFiniteLimits (adicInverseImage F hφ E) :=
  preservesFiniteLimits_lift _ _ _

instance : PreservesFiniteColimits (adicInverseImage F hφ E) :=
  have := (adicInverseImageAdjunction F hφ E).leftAdjoint_preservesColimits
  inferInstance

instance : (adicInverseImage F hφ E).rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint (adicInverseImage F hφ E)).right_adjoint_additive

end FurtherNotions.WebsterWilliamson
