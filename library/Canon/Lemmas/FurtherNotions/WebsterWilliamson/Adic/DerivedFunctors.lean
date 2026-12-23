import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenUnits
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.KernelAdjoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RegularSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology

/-!
# Derived functors of `ℓ`-adic systems and of Weil systems

An injective `ℓ`-adic system is not an injective Weil system, but it has no higher extensions of the
Weil systems without torsion. There are enough of these to compute derived functors. So the derived
functors of a complex of `ℓ`-adic systems are those of the complex of Weil systems.

## Main definitions

* `FurtherNotions.WebsterWilliamson.closedι F E U`: the `ℓ`-adic systems on a closed complement as Weil
  systems.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_directImage_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_extensionByZero_iso`: the extensions from an open substack.
* `FurtherNotions.WebsterWilliamson.nonempty_closedRestriction_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_closedSupport_iso`: the restrictions to a closed
  complement.
* `FurtherNotions.WebsterWilliamson.nonempty_pushforward_iso`: the direct image to a point.
-/

open CategoryTheory Abelian DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Functors that preserve monomorphisms keep the objects without torsion. -/
theorem mono_smul_id_obj {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (G : A ⥤ B) [G.Additive] [G.PreservesMonomorphisms] {c : ℕ} {X : A} (h : Mono (c • 𝟙 X)) :
    Mono (c • 𝟙 (G.obj X)) := by
  rw [← G.map_id, ← G.map_nsmul]
  infer_instance

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

instance : HasExt.{1} (WeilSystem S F (IntegerRing E)) := hasExt_of_enoughInjectives _

/-- The Weil systems without `ℓ`-torsion. -/
abbrev torsionFree : ObjectProperty (WeilSystem S F (IntegerRing E)) := fun V ↦ Mono (ℓ • 𝟙 V)

theorem eq_zero_of_smul_eq_zero (x : IntegerRing E) (h : ℓ • x = 0) : x = 0 :=
  (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans h)).resolve_left
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

/-- An injective `ℓ`-adic system has no higher extensions of the Weil systems without torsion. -/
theorem extAcyclic_adicι (J : Adic.ModuleSystem S F E) [Injective J] :
    extAcyclic torsionFree ((adicι S F E).obj J) := fun _ hF _ x ↦
  ext_eq_zero_of_injective (τ := scaledSystemMap S F (IntegerRing E) ℓ) (i := adicι S F E)
    (fun _ ↦ scaledSystemMap_app_eq_zero_iff.trans
      ⟨fun h ↦ ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩, fun ⟨X, ⟨e⟩⟩ ↦ ObjectProperty.prop_of_iso _ e X.property⟩)
      (exists_epi_mono_app eq_zero_of_smul_eq_zero) (mono_scaledSystemMap_app hF) x

variable (F E) (U : OpenPart S)

/-- The derived direct image of `ℓ`-adic systems is that of Weil systems. -/
theorem nonempty_directImage_iso :
    Nonempty ((Adic.restriction F E U).rightAdjoint.rightDerivedFunctorPlus ⋙
        (adicι S F E).mapDerivedPlus ≅ (adicι _ F E).mapDerivedPlus ⋙
          (Weil.restriction F U (IntegerRing E)).rightAdjoint.rightDerivedFunctorPlus) := by
  let adj := Adjunction.ofIsLeftAdjoint (Weil.restriction F U (IntegerRing E))
  have := adj.rightAdjoint_preservesLimits
  exact nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass
    (rightAdjointRestrictionIso F E U) (isAcyclicClass_extAcyclic (epi_map_of_adjunction adj fun V ↦
      (exists_epi_mono_smul_id eq_zero_of_smul_eq_zero V).imp fun _ ↦ .imp fun _ ↦
        .imp_right (mono_smul_id_obj _))) fun J _ ↦ extAcyclic_adicι J

/-- The extension by zero of complexes of `ℓ`-adic systems is that of complexes of Weil systems. -/
theorem nonempty_extensionByZero_iso :
    Nonempty ((Adic.restriction F E U).leftAdjoint.mapDerivedPlus ⋙ (adicι S F E).mapDerivedPlus ≅
      (adicι _ F E).mapDerivedPlus ⋙
        (Weil.restriction F U (IntegerRing E)).leftAdjoint.mapDerivedPlus) :=
  ⟨(mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (leftAdjointRestrictionIso F E U) ≪≫
    mapDerivedPlusComp _ _⟩

section Closed

/-- The `ℓ`-adic systems on a closed complement as Weil systems. -/
def closedι : (Adic.restriction F E U).kernel.FullSubcategory ⥤
    (Weil.restriction F U (IntegerRing E)).kernel.FullSubcategory :=
  (Weil.restriction F U (IntegerRing E)).kernel.lift
    ((Adic.restriction F E U).kernel.ι ⋙ adicι S F E) fun V ↦ (adicι _ F E).map_isZero V.property

/-- The direct image of `ℓ`-adic systems on a closed complement is that of Weil systems. -/
def closedιIso : closedι F E U ⋙ (Weil.restriction F U (IntegerRing E)).kernel.ι ≅
    (Adic.restriction F E U).kernel.ι ⋙ adicι S F E :=
  Iso.refl _

instance : (closedι F E U).Full :=
  have : (closedι F E U ⋙ (Weil.restriction F U (IntegerRing E)).kernel.ι).Full :=
    inferInstanceAs ((Adic.restriction F E U).kernel.ι ⋙ adicι S F E).Full
  .of_comp_faithful _ (Weil.restriction F U (IntegerRing E)).kernel.ι

instance : (closedι F E U).Faithful :=
  .of_comp_iso (closedιIso F E U)

instance : (closedι F E U).Additive where

instance : PreservesFiniteLimits (closedι F E U) :=
  preservesFiniteLimits_lift _ _ _

instance : PreservesFiniteColimits (closedι F E U) :=
  preservesFiniteColimits_lift _ _ _

variable {U} in
theorem essImage_closedι {V : (Weil.restriction F U (IntegerRing E)).kernel.FullSubcategory}
    (hV : Adic.IsModule ℓ V.obj) : (closedι F E U).essImage V :=
  ⟨⟨⟨V.obj, hV⟩, (IsZero.iff_id_eq_zero _).2
    ((adicι _ F E).map_injective (V.property.eq_of_src _ _))⟩, ⟨Iso.refl _⟩⟩

variable [HasDerivedCategory (Adic.restriction F E U).kernel.FullSubcategory]
  [HasDerivedCategory (Weil.restriction F U (IntegerRing E)).kernel.FullSubcategory]

/-- The restriction of complexes of `ℓ`-adic systems to a closed complement is that of complexes of
Weil systems. -/
theorem nonempty_closedRestriction_iso :
    Nonempty ((Adic.restriction F E U).kernel.ι.leftAdjoint.mapDerivedPlus ⋙
      (closedι F E U).mapDerivedPlus ≅ (adicι S F E).mapDerivedPlus ⋙
        (Weil.restriction F U (IntegerRing E)).kernel.ι.leftAdjoint.mapDerivedPlus) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U (IntegerRing E)).kernel.ι
  have (V : WeilSystem S F (IntegerRing E)) : Epi (adj.unit.app V) := epi_unit_kernelι V
  obtain ⟨e⟩ := nonempty_leftAdjoint_iso (closedιIso F E U) fun V ↦ essImage_closedι F E
    ((Adic.IsModule ℓ).prop_of_epi (adj.unit.app V.obj) V.property)
  exact ⟨(mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus e ≪≫ mapDerivedPlusComp _ _⟩

/-- The derived sections of `ℓ`-adic systems with support in a closed complement are those of
Weil systems. -/
theorem nonempty_closedSupport_iso :
    Nonempty ((Adic.restriction F E U).kernel.ι.rightAdjoint.rightDerivedFunctorPlus ⋙
      (closedι F E U).mapDerivedPlus ≅ (adicι S F E).mapDerivedPlus ⋙
        (Weil.restriction F U (IntegerRing E)).kernel.ι.rightAdjoint.rightDerivedFunctorPlus) := by
  let L := Weil.restriction F U (IntegerRing E)
  let adj := Adjunction.ofIsLeftAdjoint L.kernel.ι
  let adj' := Adjunction.ofIsRightAdjoint L.kernel.ι
  have := adj.rightAdjoint_preservesLimits
  have (V : WeilSystem S F (IntegerRing E)) : Mono (adj.counit.app V) := mono_counit_kernelι V
  obtain ⟨e⟩ := nonempty_rightAdjoint_iso (closedιIso F E U) fun V ↦ essImage_closedι F E
    ((Adic.IsModule ℓ).prop_of_mono (adj.counit.app V.obj) V.property)
  refine nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass e (isAcyclicClass_extAcyclic
    (epi_map_of_adjunction adj fun V ↦ ?_)) fun J _ ↦ extAcyclic_adicι J
  obtain ⟨P, p, hp, hP⟩ := exists_epi_mono_smul_id eq_zero_of_smul_eq_zero V.obj
  have : Epi ((adj'.homEquiv _ _).symm p) := by
    rw [adj'.homEquiv_counit]
    infer_instance
  exact ⟨_, _, this, mono_smul_id_obj (L.kernel.ι.leftAdjoint ⋙ L.kernel.ι) hP⟩

end Closed

/-- The regular Weil sheaf has no torsion. -/
theorem mono_smul_regularSystem : Mono (ℓ • 𝟙 (Weil.regularSystem S F (IntegerRing E))) := by
  have (m : ℕᵒᵖ) : Mono (((forgetSystem S F (IntegerRing E)).map
      (ℓ • 𝟙 (Weil.regularSystem S F (IntegerRing E)))).app m) :=
    mono_of_injective fun p (s t : LocallyConstant (PrimeSpectrum p.unop.ring)
      (ℤ →₀ IntegerRing E)) (h : ℓ • s = ℓ • t) ↦ LocallyConstant.ext fun P ↦ Finsupp.ext fun n ↦
        sub_eq_zero.1 (eq_zero_of_smul_eq_zero _ ((smul_sub ..).trans
          (sub_eq_zero.2 (DFunLike.congr_fun (DFunLike.congr_fun h P) n))))
  exact (forgetSystem S F (IntegerRing E)).mono_of_mono_map (NatTrans.mono_of_mono_app _)

/-- The derived direct image of `ℓ`-adic systems to a point is that of Weil systems. -/
theorem nonempty_pushforward_iso
    [HasDerivedCategory (Rep.{1} (IntegerRing E) (Multiplicative ℤ))] :
    Nonempty ((adicι S F E ⋙ Weil.pushforward S F (IntegerRing E)).rightDerivedFunctorPlus ≅
      (adicι S F E).mapDerivedPlus ⋙
        (Weil.pushforward S F (IntegerRing E)).rightDerivedFunctorPlus) := by
  have := preservesFiniteLimits_pushforward_systems S F (IntegerRing E)
  let e := Iso.refl (adicι S F E ⋙ Weil.pushforward S F (IntegerRing E))
  have := isIso_rightDerivedPlusCompHom e (isAcyclicClass_extAcyclic (Φ := torsionFree)
    fun V W f hf ↦ (Rep.epi_iff_surjective _).2 fun s ↦ by
      obtain ⟨a, rfl⟩ := (Weil.bijective_map_regularSection W).2 s
      obtain ⟨b, rfl⟩ := hf _ (mono_smul_regularSystem F E) a
      exact ⟨(Weil.pushforward S F _).map b (Weil.regularSection S F _ 0), rfl⟩)
        fun J _ ↦ extAcyclic_adicι J
  exact ⟨asIso (rightDerivedPlusCompHom e) ≪≫ isoWhiskerRight (rightDerivedExactIso _) _⟩

end FurtherNotions.WebsterWilliamson
