import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.ExactFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ConstantSheaf

/-!
# Extensions of scalars for complexes on quotient stacks

Let `O` be a finite projective algebra over `A` with a Frobenius form, such as the ring of integers
of a finite extension of the field of `ℓ`-adic numbers. The extension of scalars from `A` to `O`
commutes with the derived direct images under smooth maps and with the restrictions to open and
closed substacks.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_derivedChartImage_scalarExtension_iso`: direct images.
* `FurtherNotions.WebsterWilliamson.nonempty_closedCohomology_scalarExtension_iso`: restrictions.
* `FurtherNotions.WebsterWilliamson.nonempty_scalarExtension_kernelPiece_iso`: the pieces of the weight
  filtration of a coloured diagram.
-/

open CategoryTheory DerivedCategory Functor Limits ModuleCat WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

/-- The restriction of scalars commutes with inverse images. -/
def scalarRestrictionInverseImageIso {φ : QuotientStack.Map S T} (hφ : φ.IsSmooth) :
    scalarRestriction T F A O ⋙ QuotientStack.inverseImage hφ A ≅
      QuotientStack.inverseImage hφ O ⋙ scalarRestriction S F A O :=
  Iso.refl _

variable [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O]

/-- The extension of scalars commutes with derived direct images under smooth maps. -/
theorem nonempty_derivedChartImage_scalarExtension_iso {φ : QuotientStack.Map S T}
    (hφ : φ.IsSmooth) :
    Nonempty ((QuotientStack.inverseImage (F := F) hφ A).rightAdjoint.rightDerivedFunctorPlus ⋙
      (scalarExtension T F A O).mapDerivedPlus ≅ (scalarExtension S F A O).mapDerivedPlus ⋙
        (QuotientStack.inverseImage hφ O).rightAdjoint.rightDerivedFunctorPlus) := by
  have := (extensionRestrictionAdjunction S F A O).rightAdjoint_preservesLimits
  exact nonempty_directImage_mapDerivedPlus_iso hφ (restrictionExtensionAdjunction S F A O)
    (restrictionExtensionAdjunction T F A O) (scalarRestrictionInverseImageIso F A O hφ)

variable {F A O} in
omit [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] in
theorem isZero_restriction_scalarExtension {U : OpenPart S} {K : Charts.WeilSheaf S F A}
    (hK : IsZero ((Charts.restriction F A U).obj K)) :
    IsZero ((Charts.restriction F O U).obj ((scalarExtension S F A O).obj K)) :=
  (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ by
    have := (isZero_restriction_iff_subsingleton _).1 hK p hp
    exact (CoextendScalars.equiv _ (K.obj.obj (.op p))).toEquiv.subsingleton

variable {F A O} in
omit [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] in
theorem isZero_restriction_scalarRestriction {U : OpenPart S} {K : Charts.WeilSheaf S F O}
    (hK : IsZero ((Charts.restriction F O U).obj K)) :
    IsZero ((Charts.restriction F A U).obj ((scalarRestriction S F A O).obj K)) :=
  (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
    (isZero_restriction_iff_subsingleton _).1 hK p hp

/-- The extension of scalars commutes with the restrictions to closed substacks. -/
theorem nonempty_closedPart_scalarExtension_iso (U : OpenPart S) (b : Bool) :
    Nonempty (Charts.closedPart F A U b ⋙ (scalarExtension S F A O).mapDerivedPlus ≅
      (scalarExtension S F A O).mapDerivedPlus ⋙ Charts.closedPart F O U b) := by
  have := (extensionRestrictionAdjunction S F A O).rightAdjoint_preservesLimits
  exact nonempty_closedPart_mapDerivedPlus_iso (extensionRestrictionAdjunction S F A O)
    (restrictionExtensionAdjunction S F A O) (fun _ ↦ isZero_restriction_scalarExtension)
      (fun _ ↦ isZero_restriction_scalarRestriction) b

variable {F} in
/-- The extension of scalars for sheaves on an open substack, when `O` is a finite projective
`A`-algebra with a Frobenius form. Its sections are the linear maps from `O` to the sections, which
are the tensor product with `O` only for such algebras (`nonempty_extendScalars_iso`). -/
def openScalarExtension (V : OpenPart S) : Sheaf (Charts.openTopology F V) (ModuleCat.{0} A) ⥤
    Sheaf (Charts.openTopology F V) (ModuleCat.{0} O) :=
  sheafCompose _ (coextendScalars.{0, 0, 0} (algebraMap A O))

instance (V : OpenPart S) : (openScalarExtension (F := F) A O V).Additive where

instance (V : OpenPart S) : PreservesLimits (openScalarExtension (F := F) A O V) :=
  (sheafComposeAdjunction (Charts.openTopology F V)
    (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O))).rightAdjoint_preservesLimits

instance (V : OpenPart S) : PreservesColimits (openScalarExtension (F := F) A O V) :=
  (sheafComposeAdjunction (Charts.openTopology F V)
    (coextendRestrictScalarsAdj.{0} A O)).leftAdjoint_preservesColimits

/-- The extension of scalars commutes with the cohomology of the restrictions to closed
substacks. -/
theorem nonempty_closedCohomology_scalarExtension_iso (U V : OpenPart S) (b : Bool) (j : ℤ) :
    Nonempty (closedCohomology F A U V b j ⋙ openScalarExtension A O V ≅
      (scalarExtension S F A O).mapDerivedPlus ⋙ closedCohomology F O U V b j) := by
  obtain ⟨e⟩ := nonempty_closedPart_scalarExtension_iso F A O U b
  let T := scalarExtension S F A O
  let i : Charts.restriction F A V ⋙ openScalarExtension A O V ≅ T ⋙ Charts.restriction F O V :=
    Iso.refl _
  let i' := isoWhiskerLeft (Charts.closedPart F A U b) (T.mapDerivedPlusHomologyIso j).symm ≪≫
    isoWhiskerRight e (Plus.homologyFunctor _ j)
  exact ⟨isoWhiskerLeft (Charts.closedPart F A U b ⋙ Plus.homologyFunctor _ j) i ≪≫
    isoWhiskerRight i' (Charts.restriction F O V)⟩

section

variable {F A O} {M : ℕᵒᵖ ⥤ ModuleCat.{0} A} {M' : ℕᵒᵖ ⥤ ModuleCat.{0} O}
  (β : M ⋙ coextendScalars.{0, 0, 0} (algebraMap A O) ≅ M') (Z : Set (SemiInvariant S)) (v : Aˣ)

/-- The extension of scalars of a sheaf of locally constant functions. -/
def scalarExtensionLocallyConstantIso :
    (scalarExtension S F A O).obj (locallyConstantSheaf F M (scalarAut M v) Z) ≅
      locallyConstantSheaf F M' (scalarAut M' (Units.map (algebraMap A O).toMonoidHom v)) Z :=
  (unitTwistOne S F).symm.app _ ≪≫ twistedExtensionLocallyConstantIso F β Z 1 v ≪≫
    eqToIso (by rw [one_mul])

include β in
/-- The extension of scalars of a piece of the weight filtration. -/
theorem nonempty_scalarExtension_kernelPiece_iso {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ}
    {κ : ∀ t, W.Corner (m t)} (I : ι → ℕ) (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) :
    Nonempty ((scalarExtension (W.stack k) F A O).mapDerivedPlus.obj
      (Web.kernelPiece I hκ F M (scalarAut M v)) ≅ Web.kernelPiece I hκ F M'
        (scalarAut M' (Units.map (algebraMap A O).toMonoidHom v))) := by
  let φ := (W.fromRefined (Web.kernelColumns κ I)).map k
  have hφ : φ.IsSmooth := W.isSmooth_fromRefined _ k
  obtain ⟨e⟩ := nonempty_derivedChartImage_scalarExtension_iso F A O hφ
  obtain ⟨e'⟩ := nonempty_closedPart_scalarExtension_iso F A O
    (Web.nonzeroPart (Web.isBlockUnion_kernelEntries I hκ) k) false
  exact ⟨e.app _ ≪≫ (QuotientStack.inverseImage hφ O).rightAdjoint.rightDerivedFunctorPlus.mapIso
    (e'.app _ ≪≫ (Charts.closedPart F O _ false).mapIso ((singlePlusIso _).app _ ≪≫
      (Plus.singleFunctor _ 0).mapIso (scalarExtensionLocallyConstantIso β ∅ v)))⟩

end

end FurtherNotions.WebsterWilliamson
