import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.NoPositions
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.GerbeLoops
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration

/-!
# Half-twisted crystals on bundles and the fibre over the module without labels

Sheaves on the gerbe of square roots are equivalent to the sheaves of the global family over the
module without labels, and one is half-twisted exactly when the other is half-twisted on the
curve.  So the half-twisted crystals on bundles are equivalent to the fibre of the automorphic
family.

## Main results

* `LanglandsTheory.isEquivalence_fromBunSheaves`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsSpectral (globalProjection tupleFibre)

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- Half twist on the curve passes along equivalences of sections over a tuple. -/
theorem isClosedUnderEquivalences_isHalfTwistedOnCurve :
    IsClosedUnderEquivalences (ω := globalOperations χ hχ)
      (β := pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (p := moduleFamilyProj k) {x | IsHalfTwistedOnCurve χ hχ x} :=
  fun _ _ _ γ hγ h => LanglandsSpectral.isHalfTwistedOnCurve_toFibre χ hχ γ hγ h

/-- An object over the module without labels has no colours, so its colours are half-twisted. -/
theorem isHalfTwisted_keepColours_moduleVertex
    (y : (fibre (globalProjection χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) : SSet.{u + 1}) _⦋0⦌) :
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ y.1) := by
  have hy : y.1.1 = nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0) := by
    obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 y.2
    obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
    exact hφ.symm.trans (ConcreteCategory.congr_hom ((nerve _).map_id _) _)
  intro e _ _
  refine ((isEmpty_partPoints _ (fun i => ?_) _).false e).elim
  change (FactorisationOperad.toFinPtd.obj
    (HeckeActionOperad.algebraPart.obj (y.1.1.obj i))).card = 0
  rw [hy]
  rfl

/-- **The half-twisted crystals on bundles are the fibre of the automorphic family over the
module without labels.** -/
theorem isEquivalence_fromBunSheaves [InnerFibration (globalProjection χ hχ)] :
    IsEquivalence (globalAutomorphicFamily.fromBunSheaves χ hχ) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  let M : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)
  have : Quasicategory (tupleFibre (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} 0))) :=
    quasicategory_fibre (globalProjection χ hχ) _
  have : Quasicategory (tupleFibre (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      M) := quasicategory_fibre (globalProjection χ hχ) M
  have hF := LevelFibre.isEquivalence_sectionsToFibre eq_bunPosition.{u, u} (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
    (bunIdentityPoint_algebra χ hχ) hp (IdentityPoints.descends_bunIdentityPoint χ hχ hp.1)
  let P : Set ((globalHeckeSheaves χ hχ) _⦋0⦌) := {x | IsHalfTwistedOnCurve χ hχ x ∧
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x)}
  have := mono_fibreMap_fullSubcomplex (globalProjection χ hχ) P M
  refine isEquivalence_of_range_eq_fullSubcomplex hF
    (Q := {y | IsHalfTwistedOnCurve χ hχ y.1})
    (fun a b g hg hb => IsClosedUnderEquivalences.mem_of_edge
      (isClosedUnderEquivalences_isHalfTwistedOnCurve χ hχ) g hg hb)
    (fibreMap (p := (InfinityCat.fullSubcomplex _ P).ι ≫ globalProjection χ hχ)
      (q := globalProjection χ hχ) (InfinityCat.fullSubcomplex _ P).ι rfl M)
    ((range_fibreMap_fullSubcomplex _ P M).trans (congrArg _ (Set.ext fun y =>
      ⟨fun h => h.1, fun h => ⟨h, isHalfTwisted_keepColours_moduleVertex χ hχ y⟩⟩)))
    (P := {F | ∀ e ∈ negLoops L, Prestack.IsNegatedBy (squareRootGerbe L).deRham F e})
    (Set.ext fun F => ⟨fun h => (globalHeckeSheaves.isHalfTwisted_ofSections χ hχ F h).1,
      fun h _ he => IdentityPoints.isNegatedBy_of_isHalfTwistedOnCurve χ hχ F h he⟩)
    (F' := globalAutomorphicFamily.fromBunSheaves χ hχ) ?_
  rfl

end LanglandsTheory

end
