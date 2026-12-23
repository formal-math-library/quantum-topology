/-
Pull back of vanishing cycles with coefficients in a double cover of square roots.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SquareRootCone

/-!
# Pull back of vanishing cycles twisted by a double cover of square roots

The isomorphisms of the vanishing cycles of a double cover with those twisted by the square roots of
a function are compatible with pull back.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (sqrtCover sqrtDeck twistedNearbyComparison
  twistedVanishingCyclesPullback sqrtCoverMap sqrtBaseChange logSqrtBaseChange
  twistedNearbyComparison_baseChange logSqrtCoverMap restrictedCochains restrictedCochainsPullback)

variable (k : Type) [Field k] {U U' P P' : TopCat.{0}}

section Pullback

variable {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U} (h : j ≫ i = i' ≫ G)
  {f φ : U → ℂ} {f' φ' : U' → ℂ} (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u))
  {q : Over U} {τ : q ⟶ q} {q' : Over U'}
  {τ' : q' ⟶ q'} (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)
  (u : q ⟶ sqrtCover φ) (hu : τ ≫ u = u ≫ sqrtDeck φ) (u' : q' ⟶ sqrtCover φ')
  (hu' : τ' ≫ u' = u' ≫ sqrtDeck φ')
  (hmu : (Over.map G).map u' ≫ sqrtCoverMap G hφ = m ≫ u)

include hmu in
theorem toLogSqrtCover_naturality : (Over.map G).map (toLogSqrtCover (f := f') u') ≫
    logSqrtCoverMap G hf hφ = logCoverMap hf m ≫ toLogSqrtCover (f := f) u := by
  ext p
  have e := ConcreteCategory.congr_hom (congrArg CommaMorphism.left hmu) p.1.1
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact (ConcreteCategory.congr_hom (Over.w m) p.1.1).symm
  · exact congrArg (fun a : (sqrtCover φ).left => a.1.2) e

set_option maxHeartbeats 400000 in
include hmu in
theorem toOddVanishingCycles_naturality :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).map
        (toOddVanishingCycles k (f := f) i u hu) ≫ oddVanishingCyclesPullback k h hf m hm =
      ((CochainComplex.mappingCone.mapHomologicalComplexIso (twistedNearbyComparison k f φ i)
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
      CochainComplex.mappingCone.map _ (twistedNearbyComparison k f' φ' i')
        (sqrtBaseChange k h hφ) (logSqrtBaseChange k h hf hφ)
        (twistedNearbyComparison_baseChange k h hf hφ)) ≫
      toOddVanishingCycles k (f := f') i' u' hu' :=
  oddConeBaseChange_naturality (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) j) (restrictedCochainsPullback k h) _ _ u hu
    (toLogSqrtCover u) (toLogSqrtCover_comm u hu) (toLogSqrtCover_projection u) _ _ u' hu'
    (toLogSqrtCover u') (toLogSqrtCover_comm u' hu') (toLogSqrtCover_projection u')
    (sqrtCoverMap G hφ) (Over.OverMorphism.ext rfl) (logSqrtCoverMap G hf hφ)
    (Over.OverMorphism.ext rfl) (Over.OverMorphism.ext rfl) m hm (logCoverMap hf m)
    (logCoverMap_comm hf m hm) (Over.OverMorphism.ext rfl) hmu
    (toLogSqrtCover_naturality hf hφ m u u' hmu)

include hmu in
/-- The isomorphisms of vanishing cycles are natural. -/
theorem twistedVanishingCyclesIso_naturality [IsIso u] [IsIso u'] (n : ℕ) :
    twistedVanishingCyclesPullback k h hf hφ n ≫ (twistedVanishingCyclesIso k i' u' hu' n).hom =
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).map
          (twistedVanishingCyclesIso k i u hu n).hom ≫
        (((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex
            (ComplexShape.up ℤ)).commShiftIso ((n : ℤ) - 1)).hom.app _ ≫
          (oddVanishingCyclesPullback k h hf m hm)⟦(n : ℤ) - 1⟧' :=
  comp_map_shift (((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex
    (ComplexShape.up ℤ)).commShiftIso ((n : ℤ) - 1)).hom _
    (toOddVanishingCycles_naturality k h hf hφ m hm u hu u' hu' hmu)

end Pullback

end FurtherTheory.LagrangianFloer

end
