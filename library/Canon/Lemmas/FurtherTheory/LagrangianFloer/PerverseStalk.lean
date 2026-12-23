/-
Stalks of the perverse sheaf of a pair of Lagrangians at clean points of the intersection.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingStalk

/-!
# Stalks of the perverse sheaf of a pair

Where the function of a chart is a sum of squares, the stalk of the perverse sheaf of two
Lagrangians has rank one, over every commutative ring.

## Main results

* `FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair.homology_stalk`: the stalk.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k]

/-- The stalks of a shifted complex. -/
def stalkShiftEquiv {P : TopCat.{0}} (x : P) (V : SheafComplex k P) (a : ℤ) {i l : ℤ}
    (h : a + i = l) : ((stalkFunctor k x).obj (V⟦a⟧)).homology i ≃ₗ[k]
      ((stalkFunctor k x).obj V).homology l :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (.up ℤ) i).mapIso
    (((stalkFunctor k x).commShiftIso a).app V) ≪≫
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (.up ℤ) 0).shiftIso a i l h).app
        ((stalkFunctor k x).obj V)).toLinearEquiv

variable {n d : ℕ} {L : LagrangianPair n} (F : LZeroChartFamily L d) (z : F.critical)

/-- The stalks of the vanishing cycles of a family, before their shift. -/
def stalkFamilyEquiv {i l : ℤ} (h : (n : ℤ) - 1 + i = l) :
    ((stalkFunctor k (U := TopCat.of F.critical) z).obj (F.vanishingCycles k)).homology i ≃ₗ[k]
      ((stalkFunctor k (U := TopCat.of F.critical) z).obj (LagrangianFloer.vanishingCycles k
        F.potentialMap F.isDoubleCovering F.potentialMap_eq_zero)).homology l :=
  stalkShiftEquiv (P := TopCat.of F.critical) z _ _ h

variable {X : TopCat.{0}} {j : X → L.ambient} {hj : IsIntersection L j}
  {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}

/-- The stalk of a complex which is given by the vanishing cycles of the charts. -/
def stalkImageEquiv (θ : InverseImageIso k (F.toIntersection hj) K.obj (F.vanishingCycles k))
    (i : ℤ) :
    ((stalkFunctor k (F.toIntersection hj z)).obj K.obj).homology i ≃ₗ[k]
      ((stalkFunctor k (U := TopCat.of F.critical) z).obj (F.vanishingCycles k)).homology i :=
  homologyEquiv (DerivedCategory.Q.mapIso
    ((stalkImageIso k (F.toIntersection hj) z).app K.obj).symm ≪≫
      derivedIso (moduleStalk k (X := TopCat.of F.critical) z) θ) i

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : Y} {m : ℕ}
  {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) F.base}
  (h₀ : (x₀, (0 : Fin m → ℂ)) ∈ e.source)
  (he : ∀ p ∈ e.source, F.potentialMap (e p) = ∑ i, p.2 i ^ 2) (hz : e (x₀, 0) = z.1)
include h₀ he hz

/-- **The stalk of the perverse sheaf where the function of a chart is a sum of `m` squares** has
rank one, in degree `m - n`. -/
theorem IsPerverseSheafOfPair.homology_stalk (h : IsPerverseSheafOfPair k hj K) :
    Nonempty (((stalkFunctor k (F.toIntersection hj z)).obj K.obj).homology ((m : ℤ) - n) ≃ₗ[k] k) ∧
      ∀ i ≠ (m : ℤ) - n,
        IsZero (((stalkFunctor k (F.toIntersection hj z)).obj K.obj).homology i) := by
  obtain ⟨-, θ, -⟩ := h
  obtain ⟨⟨a⟩, ha⟩ := stalk_vanishingCycles (k := k) F.isDoubleCovering F.potentialMap_eq_zero
    h₀ he z hz
  refine ⟨⟨((stalkImageEquiv F z (θ F) _).trans (stalkFamilyEquiv F z (by ring))).trans a⟩,
    fun i hi => ?_⟩
  have := ModuleCat.subsingleton_of_isZero (ha (n - 1 + i) (by lia))
  have := ((stalkImageEquiv F z (θ F) i).trans (stalkFamilyEquiv F z rfl)).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end FurtherTheory.LagrangianFloer

end
