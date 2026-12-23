/-
The instanton homology of the empty web.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Conical
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.EvenTrajectory
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.ParallelSection
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoundForm
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoundTerm
import Canon.Lemmas.GaugeAnalysis.WebHomologyValues
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver

/-!
# The instanton homology of the empty web

The 3-sphere with the Hopf link at infinity has a metric that is round away from the link and on
the charts.  For this metric the empty perturbation is good, the flat marked connections form one
class, and no trajectory has index one.  So the homology is one-dimensional.

## Main definition

* `GaugeAnalysis.EmptyWebValue.roundSharpData`: sharp data of the empty web with the round metric.

## Main results

* `GaugeAnalysis.EmptyWebValue.isEmpty_trajectory`: no trajectory has index one.
* `GaugeAnalysis.EmptyWebValue.nonempty_homology_equiv`: the homology is one-dimensional.
-/

open scoped Manifold ContDiff
open InstantonWeb GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas FurtherProofs.Orbifold.Official

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

variable {r : ℝ} (hr : 0 < r)

private theorem isOriented_flatAtlas : (flatAtlas hr).IsOriented :=
  isOriented_of_isPositiveAtlas (isPositiveAtlas_flatAtlas hr)

private theorem connectedSpace_threeSphere : ConnectedSpace ThreeSphere :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)

/-- Sharp data of the empty web: the round metric and no perturbation. -/
def roundSharpData : SharpData Web.empty where
  ball := ⟨r, hr, by simp [Web.empty]⟩
  orientedData.val :=
    { atlas := flatAtlas hr
      isOriented := isOriented_flatAtlas hr
      convex_domain := convex_band
      metric := roundMetric hr
      perturbation := []
      isGood :=
        have := connectedSpace_threeSphere
        isGoodUpTo_of_hasPositiveTerm (roundMetric hr) (isOriented_flatAtlas hr) convex_band
          (hasPositiveTerm_roundMetric (isOriented_flatAtlas hr)) (by norm_num)
          (fun c hm _ hγ h =>
            eq_zero_of_covDeriv_eq_zero c ((mem_criticalSet_nil_iff _ _).1 hm).2 hγ h) 2 }
  orientedData.property := ⟨isPositiveAtlas_flatAtlas hr, fun _ => isConicalAt_flatAtlas hr⟩

/-- **No trajectory has index one.** -/
theorem isEmpty_trajectory (x y : (roundSharpData hr).data.CriticalClass) :
    IsEmpty ((roundSharpData hr).data.Trajectory x y) := by
  refine ⟨fun ⟨⟨m, C⟩, hm, β, hβ, h, h1, _⟩ => ?_⟩
  obtain ⟨v, s, hv⟩ := exists_isContactForm_roundMetric (isOriented_flatAtlas hr)
  have := connectedSpace_threeSphere
  have h2 := even_of_hasIndex (roundMetric hr) (isOriented_flatAtlas hr) convex_band hv
    (fun B hB => (Supplements.isGoodOver (roundSharpData hr).data.isGood
      ⟨m.bundle, B, hB.1, m.spin, m.isMarking⟩ hB).1)
    hm.1 hβ.1 h h1
  exact absurd h2 (by decide)

/-- The flat marked connection. -/
def flatPoint : (roundSharpData hr).data.CriticalPoint :=
  ⟨⟨flatBundle hr, 0, isConnection_zero hr, arcLift hr, isMarking_arcLift hr⟩,
    mem_criticalSet_zero hr (roundMetric hr) _⟩

/-- **There is one class of flat marked connections.** -/
instance : Unique (roundSharpData hr).data.CriticalClass where
  default := Quot.mk _ (flatPoint hr)
  uniq x := Quot.inductionOn x fun m => Quot.sound (exists_isIso (hr := hr) m.1 (flatPoint hr).1
    ((mem_criticalSet_nil_iff _ _).1 m.2).2 ((mem_criticalSet_nil_iff _ _).1 (flatPoint hr).2).2)

/-- **The homology of the empty web is one-dimensional.** -/
theorem nonempty_homology_equiv :
    Nonempty ((roundSharpData hr).homology ≃ₗ[ZMod 2] ZMod 2) :=
  nonempty_homology_equiv_of_unique _ (isEmpty_trajectory hr)

end GaugeAnalysis.EmptyWebValue

end
