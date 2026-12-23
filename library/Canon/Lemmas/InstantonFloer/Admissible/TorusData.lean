/-
The flat three-torus with a marked circle as data for the instanton homology of admissible bundles.
-/
import Canon.InstantonFloer.Admissible.FloerData
import Canon.Lemmas.GaugeAnalysis.TwistedTorusPair
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass

/-!
# The three-torus as an admissible input

On the flat three-torus the bundle whose `w₂` is dual to a coordinate circle is admissible.  Without
perturbation it has two marked flat connections, which differ by a gauge transformation only of
determinant minus one.  The torus serves the tests of the instanton complex.

## Main definitions

* `InstantonFloer.Admissible.TorusModel.data`: the data.
* `InstantonFloer.Admissible.TorusModel.criticalPoint`: the two flat connections.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis.TwistedTorus (dualCircle circleConnection flippedConnection thirdPhase)

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

/-- The torus where the third coordinate is an integer. -/
def crossTorus : FibreSurface (𝓡 3) Torus :=
  .ofMap (θ := thirdPhase) GaugeAnalysis.TwistedTorus.contMDiff_thirdPhase
    (fun m => Manifold.FlatTorus.norm_torusPhase _ m)
    fun m _ => GaugeAnalysis.TwistedTorus.angularForm_thirdPhase_ne_zero m

/-- The circle crosses it once. -/
theorem dualCircle_inter_crossTorus :
    dualCircle ∩ crossTorus.carrier = {Manifold.FlatTorus.proj (0 : Coord 3)} :=
  GaugeAnalysis.TwistedTorus.dualCircle_inter_thirdPhase

variable (h : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 5)

/-- The flat three-torus with a coordinate circle, without perturbation. -/
def data : FloerData (Manifold.FlatTorus.orientation 3) dualCircle where
  t2Space := inferInstance
  compactSpace := inferInstance
  boundarylessManifold := inferInstance
  connectedSpace := InstantonFloer.TorusAxis.connectedSpace
  isAdmissible := ⟨crossTorus, GaugeAnalysis.TwistedTorus.isTransverseCurve_dualCircle, by
    rw [dualCircle_inter_crossTorus, ncard_singleton]
    exact odd_one⟩
  atlas := atlas
  isPositive i := ⟨convex_ball _ _, fun x _ => GaugeAnalysis.TwistedTorus.frameSign_chart i x⟩
  isOriented := GaugeAnalysis.TwistedTorus.isOriented_atlas
  metric := metric
  perturbation := []
  isGood := h

/-- The two marked flat connections, which have one underlying connection. -/
def criticalPoint (b : Bool) : (data h).toWebData.CriticalPoint :=
  bif b then ⟨circleConnection, GaugeAnalysis.TwistedTorus.circleConnection_nondegenerate.1⟩
    else ⟨flippedConnection, GaugeAnalysis.TwistedTorus.zero_mem_criticalSet _⟩

/-- They are two generators. -/
theorem injective_criticalPoint :
    Function.Injective fun b => (Quot.mk _ (criticalPoint h b) : (data h).CriticalClass) := by
  have hne : (Quot.mk _ (criticalPoint h true) : (data h).CriticalClass) ≠
      Quot.mk _ (criticalPoint h false) := fun e =>
    let ⟨τ, hτ⟩ := (GaugeAnalysis.criticalClass_eq_iff _ _ _).1 e
    GaugeAnalysis.TwistedTorus.flippedConnection_not_isIso τ hτ
  rintro (_ | _) (_ | _) e
  exacts [rfl, (hne e.symm).elim, (hne e).elim, rfl]

end InstantonFloer.Admissible.TorusModel

end
