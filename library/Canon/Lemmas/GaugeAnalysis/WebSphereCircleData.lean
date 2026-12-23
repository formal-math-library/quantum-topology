/-
The instanton complex of the circle times the sphere marked by a circle over a pole.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircleMarking
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good

/-!
# Data for the complex on a closed manifold with points

On the circle times the sphere, marked by the whole manifold and the circle over a pole, no
connection is flat.  So the perturbation with no terms is good up to every index, the product
metric gives data for the complex, there is no generator, and the homology is zero: this closed
manifold differs from the manifold with no points, whose homology has dimension one.

## Main results

* `GaugeAnalysis.WebSphereCircle.isGoodUpTo_nil`: goodness up to every index.
* `GaugeAnalysis.WebSphereCircle.exists_floerData`: data with no generator and with homology zero.
-/

open Set
open InstantonWeb FarTopology.Excision
open SphereCircle (Y sphereAtlas sphereMetric curve)

noncomputable section

namespace GaugeAnalysis.WebSphereCircle

/-- No connection being flat, the perturbation with no terms is good up to every index. -/
theorem isGoodUpTo_nil (k : ℤ) :
    IsGoodUpTo sphereMetric ([] : Perturbation sphereAtlas (univ : Set Y) curve) k :=
  (Supplements.isGoodUpTo_iff_isGoodOver SphereCircle.isOriented_sphereAtlas
    fun _ => convex_univ).2 fun c h => absurd h (SphereCircle.not_mem_criticalSet c)

/-- The data: the product metric and no perturbation. -/
def floerData : FloerData (M := Y) (modelWithCornersSelf ℝ (Coord 3)) (∅ : Set Y) univ curve where
  atlas := sphereAtlas
  isOriented := SphereCircle.isOriented_sphereAtlas
  convex_domain _ := convex_univ
  metric := sphereMetric
  perturbation := []
  isGood := isGoodUpTo_nil 2

/-- The charts are convex. -/
theorem convex_domain (i : floerData.atlas.Index) : Convex ℝ (floerData.atlas.domain i) :=
  convex_univ

/-- There is no generator. -/
theorem isEmpty_criticalClass : IsEmpty floerData.CriticalClass :=
  ⟨fun x => Quot.inductionOn x fun c => SphereCircle.not_mem_criticalSet c.1 c.2⟩

/-- The homology is zero. -/
theorem subsingleton_homology : Subsingleton floerData.homology := by
  have := isEmpty_criticalClass
  exact (Submodule.Quotient.mk_surjective floerData.boundaries).subsingleton

/-- **A closed manifold with points, convex data and no generator:** the homology is zero. -/
theorem exists_floerData :
    Nonempty Y ∧ CompactSpace Y ∧
      ∃ a : FloerData (M := Y) (modelWithCornersSelf ℝ (Coord 3)) (∅ : Set Y) univ curve,
        (∀ i, Convex ℝ (a.atlas.domain i)) ∧ IsEmpty a.CriticalClass ∧ Subsingleton a.homology :=
  ⟨⟨SphereCircle.upper⟩, inferInstance, floerData, convex_domain, isEmpty_criticalClass,
    subsingleton_homology⟩

end GaugeAnalysis.WebSphereCircle

end
