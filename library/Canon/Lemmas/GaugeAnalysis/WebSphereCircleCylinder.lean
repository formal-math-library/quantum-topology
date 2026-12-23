/-
A good cobordism over a closed manifold with points.
-/
import Canon.Lemmas.GaugeAnalysis.WebChainMapValues
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.GaugeAnalysis.WebSphereCircleData

/-!
# The cylinder over the circle times the sphere

On the circle times the sphere, marked by the whole manifold and the circle over a pole, no
connection is flat.  So nothing on the product cylinder over these data has limits: the cylinder
is good up to every index, has no index anywhere and induces the zero map and no other.

## Main results

* `GaugeAnalysis.WebSphereCircle.not_hasLimits`: no connection on the cylinder has limits.
* `GaugeAnalysis.WebSphereCircle.exists_isGoodUpTo_cobordism`: a good cobordism between closed
  manifolds with points, and the map it induces.
-/

open Set
open InstantonWeb FarTopology.Excision
open SphereCircle (Y sphereAtlas sphereMetric curve)

noncomputable section

namespace GaugeAnalysis.WebSphereCircle

/-- The product cylinder over the data. -/
def cylinder :=
  WebProductCylinder.cobordism floerData.isOriented floerData.convex_domain floerData.metric
    floerData.perturbation

/-- No connection on the cylinder has limits, as there is no critical point. -/
theorem not_hasLimits (T : cylinder.Triple) : ¬ cylinder.HasLimits T := fun h =>
  SphereCircle.not_mem_criticalSet T.2.1 h.1

/-- Nothing on the cylinder is an instanton or has an index. -/
theorem not_isInstanton_not_hasIndex (T : cylinder.Triple) :
    ¬ cylinder.IsInstanton T ∧ ∀ d, ¬ cylinder.HasIndex T d :=
  ⟨fun h => SphereCircle.not_mem_criticalSet T.2.1 h.1, fun _ h => not_hasLimits T h.1⟩

/-- The cylinder is good up to every index. -/
theorem isGoodUpTo_cylinder (k : ℤ) : cylinder.IsGoodUpTo k := fun T h =>
  absurd h (not_isInstanton_not_hasIndex T).1

/-- **A good cobordism between closed manifolds with points:** it is good up to every index, has
no instanton, and induces the zero map and no other. -/
theorem exists_isGoodUpTo_cobordism :
    ∃ X : CylinderCobordism floerData.metric floerData.perturbation floerData.metric
        floerData.perturbation (univ ×ˢ (∅ : Set Y)) (univ ×ˢ (univ : Set Y) : Set (ℝ × Y))
        (univ ×ˢ curve),
      Nonempty Y ∧ (∀ k, X.IsGoodUpTo k) ∧ (∀ T, ¬ X.IsInstanton T) ∧
        ∀ f : floerData.homology →ₗ[ZMod 2] floerData.homology, X.InducesMap f ↔ f = 0 :=
  ⟨cylinder, ⟨SphereCircle.upper⟩, isGoodUpTo_cylinder,
    fun T => (not_isInstanton_not_hasIndex T).1,
    fun _ => cylinder.inducesMap_iff_eq_zero (isGoodUpTo_cylinder 1)
      (fun T h => absurd h (not_isInstanton_not_hasIndex T).1)⟩

end GaugeAnalysis.WebSphereCircle

end
