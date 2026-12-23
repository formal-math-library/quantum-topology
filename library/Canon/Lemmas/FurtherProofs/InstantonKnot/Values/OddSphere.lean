/-
A bundle which is odd on a sphere has no flat connections.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Geometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.FlatSphere
import Canon.Lemmas.Surface.SphereType

/-!
# Bundles that are odd on a sphere

A flat connection on a bundle is trivial on spheres, so the bundle is even there.  If it is odd on
some sphere, there are no flat connections: the functional has no critical points without any
perturbation, the auxiliary data are good, and the homology vanishes.

## Main results

* `FurtherProofs.InstantonKnot.notMem_criticalSet`: there are no flat connections.
* `FurtherProofs.InstantonKnot.exists_subsingleton_homology_of_notMem`: without flat connections
  some data have no homology.
* `FurtherProofs.InstantonKnot.exists_subsingleton_homology_of_orientedFrame`: data without
  homology.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A : Marked}

/-- **Odd spheres exclude flat connections.** -/
theorem notMem_criticalSet (hA : IsOddSurface A.curve A.surface 0)
    {a : BifoldAtlas 3 (𝓡 3) A.Y (∅ : Set A.Y)} (ha : a.IsOriented) (g : BifoldMetric a)
    (c : MarkedConnection a univ A.curve) :
    c.form ∉ criticalForms g ([] : Perturbation a univ A.curve) c.spin := fun hc => by
  obtain ⟨e⟩ := hA.isOfType.nonempty_homeomorph_sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace {y // A.surface y = 1} := e.toHomotopyEquiv.simplyConnectedSpace
  exact Nat.not_even_iff_odd.2 hA.odd_ncard <| even_ncard_of_flat ha
    (fun i x hx => FarTopology.Excision.ParallelFrame.curvature_eq_zero g c.spin hc hx)
    A.contMDiff_surface A.norm_surface A.regular_surface hA.isTransverseCurve

/-- If there are no flat connections and the manifold has a frame, some auxiliary data have no
homology. -/
theorem exists_subsingleton_homology_of_notMem
    (h : ∀ {a : BifoldAtlas 3 (𝓡 3) A.Y (∅ : Set A.Y)}, a.IsOriented → ∀ (g : BifoldMetric a)
      (c : MarkedConnection a univ A.curve),
        c.form ∉ criticalForms g ([] : Perturbation a univ A.curve) c.spin)
    (f : InstantonFloer.Closed.OrientedFrame A.orientation) :
    ∃ (a : FloerData A.orientation A.curve) (d : OrientationData a), Subsingleton d.homology := by
  obtain ⟨e, g, hp, ho⟩ := exists_geometry f
  obtain ⟨ξ⟩ := nonempty_unitField f g
  let a := A.floerData hp ho g (π := []) ((Supplements.isGoodUpTo_iff_isGoodOver ho fun i =>
    (hp i).1).2 fun c hc => (h ho g c hc).elim)
  have : IsEmpty a.CriticalClass :=
    ⟨fun x => (Quot.exists_rep x).elim fun c _ => h ho g c.1 c.2⟩
  refine ⟨a, ⟨ξ, isEmptyElim, isEmptyElim⟩, ?_⟩
  infer_instance

/-- If the bundle is odd on a sphere and the manifold has a frame, some auxiliary data have no
homology. -/
theorem exists_subsingleton_homology_of_orientedFrame (hA : IsOddSurface A.curve A.surface 0)
    (f : InstantonFloer.Closed.OrientedFrame A.orientation) :
    ∃ (a : FloerData A.orientation A.curve) (d : OrientationData a), Subsingleton d.homology :=
  exists_subsingleton_homology_of_notMem (notMem_criticalSet hA) f

end FurtherProofs.InstantonKnot
