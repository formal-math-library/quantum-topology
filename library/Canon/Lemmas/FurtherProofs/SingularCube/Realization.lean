/-
The orbifold of all changes of a cube of links in the 3-sphere, with a metric and a bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Slice
import Canon.Lemmas.FurtherProofs.SingularCube.CubeMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.GraphRegion
import Canon.Lemmas.FurtherProofs.SingularCube.Ring
import Canon.Lemmas.FurtherProofs.SingularForms.SphereFrame

/-!
# The orbifold of all changes of a cube

The links of a cube lie in the surface of all their changes along the graphs of functions.  The
product of the line with the 3-sphere is an orbifold with the cone angle `π` along this surface.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization X m`: a metric and a bundle on this orbifold,
  with data of the instanton homology of the links.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.isSmoothFunction_comp`: smooth functions on
  the 3-sphere are smooth on the slices.
-/

open Metric Set Manifold SingularInstanton
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {N : ℕ}

/-- **The orbifold of all changes** of a cube of links in the 3-sphere, with a metric and a bundle.
Each ball shows the pictures `m`, …, `1`, `0`.  Where and when the balls show the pictures of a
link, the orbifold is the cylinder over a slice. -/
structure SaddleCube.Realization (X : SaddleCube N) (m : ℕ) where
  /-- The 3-sphere near the arc. -/
  ground : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  base_ground : ground.base = sphereFrame
  image_arc_subset (v : Fin N → Fin 3) : (X.link v).arc '' Icc 0 1 ⊆ interior ground.core
  disjoint_region (i : Fin N) : Disjoint (closure ground.region) (X.ball i '' closedBall 0 2)
  exists_isRing : ∃ τ, X.IsRing ground τ
  /-- The equations of the saddles. -/
  saddles : SaddleEquations
  /-- The equations of the links. -/
  equations : CubeEquations saddles (fun v => (X.link v).link.carrier) X.ball
  /-- The metric. -/
  frame : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
    (ConeManifold (equations.surface X.isSaddleCube m)) 4
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  isTotal : ground.IsTotal bundle
  /-- Data of the instanton homology of the links. -/
  slice : (Fin N → Fin 3) → FloerSlice
  /-- The points of the slices are those of the 3-sphere. -/
  homeo (v : Fin N → Fin 3) : (slice v).Space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  isLocalDiffeomorphAt (v : Fin N → Fin 3) (x : (slice v).Space) :
    OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold (equations.cone v)) (𝓡 3) (𝓡 3)
      (homeo v) x
  subset_agreeSet (v : Fin N → Fin 3) :
    closure ground.region ⊆ ground.link.agreeSet (equations.cone v)
  isSlice (v : Fin N → Fin 3) : ground.IsSlice (equations.cone v) (slice v).datum (homeo v)
  isStill (v : Fin N → Fin (m + 1)) :
    (slice (pictures v)).bundle.cylinder.toMetricBundle.IsIdentification bundle.toMetricBundle
      ((equations.surface X.isSaddleCube m).part
        ((Homeomorph.refl ℝ).prodCongr (homeo (pictures v))) (isOpen_stillRegion X.isSaddleCube v))
  /-- Functions along whose graphs the links lie. -/
  graph : (Fin N → Fin (m + 1)) → C^∞⟮𝓡 3, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; 𝓘(ℝ), ℝ⟯
  mem_stillRegion (v : Fin N → Fin (m + 1)) (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    |p.1 - graph v p.2| ≤ 3 → p ∈ stillRegion X.ball v
  eventually_graph_eq_outerLevel (v : Fin N → Fin (m + 1)) :
    ∀ᶠ y in 𝓝ˢ (⋃ i, X.ball i '' Metric.ball 0 (3 / 2))ᶜ, graph v y = outerLevel v
  eventually_graph_eq_innerLevel (v : Fin N → Fin (m + 1)) (i : Fin N) :
    ∀ᶠ y in 𝓝ˢ (X.ball i '' closedBall 0 1), graph v y = innerLevel v i
  graph_mem (v : Fin N → Fin (m + 1)) (i : Fin N) : ∀ y ∈ X.ball i '' Metric.ball 0 (3 / 2),
    graph v y ∈ uIcc (outerLevel v) (innerLevel v i)
  graph_add_two_le (v w : Fin N → Fin (m + 1)) : w < v → ∀ y, graph v y + 2 ≤ graph w y

variable {X : SaddleCube N} {m : ℕ}

/-- Smooth functions on the 3-sphere are smooth on the slices. -/
theorem SaddleCube.Realization.isSmoothFunction_comp (R : X.Realization m) (v : Fin N → Fin 3)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    IsSmoothFunction (𝓡 3) (f ∘ R.homeo v) :=
  isSmoothFunction_iff.2 fun x => by
    obtain ⟨j, e, he, hj⟩ := R.isLocalDiffeomorphAt v x
    have h1 := (hf.comp ConeManifold.contMDiff_proj).contMDiffAt.comp (lift x)
      (he.contMDiffAt he.lift_mem_source)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      continuous_proj.continuousAt.eventually (by rwa [proj_lift])] with y hy hy'
    exact congrArg f (hy'.trans (he.proj_apply hy).symm)

end FurtherProofs.SingularCube
