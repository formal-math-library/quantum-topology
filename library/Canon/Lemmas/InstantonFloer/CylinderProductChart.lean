/-
Product charts of the cylinder over a manifold.
-/
import Canon.Lemmas.InstantonFloer.CylinderSign

/-!
# Product charts of the cylinder

* `InstantonFloer.OrientedCylinder.prodChart t φ`: the chart of the cylinder `[0, 1] × Y` made of
  the preferred chart of the segment at `t` and a chart `φ` of `Y`; it belongs to the smooth
  structure when `φ` does (`prodChart_mem_maximalAtlas`), and its coordinates are the coordinate
  of the segment followed by those of `φ` (`prodChart_apply_zero`, `prodChart_apply_succ`).
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.OrientedCylinder

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

/-- The chart of the cylinder `[0, 1] × Y` made of the preferred chart of the segment at `t` and
a chart `φ` of `Y`. -/
def prodChart (t : Icc (0 : ℝ) 1) (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin m))) :
    OpenPartialHomeomorph (Space m Y) (EuclideanHalfSpace (m + 1)) :=
  transChart ((chartAt (EuclideanHalfSpace 1) t).prod φ)

/-- The domain of `prodChart t φ` is the product of the domains of the chart at `t` and
of `φ`. -/
theorem mem_prodChart_source (t : Icc (0 : ℝ) 1)
    (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin m))) (p : Space m Y) :
    p ∈ (prodChart t φ).source ↔
      (toProd p).1 ∈ (chartAt (EuclideanHalfSpace 1) t).source ∧ (toProd p).2 ∈ φ.source := by
  rw [prodChart, mem_transChart_source]
  exact Iff.rfl

/-- The first coordinate of `prodChart t φ` is the coordinate of the segment. -/
theorem prodChart_apply_zero (t : Icc (0 : ℝ) 1)
    (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin m))) (p : Space m Y) :
    (prodChart t φ p).1 0 = (chartAt (EuclideanHalfSpace 1) t (toProd p).1).1 0 := by
  rw [prodChart, transChart_apply, halfSpaceProdHomeomorph_apply_zero]
  rfl

/-- The later coordinates of `prodChart t φ` are those of `φ`. -/
theorem prodChart_apply_succ (t : Icc (0 : ℝ) 1)
    (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin m))) (p : Space m Y) (j : Fin m) :
    (prodChart t φ p).1 j.succ = φ (toProd p).2 j := by
  rw [prodChart, transChart_apply, halfSpaceProdHomeomorph_apply_succ]
  rfl

/-- The product of the preferred chart of the segment at `t` with a chart of the smooth
structure of `Y` is a chart of the smooth structure of the cylinder. -/
theorem prodChart_mem_maximalAtlas [IsManifold (𝓡 m) ∞ Y] (t : Icc (0 : ℝ) 1)
    {φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin m))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 m) ∞ Y) :
    prodChart t φ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ (Space m Y) :=
  transChart_mem_maximalAtlas
    (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas t) hφ)

end InstantonFloer.OrientedCylinder
