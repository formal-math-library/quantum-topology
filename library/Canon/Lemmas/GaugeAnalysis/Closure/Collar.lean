/-
A collar of the boundary read with a depth coordinate, and the coordinates about the annuli.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Maps
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# Coordinates about the annuli of a sutured manifold

A collar of the boundary makes a point of `M` near the boundary a pair of a depth and a point of
the boundary.  A plane map `F` then gives coordinates `((z, r), θ)` about each annulus: the depth
is the first component of `F (r, θ)` and the height in the annulus the second.

## Main definitions

* `GaugeAnalysis.Closure.BoundaryCollar M`: a collar of the boundary.
* `GaugeAnalysis.Closure.BoundaryCollar.lift`: the point of given depth over a boundary point.
* `GaugeAnalysis.Closure.BoundaryCollar.arm`: the coordinates about an annulus.

## Main results

* `GaugeAnalysis.Closure.exists_boundaryCollar`: collars exist.
* `GaugeAnalysis.Closure.BoundaryCollar.isLocalDiffeomorphAt_arm`,
  `GaugeAnalysis.Closure.BoundaryCollar.eq_of_arm_eq`: the coordinates are coordinates.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open Manifold (halfLineCoord halfLineMk)
open Sutured (SuturedManifold boundaryCharts isManifold_boundaryCharts)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable (M) in
/-- A collar of the boundary of a 3-manifold. -/
structure BoundaryCollar where
  /-- The collar. -/
  toFun : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ toFun
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding toFun
  /-- At depth zero it is the inclusion of the boundary. -/
  apply_zero : ∀ x, toFun (halfLineMk 0, x) = x
  /-- At positive depth it is in the interior. -/
  isInteriorPoint : ∀ t x, 0 < halfLineCoord t → (𝓡∂ 3).IsInteriorPoint (toFun (t, x))

variable (M) in
/-- Collars of the boundary exist. -/
theorem exists_boundaryCollar [CompactSpace M] [T2Space M] : Nonempty (BoundaryCollar M) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  exact ⟨⟨c, h1, h2, h3, h4⟩⟩

namespace BoundaryCollar

variable (K : BoundaryCollar M)

/-- The point of depth `max x 0` over a boundary point. -/
def lift (v : ℝ × (𝓡∂ 3).boundary M) : M :=
  K.toFun (halfLineMk v.1, v.2)

@[simp] theorem lift_depth (q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :
    K.lift (depth q) = K.toFun q := by
  simp [lift, depth]

/-- At depth zero the lift is the inclusion of the boundary. -/
theorem lift_zero (y : (𝓡∂ 3).boundary M) : K.lift (0, y) = y :=
  K.apply_zero y

/-- The lift is continuous. -/
theorem continuous_lift : Continuous K.lift :=
  K.isOpenEmbedding.continuous.comp
    ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)

/-- The lift is injective at nonnegative depth. -/
theorem injOn_lift : InjOn K.lift {v | 0 ≤ v.1} := by
  intro v hv w hw h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.isOpenEmbedding.injective h)
  refine Prod.ext ?_ h2
  have h3 := congrArg halfLineCoord h1
  rwa [Manifold.halfLineCoord_mk_of_nonneg hv, Manifold.halfLineCoord_mk_of_nonneg hw] at h3

/-- At positive depth the lift is in the interior. -/
theorem lift_mem_interior {v : ℝ × (𝓡∂ 3).boundary M} (hv : 0 < v.1) :
    K.lift v ∈ (𝓡∂ 3).interior M :=
  K.isInteriorPoint _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg hv.le]; exact hv)

/-- The depth coordinate is a local diffeomorphism off the edge. -/
theorem isLocalDiffeomorphAt_depth {q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (depth (B := (𝓡∂ 3).boundary M)) q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
    (Eventually.of_forall fun p => contMDiff_depth p) (bijective_mfderiv_depth q)
  have hq' : q ∈ ((𝓡∂ 1).prod (𝓡 2)).interior (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) := by
    rw [ModelWithCorners.interior_prod]
    refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
    show extChartAt (𝓡∂ 1) q.1 q.1 ∈ interior (range (𝓡∂ 1))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    simpa [extChartAt, chartAt_self_eq, halfLineCoord] using hq
  exact hq'

/-- The lift is a local diffeomorphism at positive depth. -/
theorem isLocalDiffeomorphAt_lift {v : ℝ × (𝓡∂ 3).boundary M} (hv : 0 < v.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ K.lift v := by
  have hd : depth (halfLineMk v.1, v.2) = v :=
    Prod.ext (Manifold.halfLineCoord_mk_of_nonneg hv.le) rfl
  have h := isLocalDiffeomorphAt_depth (q := (halfLineMk v.1, v.2))
    (by rw [Manifold.halfLineCoord_mk_of_nonneg hv.le]; exact hv)
  rw [← hd]
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h (K.isLocalDiffeomorph _)
    (Eventually.of_forall fun q => K.lift_depth q)

/-- The points of depth at most `δ` form a closed set. -/
theorem isClosed_lift_image [CompactSpace M] [T2Space M] (δ : ℝ) :
    IsClosed (K.lift '' (Icc 0 δ ×ˢ univ)) := by
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  exact ((isCompact_Icc.prod isCompact_univ).image K.continuous_lift).isClosed

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The coordinates `((z, r), θ)` about the `i`-th annulus given by a plane map. -/
def arm (F : ℝ × ℝ → ℝ × ℝ) (i : Fin γ.numAnnuli) (p : (Circle × ℝ) × ℝ) : M :=
  K.lift ((planarLift F p).1, γ.collarToBoundary i (planarLift F p).2)

/-- The value of the coordinates about an annulus. -/
theorem arm_apply (F : ℝ × ℝ → ℝ × ℝ) (i : Fin γ.numAnnuli) (z : Circle) (r θ : ℝ) :
    K.arm γ F i ((z, r), θ) = K.lift ((F (r, θ)).1, γ.collarToBoundary i (z, (F (r, θ)).2)) :=
  rfl

/-- At positive depth the coordinates give interior points. -/
theorem arm_mem_interior {F : ℝ × ℝ → ℝ × ℝ} {i : Fin γ.numAnnuli} {p : (Circle × ℝ) × ℝ}
    (h : 0 < (F (p.1.2, p.2)).1) : K.arm γ F i p ∈ (𝓡∂ 3).interior M :=
  K.lift_mem_interior h

/-- The coordinates are local diffeomorphisms where the plane map is one and the depth is positive. -/
theorem isLocalDiffeomorphAt_arm {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    {i : Fin γ.numAnnuli} {p : (Circle × ℝ) × ℝ} (hd : Injective (fderiv ℝ F (p.1.2, p.2)))
    (h : 0 < (F (p.1.2, p.2)).1) :
    IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (K.arm γ F i) p :=
  (((isLocalDiffeomorphAt_planarLift hF hd).comp _ _
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
      (γ.isLocalDiffeomorph_collarToBoundary i _))).comp _ _ (K.isLocalDiffeomorphAt_lift h))

/-- Points in the coordinates agree only in the same annulus, over the same point of the circle
and with the same values of the plane maps. -/
theorem eq_of_arm_eq {F G : ℝ × ℝ → ℝ × ℝ} {i j : Fin γ.numAnnuli} {p q : (Circle × ℝ) × ℝ}
    (hp : 0 ≤ (F (p.1.2, p.2)).1) (hq : 0 ≤ (G (q.1.2, q.2)).1)
    (h : K.arm γ F i p = K.arm γ G j q) :
    i = j ∧ p.1.1 = q.1.1 ∧ F (p.1.2, p.2) = G (q.1.2, q.2) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.injOn_lift
    (x₁ := ((planarLift F p).1, γ.collarToBoundary i (planarLift F p).2))
    (x₂ := ((planarLift G q).1, γ.collarToBoundary j (planarLift G q).2)) hp hq h)
  obtain ⟨hij, h3⟩ := γ.eq_of_collarToBoundary_eq h2
  exact ⟨hij, (Prod.ext_iff.1 h3).1, Prod.ext h1 (Prod.ext_iff.1 h3).2⟩

end BoundaryCollar

end GaugeAnalysis.Closure
