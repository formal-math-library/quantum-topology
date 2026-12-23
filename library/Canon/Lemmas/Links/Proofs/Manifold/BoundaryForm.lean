import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Form
import Canon.Lemmas.Manifold.PointsInto
import Canon.Published.Manifold.BoundaryForm

/-!
# The volume form of the boundary, in two forms

The volume form of the boundary of a manifold is the contraction of a volume form of the manifold
with a vector field that points outwards. It is written in the library twice: for a manifold
modelled on the closed half-space whose boundary has the restricted charts, as
`Manifold.BoundaryForm.boundaryForm`, and for a manifold included in another one as its boundary,
as `Published.Manifold.boundaryForm`. The first is the case of the second in which the inclusion is
that of the set of boundary points.

## Main results

* `Published.Links.BoundaryForm.boundaryFormAt_eq`: the forms at a boundary point are equal.
* `Published.Links.BoundaryForm.boundaryForm_eq`: the volume forms of the boundary are equal.
-/

noncomputable section

open scoped Manifold ContDiff
open Manifold Manifold.BoundaryStatement

namespace Published.Links.BoundaryForm

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M)]

omit cs in
/-- If the differential of a map `j` at `x` is the map `w ↦ (0, w)` in the charts, then the form
`Manifold.BoundaryForm.boundaryFormAt` at the point `j x` is the form
`Published.Manifold.boundaryFormAt` for `j`. -/
theorem boundaryFormAt_eq_of_mfderiv {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : ∀ y : M, TangentSpace (𝓡∂ (m + 1)) y) {j : P → M} {x : P}
    (hj : ∀ v, mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x v = insertZero (m + 1) v) :
    Manifold.BoundaryForm.boundaryFormAt α N (j x) =
      Published.Manifold.boundaryFormAt (𝓡 m) j x (α.toFun (j x)) (N (j x)) := by
  ext w
  exact congrArg (α.toFun (j x)) (funext (Fin.cases rfl fun i => (hj (w i)).symm))

/-- At a point of the boundary, the form `Manifold.BoundaryForm.boundaryFormAt` is the form
`Published.Manifold.boundaryFormAt` for the inclusion of the boundary. -/
theorem boundaryFormAt_eq (hcs : ChartsRestrict (n := m + 1) cs)
    (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1)) (N : ∀ y : M, TangentSpace (𝓡∂ (m + 1)) y)
    (y : (𝓡∂ (m + 1)).boundary M) :
    Manifold.BoundaryForm.boundaryFormAt α N y.1 =
      Published.Manifold.boundaryFormAt (𝓡 m) Subtype.val y (α.toFun y.1) (N y.1) :=
  boundaryFormAt_eq_of_mfderiv α N
    (Manifold.BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs y)

/-- The set of boundary points with the restricted charts is included in the manifold as its
boundary. -/
theorem isBoundaryInclusion_val (hcs : ChartsRestrict (n := m + 1) cs) :
    Published.Manifold.IsBoundaryInclusion (𝓡 m) (𝓡∂ (m + 1))
      (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) := by
  refine ⟨Manifold.BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs,
    Topology.IsEmbedding.subtypeVal, fun y v w h => ?_, Subtype.range_coe, by simp⟩
  have hd := Manifold.BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs y
  have hi : Function.LeftInverse (dropZero (m + 1)) (insertZero (m + 1)) :=
    Manifold.BoundaryChartChange.dropZero_insertZero
  exact hi.injective ((hd v).symm.trans (h.trans (hd w)))

/-- A smooth vector field of the manifold with negative first coordinate at every boundary point
is, along the boundary, a smooth field that points outwards. -/
theorem isOutwardField_val (hcs : ChartsRestrict (n := m + 1) cs)
    (N : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0) :
    Published.Manifold.IsOutwardField (𝓡 m) (𝓡∂ (m + 1))
      (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) fun y => N y.1 :=
  ⟨N.contMDiff_toFun.comp (Manifold.BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs),
    fun y => (Manifold.pointsOutOf_halfSpace_iff y.1 (N y.1)).2 ⟨y.2, hN y.1 y.2⟩⟩

/-- **The two volume forms of the boundary are equal**: the form
`Manifold.BoundaryForm.boundaryForm` of a volume form `α` and an outward vector field `N` is the
form `Published.Manifold.boundaryForm` for the inclusion of the set of boundary points and the
restriction of `N` to it. -/
theorem boundaryForm_eq [IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M)]
    (hcs : ChartsRestrict (n := m + 1) cs) (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0) :
    Manifold.BoundaryForm.boundaryForm hcs α N hN =
      Published.Manifold.boundaryForm (isBoundaryInclusion_val hcs) α
        (isOutwardField_val hcs N hN) := by
  have h : (Manifold.BoundaryForm.boundaryForm hcs α N hN).toFun =
      (Published.Manifold.boundaryForm (isBoundaryInclusion_val hcs) α
        (isOutwardField_val hcs N hN)).toFun :=
    funext fun y => boundaryFormAt_eq hcs α N y
  revert h
  generalize Manifold.BoundaryForm.boundaryForm hcs α N hN = a
  generalize Published.Manifold.boundaryForm (isBoundaryInclusion_val hcs) α
    (isOutwardField_val hcs N hN) = b
  cases a
  cases b
  rintro rfl
  rfl

end Published.Links.BoundaryForm
