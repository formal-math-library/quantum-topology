/-
A compact Riemann surface as a complex structure on a closed oriented surface.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.ComplexOrientation
import Canon.Manifold.Orientation.ModelChange

/-!
# The oriented surface of a compact Riemann surface

A compact Riemann surface, read over the real plane and oriented by the frames `(1, i)`, is a
closed oriented surface, and the charts of the Riemann surface are a complex structure on it.

## Main definitions

* `StackVerlinde.Bridge.realSurface S`: the closed oriented surface.
* `StackVerlinde.Bridge.complexStructure S`: the complex structure, with the curve `S`.
-/

open BordismB FarTopology.ConformalBlocks Set Module
open scoped Manifold ContDiff

noncomputable section

namespace StackVerlinde.Bridge

/-- The complex plane as the Euclidean plane. -/
def planeChart : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph

theorem mem_planeChart_source (z : ℂ) : z ∈ planeChart.source :=
  mem_univ z

theorem contMDiffOn_planeChart {n : WithTop ℕ∞} :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) n planeChart planeChart.source :=
  (ContinuousLinearEquiv.contDiff
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).contMDiff.contMDiffOn

theorem contMDiffOn_planeChart_symm {n : WithTop ℕ∞} :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) n planeChart.symm planeChart.target :=
  (ContinuousLinearEquiv.contDiff
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm).contMDiff.contMDiffOn

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A Riemann surface over the real plane. -/
abbrev OverPlane : Type :=
  Manifold.ModelChange planeChart S fun _ => mem_planeChart_source _

instance : IsManifold (𝓡 2) ∞ (OverPlane S) :=
  Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeChart
    contMDiffOn_planeChart_symm S _

instance : IsManifold (𝓡 2) 1 (OverPlane S) :=
  .of_le (n := ∞) (by simp)

/-- The Riemann surface over the real plane is the same smooth manifold. -/
def overPlane : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ OverPlane S :=
  Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeChart
    contMDiffOn_planeChart_symm S _

/-- The orientation over the real plane. -/
def planeSurfaceOrientation : Manifold.Orientation (𝓡 2) (OverPlane S) :=
  Manifold.ModelChange.orientation contMDiffOn_planeChart contMDiffOn_planeChart_symm
    (complexOrientation S)

variable [CompactSpace S]

/-- The closed oriented surface of a compact Riemann surface. -/
def realSurface : ClosedOrientedManifold 2 :=
  haveI := (overPlane S).toHomeomorph.t2Space
  haveI := (overPlane S).toHomeomorph.compactSpace
  { carrier := OverPlane S
    orientation := planeSurfaceOrientation S }

variable {S} in
omit [CompactSpace S] in
/-- Holomorphic coordinates are smooth over the real plane. -/
theorem contMDiffOn_of_mem_atlas {e : OpenPartialHomeomorph S ℂ} (he : e ∈ atlas ℂ S) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e ∘ (overPlane S).symm) ((overPlane S).symm ⁻¹' e.source) :=
  (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
    (overPlane S).symm.contMDiff.contMDiffOn fun _ hy => hy

variable {S} in
omit [CompactSpace S] in
/-- Holomorphic coordinates preserve the orientation. -/
theorem preservesAt_of_mem_atlas {e : OpenPartialHomeomorph S ℂ} (he : e ∈ atlas ℂ S) {x : S}
    (hx : x ∈ e.source) : (complexOrientation S).PreservesAt planeOrientation e x := by
  have hd := (mdifferentiableAt_atlas (I := 𝓘(ℂ)) he hx).hasMFDerivAt
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) e x with hD
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x (D.restrictScalars ℝ) :=
    ⟨hd.1, HasFDerivWithinAt.restrictScalars ℝ hd.2⟩
  have hD1 : D 1 ≠ 0 := fun h => one_ne_zero (α := ℂ) <|
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ)) he).mfderiv_injective hx (h.trans (map_zero D).symm)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
    Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI
    ((FloerAnalysis.Diag.exists_complexPositive_orientation S).choose_spec x) ?_ ?_
  · show _root_.Orientation.reindex ℝ ℂ _ Complex.orthonormalBasisOneI.toBasis.orientation = _
    rw [Complex.toBasis_orthonormalBasisOneI, ← Basis.orientation_reindex]
    rfl
  · rw [hR.mfderiv]
    refine lt_of_lt_of_eq ?_ (Basis.det_comp Complex.basisOneI
      (D.toLinearMap.restrictScalars ℝ) Complex.basisOneI).symm
    rw [Basis.det_self, mul_one, LinearMap.det_restrictScalars, LinearMap.det_ring,
      Algebra.norm_complex_apply, Complex.normSq_pos]
    exact hD1

variable {S} in
omit [CompactSpace S] in
/-- Holomorphic coordinates preserve the orientation over the real plane. -/
theorem preservesAt_overPlane {e : OpenPartialHomeomorph S ℂ} (he : e ∈ atlas ℂ S) {x : S}
    (hx : x ∈ e.source) : (planeSurfaceOrientation S).PreservesAt planeOrientation
      (e ∘ (overPlane S).symm) (overPlane S x) :=
  (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff contMDiffOn_planeChart
    contMDiffOn_planeChart_symm (mdifferentiableAt_atlas he hx)).2 (preservesAt_of_mem_atlas he hx)

/-- The closed surface has the points of the Riemann surface. -/
def realSurfaceHomeo : S ≃ₜ (realSurface S).carrier :=
  (overPlane S).toHomeomorph

/-- Holomorphic coordinates preserve the orientation of the closed surface. -/
theorem preservesAt_realSurface (e : OpenPartialHomeomorph S ℂ) (he : e ∈ atlas ℂ S) (x : S)
    (hx : x ∈ e.source) : (realSurface S).orientation.PreservesAt (M := (realSurface S).carrier)
      planeOrientation e x :=
  preservesAt_overPlane he hx

/-- The charts of the Riemann surface as a complex structure. -/
def complexStructure : ComplexStructure (realSurface S) where
  chartedSpace := inferInstanceAs (ChartedSpace ℂ S)
  isRiemannSurface := inferInstanceAs (RiemannSurface S)
  contMDiffOn_chart _ he := contMDiffOn_of_mem_atlas (S := S) he
  preservesAt_chart := preservesAt_realSurface S

end StackVerlinde.Bridge
