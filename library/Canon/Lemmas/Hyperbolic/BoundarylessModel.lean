/-
A complete hyperbolic 3-manifold as a manifold with empty boundary modelled on the half-space.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Complete hyperbolic 3-manifolds as manifolds with empty boundary

Some notions are stated for a 3-manifold with boundary, with charts in the half-space
`EuclideanHalfSpace 3`, whose interior carries a complete hyperbolic structure. A complete
hyperbolic 3-manifold is itself such a manifold, with empty boundary; this file builds its charts,
so that the models of the tests are instances.

* `Hyperbolic.UpperHalfSpace.toClosedHalfSpace`: the map `(z, t) ↦ (t, re z, im z)`, an open
  embedding of `H³` into the half-space with image the open half-space
  (`Hyperbolic.UpperHalfSpace.isOpenEmbedding_toClosedHalfSpace`).
* `Hyperbolic.CompleteStructure.Boundaryless S`: a copy of the space of the complete hyperbolic
  structure `S`, with the charts `Hyperbolic.CompleteStructure.halfSpaceChart`: local inverses of
  the projection `H³ → X` followed by `toClosedHalfSpace`.
* `Hyperbolic.CompleteStructure.interior_boundaryless`: every point of `S.Boundaryless` is an
  interior point.
* `Hyperbolic.CompleteStructure.onInterior S`: the structure `S` on the interior of
  `S.Boundaryless`, with the same group and the same projection.
-/

open scoped Manifold
open Topology

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The point `(z, t)` of `H³` as the point `(t, re z, im z)` of the half-space `x₀ ≥ 0` of
`ℝ³`. -/
def toClosedHalfSpace (p : UpperHalfSpace) : EuclideanHalfSpace 3 :=
  ⟨!₂[p.t, p.z.re, p.z.im], by
    have h : 0 ≤ p.t := p.2.le
    simpa using h⟩

/-- The first coordinate of `toClosedHalfSpace p` is the height of `p`. -/
theorem toClosedHalfSpace_val_zero (p : UpperHalfSpace) : (toClosedHalfSpace p).1 0 = p.t := by
  simp [toClosedHalfSpace]

/-- The map `(z, t) ↦ (t, re z, im z)` is continuous. -/
theorem continuous_toClosedHalfSpace : Continuous toClosedHalfSpace := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hc := continuous_coords
  fin_cases i
  · exact continuous_snd.comp hc
  · exact Complex.continuous_re.comp (continuous_fst.comp hc)
  · exact Complex.continuous_im.comp (continuous_fst.comp hc)

/-- The map `(z, t) ↦ (t, re z, im z)` is an open embedding of `H³` into the half-space; its
image is the open half-space `x₀ > 0`. -/
theorem isOpenEmbedding_toClosedHalfSpace : IsOpenEmbedding toClosedHalfSpace := by
  have hback : Continuous fun x : EuclideanHalfSpace 3 =>
      ((⟨x.1 1, x.1 2⟩ : ℂ), x.1 0) := by
    have h : ∀ i : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 2))).prodMk (h 0)
  have hcomp : (fun x : EuclideanHalfSpace 3 => ((⟨x.1 1, x.1 2⟩ : ℂ), x.1 0)) ∘
      toClosedHalfSpace = coords := by
    funext p
    simp [toClosedHalfSpace, coords, UpperHalfSpace.z, UpperHalfSpace.t]
  have hemb : IsEmbedding toClosedHalfSpace :=
    IsEmbedding.of_comp continuous_toClosedHalfSpace hback
      (hcomp ▸ isOpenEmbedding_coords.isEmbedding)
  refine ⟨hemb, ?_⟩
  have hrange : Set.range toClosedHalfSpace = {x : EuclideanHalfSpace 3 | 0 < x.1 0} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      change 0 < (toClosedHalfSpace p).1 0
      rw [toClosedHalfSpace_val_zero]
      exact p.2
    · intro hx
      refine ⟨UpperHalfSpace.mk ⟨x.1 1, x.1 2⟩ (x.1 0) hx, Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [toClosedHalfSpace, mk_z, mk_t]
  rw [hrange]
  exact isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    continuous_subtype_val)

instance : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩

end UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The space of a complete hyperbolic structure `S`, seen as a 3-manifold with empty boundary
modelled on the half-space: a copy of the space that carries the charts `S.halfSpaceChart`. -/
def Boundaryless (_S : CompleteStructure X) : Type _ := X

instance (S : CompleteStructure X) : TopologicalSpace S.Boundaryless :=
  inferInstanceAs (TopologicalSpace X)

/-- A point of `H³` over the point `x`. -/
def liftPoint (S : CompleteStructure X) (x : X) : UpperHalfSpace := (S.proj_surj x).choose

/-- The point `S.liftPoint x` lies over `x`. -/
theorem proj_liftPoint (S : CompleteStructure X) (x : X) : S.proj (S.liftPoint x) = x :=
  (S.proj_surj x).choose_spec

/-- An open partial homeomorphism that agrees with the projection `H³ → X` near a point
over `x`; its inverse is a local section of the projection near `x`. -/
def localSection (S : CompleteStructure X) (x : X) : OpenPartialHomeomorph UpperHalfSpace X :=
  (S.proj_isCoveringMap.isLocalHomeomorph (S.liftPoint x)).choose

/-- The chosen point over `x` lies in the source of `S.localSection x`. -/
theorem liftPoint_mem_source (S : CompleteStructure X) (x : X) :
    S.liftPoint x ∈ (S.localSection x).source :=
  (S.proj_isCoveringMap.isLocalHomeomorph (S.liftPoint x)).choose_spec.1

/-- The open partial homeomorphism `S.localSection x` is the projection. -/
theorem coe_localSection (S : CompleteStructure X) (x : X) : ⇑(S.localSection x) = S.proj :=
  (S.proj_isCoveringMap.isLocalHomeomorph (S.liftPoint x)).choose_spec.2.symm

/-- The chart of `X` at the point `x`: a local inverse of the projection `H³ → X`, followed by
the map `(z, t) ↦ (t, re z, im z)` of `H³` onto the open half-space `x₀ > 0`. -/
def halfSpaceChart (S : CompleteStructure X) (x : X) :
    OpenPartialHomeomorph X (EuclideanHalfSpace 3) :=
  (S.localSection x).symm.trans
    (UpperHalfSpace.isOpenEmbedding_toClosedHalfSpace.toOpenPartialHomeomorph _)

/-- The chart at `x` is defined at `x`. -/
theorem mem_halfSpaceChart_source (S : CompleteStructure X) (x : X) :
    x ∈ (S.halfSpaceChart x).source := by
  have h : x ∈ (S.localSection x).target := by
    have h1 := (S.localSection x).map_source (S.liftPoint_mem_source x)
    rwa [S.coe_localSection, S.proj_liftPoint] at h1
  simpa [halfSpaceChart] using h

/-- The charts take their values in the open half-space `x₀ > 0`. -/
theorem halfSpaceChart_val_zero_pos (S : CompleteStructure X) (x y : X) :
    0 < (S.halfSpaceChart x y).1 0 := by
  change 0 < (UpperHalfSpace.toClosedHalfSpace ((S.localSection x).symm y)).1 0
  rw [UpperHalfSpace.toClosedHalfSpace_val_zero]
  exact ((S.localSection x).symm y).2

instance (S : CompleteStructure X) : ChartedSpace (EuclideanHalfSpace 3) S.Boundaryless where
  atlas := Set.range S.halfSpaceChart
  chartAt := S.halfSpaceChart
  mem_chart_source := S.mem_halfSpaceChart_source
  chart_mem_atlas x := Set.mem_range_self x

/-- Every point of `S.Boundaryless` is an interior point: the boundary is empty. -/
theorem interior_boundaryless (S : CompleteStructure X) :
    (𝓡∂ 3).interior S.Boundaryless = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  change extChartAt (𝓡∂ 3) x x ∈ interior (Set.range (𝓡∂ 3))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact S.halfSpaceChart_val_zero_pos x x

/-- The boundary of `S.Boundaryless` is empty. -/
theorem boundary_boundaryless (S : CompleteStructure X) :
    (𝓡∂ 3).boundary S.Boundaryless = ∅ := by
  rw [← ModelWithCorners.compl_interior, S.interior_boundaryless, Set.compl_univ]

/-- The interior of `S.Boundaryless`, which is the whole space, as a homeomorphic copy of `X`. -/
def interiorHomeomorph (S : CompleteStructure X) :
    ((𝓡∂ 3).interior S.Boundaryless) ≃ₜ X :=
  (Homeomorph.setCongr S.interior_boundaryless).trans (Homeomorph.Set.univ X)

/-- The complete hyperbolic structure `S`, as a structure on the interior of the manifold
`S.Boundaryless`: the same group, with the same projection. -/
def onInterior (S : CompleteStructure X) :
    CompleteStructure ((𝓡∂ 3).interior S.Boundaryless) :=
  S.transport S.interiorHomeomorph

end CompleteStructure

end Hyperbolic
