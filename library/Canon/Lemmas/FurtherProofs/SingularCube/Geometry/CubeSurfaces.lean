/-
The cobordisms between the vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubePairs
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeCobordism
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgeCube

/-!
# The cobordisms of a cube of resolutions

The surface between two vertices of a cube of resolutions is a cobordism of directed links, with the
orientation of a complex curve.

## Main definitions and results

* `CubeGeometry.surface`: the cobordism, with its orientation.
* `CubeGeometry.isOrientedAsComplexCurve`: it is oriented as a complex curve.
* `CubeGeometry.isEdgeCobordism`: it is the cobordism of an edge of the cube.
-/

open Set SingularInstanton Metric Diagram
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o) {v u : P.Crossing → ZMod 3}

/-- At the times of a vertex the complex structure carries the upward vector to a positive multiple
of the velocity of the link. -/
private theorem exists_spaceComplex_eq (hv : ∀ i, v i ≠ 2) {τ : P.Crossing → ℝ}
    (hτ : G.tubes.complex τ = G.tubes.complex (edgeTime v v 0)) (k : Fin (G.n v)) (s : ℝ) :
    ∃ a > (0 : ℝ),
      G.tubes.spaceComplex τ (G.link v k s) (0, 1) = (a • deriv (G.link v k) s, 0) := by
  obtain ⟨a, ha, h⟩ := G.isPlaneModel.directed v hv (G.link v) (G.carrier_eq v) k s
    (G.isDirectedAt v hv k s)
  have e : G.tubes.spaceComplex τ = G.tubes.spaceComplex (edgeTime v v 0) := by
    ext1 p
    rw [TubeSystem.spaceComplex, TubeSystem.spaceComplex, TubeSystem.spaceMatrix,
      TubeSystem.spaceMatrix, hτ]
  rw [e]
  exact TubeSystem.exists_spaceComplex_eq (j := none) (G.rate_eq_zero v)
    (((G.link v).contMDiff k).contDiff.differentiable (by simp) s) (G.zeta_link_eq_zero hv k) ha
    (by rw [G.curve_eq]; exact h)

/-- The cobordism with a set of points that is equal to its own. -/
private def withCarrier {m m' : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    (S : Knot.LinkCobordism L M) {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (h : S.carrier = C) :
    Knot.LinkCobordism L M where
  carrier := C
  coframe := S.coframe
  exists_chart' := h ▸ S.exists_chart'
  isCompact' := h ▸ S.isCompact'
  bottom' := h ▸ S.bottom'
  top' := h ▸ S.top'

variable (h : ∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2)
include h

omit G in
/-- The first vertex has no crossing. -/
theorem ne_two_left (i : P.Crossing) : v i ≠ 2 := by
  rcases h i with h1 | h1 <;> rw [h1.1] <;> decide

omit G in
/-- The second vertex has no crossing. -/
theorem ne_two_right (i : P.Crossing) : u i ≠ 2 := by
  rcases h i with h1 | h1
  · rw [h1.2]
    decide
  · exact h1.2

omit G in
/-- The smoothings go down by one where they change. -/
theorem eq_or_eq_add_one (i : P.Crossing) : v i = u i ∨ v i = u i + 1 := by
  have h1 : ∀ a b : ZMod 3, a = 0 ∧ b = 0 ∨ a = 1 ∧ b ≠ 2 → a = b ∨ a = b + 1 := by decide
  exact h1 _ _ (h i)

/-- The cobordism between two vertices exists. -/
private theorem exists_surface : ∃ S : Knot.LinkCobordism (G.link v).reverse (G.link u).reverse,
    S.carrier = edgeSurface G.top G.chart v u ∧
      IsOrientedAsComplexCurve (edgeSurface G.top G.chart v u) S.coframe (G.pairComplex v u) := by
  have hs := G.isColouredSystem.isChartSystem
  refine TubeSystem.exists_linkCobordism (G.isMotion v u) none (G.mem_edgeSurface_iff h)
    (hs.isCompact_edgeSurface v u) (ε := 1 / 8) (by norm_num) (by norm_num) (fun t ht x => ?_)
    (fun t ht x => ?_) (fun t ht => ?_) fun t ht => ?_
  · rw [hs.mem_edgeSurface_of_le v u ht.le, G.carrier_eq]
  · rw [hs.mem_edgeSurface_of_ge (eq_or_eq_add_one h) (by linarith), G.carrier_eq]
  · exact G.exists_spaceComplex_eq (ne_two_left h) (G.pairComplex_of_le h ht.le)
  · exact G.exists_spaceComplex_eq (ne_two_right h) (G.pairComplex_of_ge h (by linarith))

/-- **The cobordism between two vertices**, from the reverse of the first link to the reverse of the
second one. -/
def surface : Knot.LinkCobordism (G.link v).reverse (G.link u).reverse :=
  withCarrier (G.exists_surface h).choose (G.exists_surface h).choose_spec.1

/-- **The cobordism is oriented as a complex curve.** -/
theorem isOrientedAsComplexCurve :
    IsOrientedAsComplexCurve (G.surface h).carrier (G.surface h).coframe (G.pairComplex v u) :=
  (G.exists_surface h).choose_spec.2

/-- **The cobordism is that of an edge** of the cube of resolutions. -/
theorem isEdgeCobordism : Knot.IsEdgeCobordism (Manifold.Orientation.euclidean 3) G.link G.chart v u
    (G.surface h).surface :=
  G.isColouredSystem.isChartSystem.isEdgeCobordism G.carrier_eq
    (isCubeOfResolutionsWith_of_isResolutionCube G.isDirectedCube.1) (eq_or_eq_add_one h) _ rfl

end FurtherProofs.SingularCube.CubeGeometry
