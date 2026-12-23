/-
Orientations of triangulations of manifolds in any universe, and of the prisms over them.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.PrismOrientation

/-!
# Orientations of `C¹` triangulations and of their prisms

An orientation of a compact manifold without boundary gives one of each of its triangulations of
class `C¹`, whatever the universe of the manifold: the manifold is homeomorphic to one in the
lowest universe, and the charts, the orientation and the triangulation move along the
homeomorphism. The prism over an oriented triangulation is then an oriented cylinder.

## Main results

* `LatticeConjectures.nonempty_orientation_of_isOfClass`: the orientation of the triangulation.
* `LatticeConjectures.nonempty_prism_orientation_of_isOfClass`: the orientation of the prism.
-/

open Set Filter Topology Module AbstractSimplicialComplex
open scoped Manifold

namespace LatticeConjectures

universe u

section Pullback

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M']

/-- An orientation of a manifold gives one of a space homeomorphic to it, for the pulled back
charts: each tangent space keeps the orientation of the corresponding one. -/
theorem nonempty_orientation_pullback [IsManifold I 1 M] (e : M' ≃ₜ M)
    (o : Manifold.Orientation I M) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    Nonempty (Manifold.Orientation I M') := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  refine ⟨⟨fun x => o.toFun (e x), fun x₀ => ?_⟩⟩
  filter_upwards [e.continuous.continuousAt.eventually (o.locally_const (e x₀))] with x hx
  obtain ⟨A, hA, h⟩ := hx
  refine ⟨(A : E ≃ₗ[ℝ] E), fun v => ?_, h⟩
  refine (hA v).trans ?_
  have hfun : ((chartAt H x₀).extend I ∘ ((chartAt H x).extend I).symm) =
      ((chartAt H (e x₀)).extend I ∘ ((chartAt H (e x)).extend I).symm) := by
    funext z
    change I ((e.toOpenPartialHomeomorph.trans (chartAt H (e x₀)))
      ((e.toOpenPartialHomeomorph.trans (chartAt H (e x))).symm (I.symm z))) = _
    simp
  have hfun' : ((achart H x₀ : OpenPartialHomeomorph M' H).extend I ∘
      ((achart H x : OpenPartialHomeomorph M' H).extend I).symm) =
      ((achart H (e x₀) : OpenPartialHomeomorph M H).extend I ∘
        ((achart H (e x) : OpenPartialHomeomorph M H).extend I).symm) := hfun
  exact congrArg (fun f => fderivWithin ℝ f (Set.range I) (I (chartAt H (e x) (e x))) v)
    hfun'.symm

/-- A triangulation of class `C¹` of a manifold moves to one of a space homeomorphic to it, for
the pulled back charts, with the same simplices. -/
theorem isOfClass_pullback [IsManifold I 1 M] (e : M' ≃ₜ M) {T : TriangulationB M}
    (hT : T.IsOfClass I 1) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e.symm)).IsOfClass I 1 := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgs, hgd⟩ := hT.2 s hs
  refine ⟨e.symm ∘ g, fun y hy => congrArg e.symm (hg y hy), ?_, fun y hy L hL => hgd y hy L ?_⟩
  · refine e.contMDiffOn_pullback I _ ?_
    simpa [Function.comp_def] using hgs
  · have hcomp : e ∘ e.symm ∘ g = g := funext fun z => e.apply_symm_apply (g z)
    exact hcomp ▸ (e.hasMFDerivWithinAt_pullback_iff I _).1 hL

end Pullback

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] [IsManifold (𝓡 (n + 1)) 1 Y]

/-- A triangulation of class `C¹` of a compact oriented manifold without boundary has an
orientation. -/
theorem nonempty_orientation_of_isOfClass {τ : TriangulationB Y}
    (hτ : τ.IsOfClass (𝓡 (n + 1)) 1) (o : Manifold.Orientation (𝓡 (n + 1)) Y) :
    Nonempty (τ.Orientation (n + 1)) := by
  have : Small.{0} Y :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y
  let e : Shrink.{0} Y ≃ₜ Y := (Shrink.homeomorph Y).symm
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin (n + 1)))
  have := e.isManifold_pullback (𝓡 (n + 1)) 1
  have : T2Space (Shrink.{0} Y) := e.symm.t2Space
  obtain ⟨o'⟩ := nonempty_orientation_pullback (I := 𝓡 (n + 1)) e o
  obtain ⟨oT, -⟩ := (isOfClass_pullback e hτ).exists_orientation_isFundamental o'
    (d := n) finrank_euclideanSpace_fin
  exact ⟨⟨oT.sign, oT.boundary_eq_zero⟩⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The prism over a triangulation of class `C¹` has an orientation over each orientation of the
triangulation. -/
theorem nonempty_prism_orientation_of_isOfClass {τ : TriangulationB Y}
    (hτ : τ.IsOfClass (𝓡 (n + 1)) 1) (oτ : τ.Orientation (n + 1)) :
    Nonempty (τ.prism.Orientation oτ) :=
  ⟨τ.prismOrientation oτ fun s hs => by
    simpa using hτ.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hs⟩

end LatticeConjectures
