/-
The torus about a component of a link is the boundary torus of a tube of that component.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.Knot.Peripheral

/-!
# The torus about a component of a link

A tube of a link in a 3-manifold gives a torus about each component, in the complement of that
component.  The official boundary torus `Knot.IsTube.boundaryTorus` is for tubes of a subset.  A
component of a tube of a link, restricted to the closed solid torus, is such a tube of that
component, and its boundary torus is the torus of the proofs.

## Main statements

* `Published2.Links.ComponentTorus.isTube_circleTube`: a component of a tube of a link is a tube.
* `Published2.Links.ComponentTorus.componentTorus_eq_boundaryTorus`: the tori are the same.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace Published2.Links.ComponentTorus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- A component of a tube of a link, restricted to the closed solid torus, is a tube of that
component. -/
theorem isTube_circleTube (T : Knot.Tube L) (i : Fin n) :
    Knot.IsTube (range (L i)) fun p => T.circleTube i (p.1, (p.2 : ℂ)) := by
  have hcore : (fun p : Circle × closedBall (0 : ℂ) 1 => T.circleTube i (p.1, (p.2 : ℂ))) ''
      {p | (p.2 : ℂ) = 0} = range (L i) := by
    rw [← T.range_circleTube_core i]
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg (fun c => T.circleTube i (z, c)) (hw : (w : ℂ) = 0).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl⟩
  refine ⟨(T.isOpenEmbedding_circleTube i).isEmbedding.comp
    (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal), hcore,
    mem_nhdsSet_iff_exists.2 ⟨T.circleTube i '' (univ ×ˢ ball 0 1),
      (T.isOpenEmbedding_circleTube i).isOpenMap _ (isOpen_univ.prod isOpen_ball), ?_, ?_⟩⟩
  · rw [← T.range_circleTube_core i]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
  · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(z, ⟨w, ball_subset_closedBall hw⟩), rfl⟩

/-- The torus that the proofs put about a component of a link is the boundary torus of the tube of
that component, for all tubes and components. -/
theorem componentTorus_eq_boundaryTorus (T : Knot.Tube L) (i : Fin n)
    (hc : Continuous (T.circleTube i)) :
    T.componentTorus i hc = (isTube_circleTube T i).boundaryTorus :=
  rfl

end Published2.Links.ComponentTorus
