/-
The oriented boundary of a trace gluing along a framed knot is the result of surgery on it.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.BallEdgeOrientation
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Kirby.ZeroTrace.Boundary
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer

/-!
# The oriented boundary of a trace gluing

Off the handle the boundary is the image of the boundary sphere of the ball, on which the map of
the ball preserves orientation as soon as it does so on the open ball, as it is a local
diffeomorphism up to the boundary there.

## Main result

* `Kirby.TraceGluing.exists_isBoundary_isSurgery`
-/

open scoped Manifold ContDiff
open Metric Set Function Topology Module Manifold.BoundaryStatement

noncomputable section

namespace Kirby

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The boundary of a gluing of the ball and one handle along a tube with the framing, oriented
as on the ball, is with its boundary orientation the result of surgery on the framed knot. -/
theorem TraceGluing.exists_isBoundary_isSurgery [IsManifold (𝓡∂ 4) 1 W] [IsManifold (𝓡∂ 4) ∞ W]
    [cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W)]
    [IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W)] (hcs : ChartsRestrict (n := 4) cs)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube L.toLink} (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (G : TraceGluing T W) {o : Manifold.Orientation (𝓡∂ 4) W}
    (hor : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o G.ball p) :
    ∃ oM : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W),
      oM.IsBoundary Subtype.val o ∧ IsSurgery L ((𝓡∂ 4).boundary W) oM := by
  obtain ⟨oM, hoM⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 3) hcs o
  refine ⟨oM, hoM, ‹_›, T, hT, ?_⟩
  obtain ⟨φ, g, η, hg, hη, hgd, hηd⟩ := G
  let G : TraceGluing T W := ⟨φ, g, η, hg, hη, hgd, hηd⟩
  have hbd : (𝓡∂ 4).boundary W = φ '' Trace.surgeredSphere (attachingMap T) := G.boundary_eq
  -- the boundary is the surgered sphere
  let e : (𝓡∂ 4).boundary W ≃ₜ Trace.surgeredSphere (attachingMap T) :=
    ((φ.image (Trace.surgeredSphere (attachingMap T))).trans (Homeomorph.setCongr hbd.symm)).symm
  have he : ∀ w, φ (e w : Trace (attachingMap T)) = (w : W) := fun w => by
    conv_rhs => rw [← e.symm_apply_apply w]
    rfl
  -- the map of the sphere outside the open tube
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∉ T.openTube →
      g x ∈ (𝓡∂ 4).boundary W := fun x hx => by
    rw [hbd, hg ⟨x, sphere_subset_closedBall x.2⟩]
    refine ⟨_, Or.inl ⟨x, fun i a b hb hab => hx ?_, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, (Complex.arg (a : ℂ), (b : ℂ)),
      ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩, hab⟩
  have hne : ((𝓡∂ 4).boundary W).Nonempty := by
    rw [hbd]
    exact (Trace.connectedSpace_boundary_attachingMap T).toNonempty.elim
      fun z => ⟨φ z.1, z.1, z.2, rfl⟩
  classical
  let γ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → (𝓡∂ 4).boundary W := fun x =>
    if hx : g x ∈ (𝓡∂ 4).boundary W then ⟨g x, hx⟩ else ⟨hne.some, hne.some_mem⟩
  have hγ : ∀ x, x ∉ T.openTube → (γ x : W) = g x := fun x hx => by
    simp only [γ, dif_pos (hmem x hx)]
  refine ⟨e, γ, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · apply φ.injective
    rw [he, hγ x hx, ← hg ⟨x, sphere_subset_closedBall x.2⟩]
  all_goals
    have hsub : ∀ y, y ∉ T.closedTube → y ∉ T.openTube := fun y hy hy' => hy (by
      obtain ⟨i, p, ⟨hp1, hp2⟩, rfl⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨i, p, ⟨hp1, ball_subset_closedBall hp2⟩, rfl⟩)
    have hoff : ∀ y, y ∉ T.closedTube →
        (y : EuclideanSpace ℝ (Fin 4)) ∉ Subtype.val '' T.boundaryTorus 0 := by
      rintro y hy ⟨z, ⟨p, ⟨hp1, hp2⟩, rfl⟩, hz⟩
      exact hy (Subtype.ext hz ▸ mem_iUnion.2 ⟨0, p, ⟨hp1, sphere_subset_closedBall hp2⟩, rfl⟩)
    have hball : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∉ T.closedTube →
        IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) (y : EuclideanSpace ℝ (Fin 4)) :=
      fun y hy => hgd _ ⟨sphere_subset_closedBall y.2, hoff y hy⟩
    have hcomp : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∉ T.closedTube →
        ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g z) y := by
      intro y hy
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
      exact (hball y hy).1.comp y (contMDiff_coe_sphere y).contMDiffWithinAt
        (fun z _ => sphere_subset_closedBall z.2)
  · intro x hx
    exact (Manifold.contMDiffWithinAt_boundary_iff (m := 3) hcs).2
      ((hcomp x hx).contMDiffWithinAt.congr (fun y hy => hγ y (hsub y hy)) (hγ x (hsub x hx)))
  · have hnhds := T.isClosed_closedTube.isOpen_compl.mem_nhds hx
    refine preservesAt_sphereOrientation_of_ball hoM hor ?_ (hball x hx) ?_ ?_
    · have hcl : IsClosed (Subtype.val '' T.boundaryTorus 0 :
          Set (EuclideanSpace ℝ (Fin 4))) := TraceGluing.isClosed_torus T
      filter_upwards [hcl.isOpen_compl.mem_nhds (hoff x hx)] with y hy hyc
      exact (hgd y ⟨hyc, hy⟩).1
    · refine ((Manifold.contMDiffWithinAt_boundary_iff (m := 3) hcs).2
        (((hcomp x hx).congr_of_eventuallyEq ?_).contMDiffWithinAt (s := univ))).mdifferentiableWithinAt
          (by simp) |>.mdifferentiableAt Filter.univ_mem
      exact Filter.eventually_of_mem hnhds fun y hy => hγ y (hsub y hy)
    · exact Filter.eventually_of_mem hnhds fun y hy => (hγ y (hsub y hy)).symm

end Kirby

end
