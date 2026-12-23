/-
The Hopf link far away from a cube of resolutions.
-/
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeTimes

/-!
# The ball with the Hopf link of a cube of resolutions

Far away from all links and crossings of a cube of resolutions there is a ball that carries a Hopf
link.

## Main definitions and results

* `CubeGeometry.ball`: the ball, for each vertex of the cube.
* `CubeGeometry.disjoint_ball`: it does not meet the balls of the crossings.
* `CubeGeometry.exists_link_eq_iff`: the curves of the system of tubes are the links of the vertices
  with the Hopf link.
-/

open Set SingularInstanton Metric Diagram
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The turn of the unit ball as a continuous linear map. -/
private def hopfTurnL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := hopfTurn
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp [hopfTurn] <;> ring
      map_smul' := fun r p => by
        ext k
        fin_cases k <;> simp [hopfTurn] <;> ring }

/-- The turn is injective. -/
private theorem hopfTurnL_injective : Function.Injective hopfTurnL := fun p q h => by
  have h0 : p 0 = q 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : p 1 - p 2 = q 1 - q 2 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : p 1 + p 2 = q 1 + q 2 := congrFun (congrArg WithLp.ofLp h) 2
  ext k
  fin_cases k
  · exact h0
  · show p 1 = q 1
    linarith
  · show p 2 = q 2
    linarith

/-- The turned unit ball around a point has a shadow near that of the point. -/
private theorem norm_vertProj_add_lt (a : EuclideanSpace ℝ (Fin 3)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ≤ 1) : ‖vertProj a‖ < ‖vertProj (a + hopfTurn p)‖ + 2 := by
  have h1 : ‖vertProj (hopfTurn p)‖ ^ 2 = p 0 ^ 2 + (p 1 - p 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h3 : ‖vertProj (hopfTurn p)‖ < 2 := by
    nlinarith [norm_nonneg p, norm_nonneg (vertProj (hopfTurn p)), sq_nonneg (p 1 + p 2)]
  have h4 : vertProj (a + hopfTurn p) = vertProj a + vertProj (hopfTurn p) := map_add vertProjL _ _
  have h5 := norm_sub_le (vertProj (a + hopfTurn p)) (vertProj (hopfTurn p))
  rw [h4, add_sub_cancel_right] at h5
  rw [h4]
  linarith

namespace CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)

/-- The links of the cube have shadows far from that of the ball. -/
theorem norm_link_lt {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) (k : Fin (G.n v)) (s : ℝ) :
    ‖vertProj (G.link v k s)‖ + 2 < ‖vertProj G.centre‖ := by
  obtain ⟨R, e, he, h1, h2⟩ := G.exists_far
  have h3 := congrArg Complex.im (G.zeta_link_eq_zero hv k s)
  rw [G.curve_eq] at h3
  by_contra h4
  refine he (((h1 _ (by linarith)).1 (edgeTime v v 0)).symm.trans ?_)
  simpa [PlaneCurve.zeta] using h3

/-- The ball with the Hopf link, in space. -/
private def spaceBall {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) : HopfBall (G.link v) where
  toFun p := G.centre + hopfTurn p
  contMDiff' := (contDiff_const.add hopfTurnL.contDiff).contMDiff
  mfderiv_injective' p _ := by
    rw [mfderiv_eq_fderiv]
    have h : HasFDerivAt (fun p => G.centre + hopfTurn p) hopfTurnL p :=
      hopfTurnL.hasFDerivAt.const_add _
    rw [h.fderiv]
    exact hopfTurnL_injective
  injOn' p _ q _ h := hopfTurnL_injective (add_left_cancel h)
  apply_ne' p hp k s h := by
    have h1 := G.norm_link_lt hv k s
    rw [← h] at h1
    exact (norm_vertProj_add_lt G.centre hp).not_gt h1

/-- **The ball with the Hopf link**, in the 3-sphere. -/
def ball {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) : HopfBall (G.link v).toSphere :=
  (G.spaceBall hv).map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective

/-- The ball does not depend on the vertex. -/
theorem ball_toFun {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) :
    (G.ball hv).toFun = hopfChart G.centre := rfl

/-- The ball does not meet the balls of the crossings. -/
theorem disjoint_ball {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) (i : P.Crossing) :
    Disjoint ((G.ball hv).toFun '' closedBall 0 1)
      (Knot.stereoInv '' (G.chart i '' closedBall 0 1)) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, h⟩
  have h1 : G.chart i q = G.centre + hopfTurn p := Knot.stereoInv_injective h
  have h2 := G.norm_chart_le i q (mem_closedBall_zero_iff.1 hq)
  rw [h1] at h2
  exact (norm_vertProj_add_lt _ (mem_closedBall_zero_iff.1 hp)).not_ge h2

/-- **The curves at a vertex** are the link of the vertex with the Hopf link. -/
theorem exists_link_eq_iff {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) (x : ℍ[ℝ]) :
    (∃ i θ, x = toQuaternion ((G.ball hv).arcLink.link i θ)) ↔
      (0, x) ∈ G.tubes.surface (edgeTime v v) := by
  rw [G.surface_eq (pair_self hv)]
  constructor
  · rintro ⟨i, θ, rfl⟩
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) i
    · exact .inr ⟨θ, .inr (by rw [HopfBall.arcLink_link_last, ball_toFun])⟩
    · exact .inr ⟨θ, .inl (by rw [HopfBall.arcLink_link_castSucc_last, ball_toFun])⟩
    · exact .inl ⟨_, (G.mem_edgeSurface_iff_exists v v _ (by norm_num)).2 ⟨k, θ, rfl⟩,
        by rw [HopfBall.arcLink_link_castSucc_castSucc, Knot.Link.toSphere_apply]⟩
  · rintro (⟨p, hp, hx : x = _⟩ | ⟨θ, hx | hx⟩)
    · obtain ⟨k, s, rfl⟩ := (G.mem_edgeSurface_iff_exists v v p (by norm_num)).1 hp
      exact ⟨k.castSucc.castSucc, s,
        by rw [hx, HopfBall.arcLink_link_castSucc_castSucc, Knot.Link.toSphere_apply]⟩
    · exact ⟨(Fin.last _).castSucc, θ,
        by rw [HopfBall.arcLink_link_castSucc_last, ball_toFun]; exact hx⟩
    · exact ⟨Fin.last _, θ, by rw [HopfBall.arcLink_link_last, ball_toFun]; exact hx⟩

end CubeGeometry

end FurtherProofs.SingularCube
