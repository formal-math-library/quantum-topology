/-
Functions on the closed disc as a Riemann surface with boundary, and on the plane.
-/
import Canon.Lemmas.StatementNotions.BareHolomorphicCurve.Disc

/-!
# Functions on the disc

Smooth functions on the closed disc, with its structure of a Riemann surface with boundary, are
compared with functions on the plane.

## Main results

* `SkeinCount.ToricDisc.velocity`: the derivative of the inclusion of the disc in the plane.
* `SkeinCount.ToricDisc.ofPlane`: the inverse of the inclusion, smooth inside.
* `SkeinCount.ToricDisc.mfderiv_comp_val`: derivatives of functions of the plane on the disc.
-/

open Metric Set Filter SkeinsOnBranes Canon.Models.CayleyDisc
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of the inclusion of the disc in the plane. -/
def velocity (p : Surface) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p

/-- The velocity of a tangent vector in the chart of the disc. -/
theorem velocity_apply (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    velocity p v = Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v := Disc.mfderiv_val p v

/-- The complex structure of the disc. -/
theorem velocity_turned (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    velocity p !₂[v 1, -v 0] = Complex.I * velocity p v := by
  have h : Disc.planeEquiv !₂[v 1, -v 0] = Complex.I * Disc.planeEquiv v := by
    rw [Disc.planeEquiv_apply, Disc.planeEquiv_apply, planeCoord_apply, planeCoord_apply]
    apply Complex.ext <;> simp
  rw [velocity_apply, velocity_apply, h]
  ring

/-- The tangent vector of the disc with a given velocity. -/
def vectorOf (p : Surface) (a : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  Disc.planeEquiv.symm ((Disc.scale (Disc.index p) (val p))⁻¹ * a)

/-- The tangent vector with the velocity `a` has this velocity. -/
theorem velocity_vectorOf (p : Surface) (a : ℂ) : velocity p (vectorOf p a) = a := by
  rw [velocity_apply, vectorOf, ContinuousLinearEquiv.apply_symm_apply,
    mul_inv_cancel_left₀ (StatementNotions.BareHolomorphicCurve.scale_ne_zero p)]

/-- A tangent vector is determined by its velocity. -/
theorem vectorOf_velocity (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    vectorOf p (velocity p v) = v := by
  rw [velocity_apply, vectorOf,
    inv_mul_cancel_left₀ (StatementNotions.BareHolomorphicCurve.scale_ne_zero p),
    ContinuousLinearEquiv.symm_apply_apply]

/-- The point of the disc at a point of the plane. -/
def pointAt (z : ℂ) (h : ‖z‖ ≤ 1) : Surface := ⟨z, mem_closedBall_zero_iff.2 h⟩

/-- The disc is connected and has a boundary. -/
theorem not_disjoint_boundary (p : Surface) :
    ¬Disjoint (connectedComponent p) ((𝓡∂ 2).boundary Surface) := by
  have h : PreconnectedSpace Surface :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  rw [PreconnectedSpace.connectedComponent_eq_univ, univ_disjoint]
  exact (nonempty_of_mem ((mem_boundary_iff (pointAt 1 norm_one.le)).2 norm_one)).ne_empty

open Classical in
/-- The point of the disc at a point of the plane; the centre for points outside. -/
def ofPlane (z : ℂ) : Surface := if h : ‖z‖ ≤ 1 then pointAt z h else Disc.middle

/-- The point of the disc at a point of the closed ball. -/
theorem val_ofPlane {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1) : val (ofPlane z) = z := by
  rw [ofPlane, dif_pos (mem_closedBall_zero_iff.1 h)]
  rfl

/-- A point of the disc is the one at its place in the plane. -/
theorem ofPlane_val (p : Surface) : ofPlane (val p) = p :=
  val_injective (val_ofPlane (mem_closedBall_zero_iff.2 (norm_val_le p)))

/-- On the closed ball the point of the disc depends continuously on the place. -/
theorem continuousOn_ofPlane : ContinuousOn ofPlane (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0 : ℂ) 1).domRestrict ofPlane = fun z => (z : Surface) := by
    funext z
    exact val_injective (val_ofPlane z.2)
  rw [h]
  exact continuous_id

/-- The inverse of the inclusion is smooth inside. -/
theorem contMDiffAt_ofPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ofPlane z := by
  have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hv := val_ofPlane (ball_subset_closedBall hz)
  have hc := Disc.val_ne_centre (ofPlane z)
  rw [hv] at hc
  refine contMDiffAt_iff_target.2 ⟨continuousOn_ofPlane.continuousAt hn, ?_⟩
  have h1 : extChartAt (𝓡∂ 2) (ofPlane z) ∘ ofPlane =ᶠ[𝓝 z]
      fun w => Disc.planeEquiv.symm (cayley (Disc.index (ofPlane z)) w) := by
    filter_upwards [hn] with w hw
    rw [ContinuousLinearEquiv.eq_symm_apply, ← val_ofPlane hw]
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend, Disc.chartAt_eq,
      val_ofPlane hw]
    show Disc.planeEquiv ((chart _ (ofPlane w)).val) = _
    rw [Disc.planeEquiv_apply, planeCoord_apply]
    exact (toComplex_chart _ _).trans (by rw [val_ofPlane hw])
  refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_iff_contDiffAt.2 ?_) h1
  refine Disc.planeEquiv.symm.contDiff.contDiffAt.comp z ?_
  have h2 : DifferentiableOn ℂ (cayley (Disc.index (ofPlane z)))
      {w | w ≠ centre (Disc.index (ofPlane z))} := fun w hw =>
    (((differentiableAt_id.const_add _).const_mul Complex.I).div (differentiableAt_id.const_sub _)
      (sub_ne_zero.2 (Ne.symm hw))).differentiableWithinAt
  exact ((h2.contDiffOn isOpen_ne).restrict_scalars ℝ).contDiffAt (isOpen_ne.mem_nhds hc)

/-- The derivative on the disc of a function of the plane. -/
theorem mfderiv_comp_val {W : ℂ → F} {p : Surface} (hW : DifferentiableAt ℝ W (val p))
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, F) (fun q => W (val q)) p v = fderiv ℝ W (val p) (velocity p v) := by
  have h := mfderiv_comp p (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, F)) (g := W) (f := val)
    hW.mdifferentiableAt (Disc.contMDiff_val.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- A map to the tangent bundle of a vector space is smooth when both of its parts are. -/
theorem contMDiffOn_tangent_iff {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {s : Set N} {u w : N → F} :
    ContMDiffOn J 𝓘(ℝ, F).tangent ∞ (fun p => (⟨u p, w p⟩ : TangentBundle 𝓘(ℝ, F) F)) s ↔
      ContMDiffOn J 𝓘(ℝ, F) ∞ u s ∧ ContMDiffOn J 𝓘(ℝ, F) ∞ w s := by
  constructor
  · intro h
    have h1 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, F))).comp_contMDiffOn h
    have h2 : ContMDiffOn J (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (fun p => (u p, w p)) s := by
      rw [chartedSpaceSelf_prod]
      exact h1
    exact ⟨contMDiff_fst.comp_contMDiffOn h2, contMDiff_snd.comp_contMDiffOn h2⟩
  · intro h
    have h1 := h.1.prodMk h.2
    have h2 := contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, F)) (n := ∞)
    rw [chartedSpaceSelf_prod] at h1
    exact h2.comp_contMDiffOn h1

/-- The tangent vectors of the disc with velocity one form a smooth field inside. -/
theorem contMDiffOn_unitField : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2).tangent ∞
    (fun z => (⟨ofPlane z, vectorOf (ofPlane z) 1⟩ : TangentBundle (𝓡∂ 2) Surface))
      (ball 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ofPlane (ball 0 1) := fun z hz =>
    (contMDiffAt_ofPlane hz).contMDiffWithinAt
  have h2 := h1.contMDiffOn_tangentMapWithin (m := ∞) (by simp) isOpen_ball.uniqueMDiffOn
  have h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z => (⟨z, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) (ball 0 1) :=
    contMDiffOn_tangent_iff.2 ⟨contMDiffOn_id, contMDiffOn_const⟩
  refine (h2.comp h3 fun z hz => hz).congr fun z hz => ?_
  have hd := (contMDiffAt_ofPlane hz).mdifferentiableAt (by simp)
  have h4 := mfderiv_comp z (Disc.contMDiff_val.mdifferentiable (by simp) (ofPlane z)) hd
  have h5 : val ∘ ofPlane =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using val_ofPlane (ball_subset_closedBall hw)
  rw [h5.mfderiv_eq, mfderiv_id] at h4
  have h6 : velocity (ofPlane z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) ofPlane z (1 : ℂ)) = 1 :=
    (DFunLike.congr_fun h4 (1 : ℂ)).symm
  have h7 := vectorOf_velocity (ofPlane z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) ofPlane z (1 : ℂ))
  rw [h6] at h7
  simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen isOpen_ball hz]
  rw [h7]

end SkeinCount.ToricDisc
