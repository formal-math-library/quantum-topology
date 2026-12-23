/-
Frames of a lasagna diagram: a view of the ball and coordinates of its inner balls.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.DirDiffeo
import Canon.Lemmas.Lasagna.GlTwo.Coned.DiagramRegion
import Canon.Lemmas.Lasagna.GlTwo.Coned.View

/-!
# Frames of a diagram

A frame over parameters `P` is a view of the ball with smooth coordinates of every inner ball, which
on the sphere are the parametrisation after a moving diffeomorphism, such that view and coordinates
agree in orientation at the centres.  At a centre it gives a place in space-time and a linear map
from the directions there to those of the coordinates.

## Main definitions and results

* `Lasagna.GlTwo.BallFrame P D`: the structure.
* `BallFrame.place`, `BallFrame.coneLinear`: the places and linear maps at the centres.
* `BallFrame.coneDir`: how an inner sphere is seen in the directions at its place.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- A view of the ball and coordinates of the inner balls of a diagram, moving with parameters. -/
structure BallFrame (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : Lasagna.Diagram L T) where
  /-- The view. -/
  view : BallView P
  /-- The coordinates, over the parameters. -/
  chart : ι → OpenPartialHomeomorph (P × E4) (P × E4)
  /-- They are smooth. -/
  chart_contDiffOn' : ∀ i, ContDiffOn ℝ ∞ (chart i) (chart i).source
  /-- So are their inverses. -/
  chart_symm_contDiffOn' : ∀ i, ContDiffOn ℝ ∞ (chart i).symm (chart i).target
  /-- They keep the parameters. -/
  chart_fst' : ∀ i, ∀ x ∈ (chart i).source, (chart i x).1 = x.1
  /-- They are defined on the closed unit balls. -/
  mem_source' : ∀ i p (q : E4), ‖q‖ ≤ 1 → (p, q) ∈ (chart i).source
  /-- These go onto the balls of the diagram. -/
  image_ball' : ∀ i p, (fun q => (chart i (p, q)).2) '' closedBall 0 1 = (D.ball i).image
  /-- The diffeomorphisms of the inner spheres. -/
  sphereCoord : ι → P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- They keep the orientation. -/
  sphereCoord_preserves' : ∀ i p,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (sphereCoord i p)
  /-- They move smoothly. -/
  sphereCoord_contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
    fun q : P × S3 => sphereCoord i q.1 q.2
  /-- So do their inverses. -/
  sphereCoord_symm_contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
    fun q : P × S3 => (sphereCoord i q.1).symm q.2
  /-- On the sphere the coordinates are the parametrisation after these. -/
  chart_sphere' : ∀ i p (u : S3),
    (chart i (p, (u : E4))).2 = (D.ball i).sphereMap (sphereCoord i p u)
  /-- At the centres view and coordinates agree in orientation. -/
  positive' : ∀ i p, 0 <
    LinearMap.det ((fderiv ℝ (fun z => view.toFun (p, z))
      (view.place (p, (chart i (p, 0)).2))).comp (spaceTime : E4 →L[ℝ] R3 × ℝ)).toLinearMap *
    LinearMap.det (fderiv ℝ (fun q => (chart i (p, q)).2) 0).toLinearMap

namespace BallFrame

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Lasagna.Diagram L T}
  (F : BallFrame P D)

/-- The point of a coordinate. -/
def coord (i : ι) (x : P × E4) : E4 := (F.chart i x).2

/-- The coordinate of a point. -/
def coordInv (i : ι) (x : P × E4) : E4 := ((F.chart i).symm x).2

/-- The centre of a ball. -/
def middle (i : ι) (p : P) : E4 := F.coord i (p, 0)

/-- The place in space-time over the centre of a ball. -/
def place (i : ι) (p : P) : R3 × ℝ := F.view.place (p, F.middle i p)

theorem chart_symm_fst (i : ι) {x : P × E4} (hx : x ∈ (F.chart i).target) :
    ((F.chart i).symm x).1 = x.1 := by
  have h := F.chart_fst' i _ ((F.chart i).map_target hx)
  rwa [(F.chart i).right_inv hx, eq_comm] at h

theorem contDiffAt_coord (i : ι) {x : P × E4} (hx : x ∈ (F.chart i).source) :
    ContDiffAt ℝ ∞ (F.coord i) x :=
  contDiffAt_snd.comp x
    ((F.chart_contDiffOn' i).contDiffAt ((F.chart i).open_source.mem_nhds hx))

theorem contDiffAt_coordInv (i : ι) {x : P × E4} (hx : x ∈ (F.chart i).target) :
    ContDiffAt ℝ ∞ (F.coordInv i) x :=
  contDiffAt_snd.comp x
    ((F.chart_symm_contDiffOn' i).contDiffAt ((F.chart i).open_target.mem_nhds hx))

theorem chart_eq (i : ι) {p : P} {q : E4} (hq : (p, q) ∈ (F.chart i).source) :
    F.chart i (p, q) = (p, F.coord i (p, q)) :=
  Prod.ext (F.chart_fst' i _ hq) rfl

theorem mem_target (i : ι) {p : P} {q : E4} (hq : (p, q) ∈ (F.chart i).source) :
    (p, F.coord i (p, q)) ∈ (F.chart i).target :=
  F.chart_eq i hq ▸ (F.chart i).map_source hq

theorem coordInv_coord (i : ι) {p : P} {q : E4} (hq : (p, q) ∈ (F.chart i).source) :
    F.coordInv i (p, F.coord i (p, q)) = q := by
  rw [coordInv, ← F.chart_eq i hq, (F.chart i).left_inv hq]

theorem coord_coordInv (i : ι) {p : P} {y : E4} (hy : (p, y) ∈ (F.chart i).target) :
    F.coord i (p, F.coordInv i (p, y)) = y := by
  have e : ((p, F.coordInv i (p, y)) : P × E4) = (F.chart i).symm (p, y) :=
    Prod.ext (F.chart_symm_fst i hy).symm rfl
  rw [coord, e, (F.chart i).right_inv hy]

theorem hasFDerivAt_coord (i : ι) {p : P} {q : E4} (hq : (p, q) ∈ (F.chart i).source) :
    HasFDerivAt (fun x => F.coord i (p, x)) (fderiv ℝ (fun x => F.coord i (p, x)) q) q :=
  (((F.contDiffAt_coord i hq).differentiableAt (by simp)).comp (f := fun x => (p, x)) q
    ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt

theorem hasFDerivAt_coordInv (i : ι) {p : P} {y : E4} (hy : (p, y) ∈ (F.chart i).target) :
    HasFDerivAt (fun x => F.coordInv i (p, x)) (fderiv ℝ (fun x => F.coordInv i (p, x)) y) y :=
  (((F.contDiffAt_coordInv i hy).differentiableAt (by simp)).comp (f := fun x => (p, x)) y
    ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt

/-- The differential of the inverse undoes that of the coordinates. -/
theorem fderiv_coordInv_coord (i : ι) {p : P} {q : E4} (hq : (p, q) ∈ (F.chart i).source)
    (v : E4) :
    fderiv ℝ (fun x => F.coordInv i (p, x)) (F.coord i (p, q))
      (fderiv ℝ (fun x => F.coord i (p, x)) q v) = v := by
  have h := (F.hasFDerivAt_coordInv i (F.mem_target i hq)).comp q (F.hasFDerivAt_coord i hq)
  have h' := h.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
    (eventually_of_mem (((F.chart i).open_source.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hq) fun x hx => F.coordInv_coord i hx))
  exact congrArg (fun L : E4 →L[ℝ] E4 => L v) h'

/-- The differential of the coordinates undoes that of the inverse. -/
theorem fderiv_coord_coordInv (i : ι) {p : P} {y : E4} (hy : (p, y) ∈ (F.chart i).target)
    (v : E4) :
    fderiv ℝ (fun x => F.coord i (p, x)) (F.coordInv i (p, y))
      (fderiv ℝ (fun x => F.coordInv i (p, x)) y v) = v := by
  have hs : (p, F.coordInv i (p, y)) ∈ (F.chart i).source := by
    have e : ((p, F.coordInv i (p, y)) : P × E4) = (F.chart i).symm (p, y) :=
      Prod.ext (F.chart_symm_fst i hy).symm rfl
    exact e ▸ (F.chart i).map_target hy
  have h := (F.hasFDerivAt_coord i hs).comp y (F.hasFDerivAt_coordInv i hy)
  have h' := h.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
    (eventually_of_mem (((F.chart i).open_target.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hy) fun x hx => F.coord_coordInv i hx))
  exact congrArg (fun L : E4 →L[ℝ] E4 => L v) h'

theorem middle_mem (i : ι) (p : P) : F.middle i p ∈ (D.ball i).image :=
  (F.image_ball' i p).subset ⟨0, mem_closedBall_self zero_le_one, rfl⟩

theorem norm_middle_lt (i : ι) (p : P) : ‖F.middle i p‖ < 1 :=
  mem_ball_zero_iff.1 (D.image_subset' i (F.middle_mem i p))

theorem contDiff_middle (i : ι) : ContDiff ℝ ∞ (F.middle i) :=
  contDiff_iff_contDiffAt.2 fun p => (F.contDiffAt_coord i (F.mem_source' i p 0 (by simp))).comp p
    (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiff_placeOf (i : ι) : ContDiff ℝ ∞ (F.place i) :=
  F.view.contDiff_place (F.contDiff_middle i) (F.norm_middle_lt i)

theorem place_spec (i : ι) (p : P) :
    (F.place i p).2 < 0 ∧ F.view.toFun (p, F.place i p) = F.middle i p :=
  F.view.place_spec' p _ (F.norm_middle_lt i p)

/-- The view read in the coordinates at a place, linearised. -/
def coneMapLinear (i : ι) (p : P) : E4 →L[ℝ] E4 :=
  ((fderiv ℝ (fun x => F.coordInv i (p, x)) (F.middle i p)).comp
    (fderiv ℝ (fun z => F.view.toFun (p, z)) (F.place i p))).comp
      (spaceTime : E4 →L[ℝ] R3 × ℝ)

theorem det_coneMapLinear_pos (i : ι) (p : P) : 0 < (F.coneMapLinear i p).toLinearMap.det := by
  have h := F.positive' i p
  set A := (F.coneMapLinear i p).toLinearMap
  set C := (fderiv ℝ (fun q => F.coord i (p, q)) 0).toLinearMap
  have hs : (p, (0 : E4)) ∈ (F.chart i).source := F.mem_source' i p 0 (by simp)
  have e : C ∘ₗ A = ((fderiv ℝ (fun z => F.view.toFun (p, z)) (F.place i p)).comp
      (spaceTime : E4 →L[ℝ] R3 × ℝ)).toLinearMap := LinearMap.ext fun v => by
    have h1 := F.fderiv_coord_coordInv i (F.mem_target i hs)
      (fderiv ℝ (fun z => F.view.toFun (p, z)) (F.place i p) (spaceTime v))
    rwa [F.coordInv_coord i hs] at h1
  have h' : 0 < LinearMap.det (C ∘ₗ A) * LinearMap.det C := by
    rw [e]
    exact h
  rw [LinearMap.det_comp, mul_comm (LinearMap.det C), mul_assoc] at h'
  rcases lt_trichotomy A.det 0 with h0 | h0 | h0
  · nlinarith [mul_self_nonneg (LinearMap.det C)]
  · rw [h0, zero_mul] at h'
    exact absurd h' (lt_irrefl 0)
  · exact h0

/-- The linear map at a place, as an automorphism. -/
def coneLinear (i : ι) (p : P) : E4 ≃L[ℝ] E4 :=
  (LinearMap.equivOfDetNeZero (F.coneMapLinear i p).toLinearMap
    (F.det_coneMapLinear_pos i p).ne').toContinuousLinearEquiv

theorem coneLinear_coe (i : ι) (p : P) :
    (F.coneLinear i p : E4 →L[ℝ] E4) = F.coneMapLinear i p :=
  ContinuousLinearMap.ext fun _ => rfl

theorem contDiff_coneLinear (i : ι) :
    ContDiff ℝ ∞ fun p => (F.coneLinear i p : E4 →L[ℝ] E4) := by
  simp only [F.coneLinear_coe]
  refine contDiff_iff_contDiffAt.2 fun p => (ContDiffAt.clm_comp ?_ ?_).clm_comp contDiffAt_const
  · exact ContDiffAt.fderiv (f := fun p x => F.coordInv i (p, x)) (n := ∞)
      (F.contDiffAt_coordInv i (F.mem_target i (F.mem_source' i p 0 (by simp))))
      (F.contDiff_middle i).contDiffAt le_rfl
  · exact ContDiffAt.fderiv (f := fun p z => F.view.toFun (p, z)) (n := ∞)
      F.view.contDiff'.contDiffAt (F.contDiff_placeOf i).contDiffAt le_rfl

/-- How an inner sphere is seen in the directions at its place. -/
def coneDir (i : ι) (p : P) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (dirDiffeo (F.coneLinear i p)).trans (F.sphereCoord i p)

theorem preserves_coneDir (i : ι) (p : P) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (F.coneDir i p) :=
  (F.sphereCoord_preserves' i p).comp
    (preserves_dirDiffeo _ (by rw [F.coneLinear_coe]; exact F.det_coneMapLinear_pos i p))
    ((F.sphereCoord i p).contMDiff.mdifferentiable (by simp))
    ((dirDiffeo _).contMDiff.mdifferentiable (by simp))

theorem contMDiff_coneDir (i : ι) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => F.coneDir i q.1 q.2 :=
  ContMDiff.comp (g := fun q : P × S3 => F.sphereCoord i q.1 q.2)
    (f := fun q : P × S3 => (q.1, dirDiffeo (F.coneLinear i q.1) q.2))
    (F.sphereCoord_contMDiff' i)
    (contMDiff_fst.prodMk (contMDiff_dirDiffeo (F.contDiff_coneLinear i)))

theorem contMDiff_coneDir_symm (i : ι) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => (F.coneDir i q.1).symm q.2 :=
  ContMDiff.comp (g := fun q : P × S3 => (dirDiffeo (F.coneLinear i q.1)).symm q.2)
    (f := fun q : P × S3 => (q.1, (F.sphereCoord i q.1).symm q.2))
    (contMDiff_dirDiffeo_symm (F.contDiff_coneLinear i))
    (contMDiff_fst.prodMk (F.sphereCoord_symm_contMDiff' i))

end BallFrame

end Lasagna.GlTwo

end
