/-
Exchanges of thinner tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thinner tubes

Pushed radially into a thin ball with one profile on the two sides, the tubes of an exchange are
exchanged by the same map.  So an exchange only sees the germs of its tubes along the cores.

## Main definitions

* `HandleCalculus.Wall.squash`: the radial map onto a ball.
* `HandleCalculus.Wall.thinCircle`, `HandleCalculus.Wall.thinSphere`: the thinner tubes.

## Main results

* `HandleCalculus.Wall.IsExchange.thin`: they are exchanged by the same map.
-/

open Set Function Filter Topology Metric Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector retraction_smul)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map of space onto the ball of radius `r`, with derivative `r` at the origin. -/
def squash (r : ℝ) (x : E) : E :=
  (r / √(1 + ‖x‖ ^ 2)) • x

/-- The radial map fixes the origin. -/
theorem squash_zero (r : ℝ) : squash r (0 : E) = 0 := smul_zero _

omit [NormedSpace ℝ E] in
/-- The factor of the radial map is positive. -/
theorem squashFactor_pos {r : ℝ} (hr : 0 < r) (x : E) : 0 < r / √(1 + ‖x‖ ^ 2) :=
  div_pos hr (Real.sqrt_pos.2 (by positivity))

/-- Only the origin goes to the origin. -/
theorem squash_eq_zero_iff {r : ℝ} (hr : 0 < r) {x : E} : squash r x = 0 ↔ x = 0 := by
  rw [squash, smul_eq_zero, or_iff_right (squashFactor_pos hr x).ne']

/-- The norm of an image. -/
theorem norm_squash {r : ℝ} (hr : 0 < r) (x : E) :
    ‖squash r x‖ = r / √(1 + ‖x‖ ^ 2) * ‖x‖ := by
  rw [squash, norm_smul, Real.norm_of_nonneg (squashFactor_pos hr x).le]

/-- The images are in the ball. -/
theorem norm_squash_lt {r : ℝ} (hr : 0 < r) (x : E) : ‖squash r x‖ < r := by
  rw [norm_squash hr, div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
  gcongr
  exact Real.lt_sqrt_of_sq_lt (by linarith)

end Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map is the chart of the ball of Mathlib. -/
theorem univBall_eq_squash {r : ℝ} (hr : 0 < r) (x : E) :
    OpenPartialHomeomorph.univBall (0 : E) r x = squash r x := by
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall,
    OpenPartialHomeomorph.unitBallBall, squash, smul_smul, div_eq_mul_inv]

/-- The radial map is injective. -/
theorem injective_squash {r : ℝ} (hr : 0 < r) : Injective (squash r : E → E) := fun x y h =>
  (OpenPartialHomeomorph.univBall (0 : E) r).injOn (by simp) (by simp)
    (by rw [univBall_eq_squash hr, univBall_eq_squash hr, h])

/-- The radial map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squash {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (squash r : E → E) := fun x =>
  ⟨{ toPartialEquiv := (OpenPartialHomeomorph.univBall (0 : E) r).toPartialEquiv
     open_source := (OpenPartialHomeomorph.univBall (0 : E) r).open_source
     open_target := (OpenPartialHomeomorph.univBall (0 : E) r).open_target
     contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
     contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 (by
       rw [OpenPartialHomeomorph.univBall_target _ hr]
       exact OpenPartialHomeomorph.contDiffOn_univBall_symm) },
    by simp, fun y _ => (univBall_eq_squash hr y).symm⟩

/-- The derivative of the radial map at the origin. -/
theorem hasFDerivAt_squash_zero (r : ℝ) :
    HasFDerivAt (squash r : E → E) (r • ContinuousLinearMap.id ℝ E) 0 := by
  have hc : ContDiff ℝ 1 fun x : E => r / √(1 + ‖x‖ ^ 2) :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity)
      fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  have h := (hc.differentiable (by simp) 0).hasFDerivAt.smul (hasFDerivAt_id (0 : E))
  convert h using 1
  · rfl
  · ext v
    simp

/-- The radial map of Euclidean space preserves the orientation. -/
theorem preserves_squash {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (Manifold.Orientation.euclidean n).Preserves (Manifold.Orientation.euclidean n)
      (squash r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine Manifold.Orientation.preserves_of_connected (isLocalDiffeomorph_squash hr)
    (x₀ := 0) (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_)
  have he : (fun j => fderiv ℝ (squash r) (0 : EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single j (1 : ℝ))) =
      fun j => r • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j := funext fun j => by
    simp [(hasFDerivAt_squash_zero (E := EuclideanSpace ℝ (Fin n)) r).fderiv]
  rw [he, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  exact Finset.prod_pos fun _ _ => hr

/-- The circle tube pushed into the ball of radius `r`. -/
def thinCircle {M : Type*} (r : ℝ) (T : CircleModel → M) (p : CircleModel) : M :=
  T (squash r p.1, p.2)

/-- The sphere tube pushed into the disc of radius `r`. -/
def thinSphere {M : Type*} (r : ℝ) (F : SphereModel → M) (q : SphereModel) : M :=
  F (q.1, squash r q.2)

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier} {r : ℝ}

/-- A thinner circle tube is a circle tube. -/
theorem IsCircleTube.thin (hT : IsCircleTube Z T) (hr : 0 < r) :
    IsCircleTube Z (thinCircle r T) := by
  have hs := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hr
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map (squash r) id) _ _
    ((hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2))
    (hT.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := hT.injective hpq
    exact Prod.ext (injective_squash hr (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · exact Manifold.Orientation.PreservesAt.comp (hT.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap (preserves_squash hr p.1)
        (Surface.circleOrientation.preservesAt_id p.2)
        ((hs p.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (((hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
        p.2)).contMDiffAt.mdifferentiableAt (by simp))

/-- A thinner sphere tube is a sphere tube. -/
theorem IsSphereTube.thin (hF : IsSphereTube M F) (hr : 0 < r) :
    IsSphereTube M (thinSphere r F) := by
  have hs := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 2)) hr
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := F) (f := Prod.map id (squash r)) _ _
    (((Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).isLocalDiffeomorph
      p.1).prodMap (hs p.2)) (hF.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := hF.injective hpq
    exact Prod.ext (Prod.ext_iff.1 h).1 (injective_squash hr (Prod.ext_iff.1 h).2)
  · exact Manifold.Orientation.PreservesAt.comp (hF.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.sphereOrientation 2).preservesAt_id p.1) (preserves_squash hr p.2)
        mdifferentiableAt_id ((hs p.2).contMDiffAt.mdifferentiableAt (by simp)))
      (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((((Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∞).isLocalDiffeomorph p.1).prodMap (hs p.2)).contMDiffAt.mdifferentiableAt (by simp))

/-- The thinner circle tube has the same core. -/
theorem circleCore_thinCircle (T : CircleModel → Z.carrier) (hr : 0 < r) :
    circleCore (thinCircle r T) = circleCore T := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, by simpa [squash_eq_zero_iff hr] using hp, rfl⟩
  · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, by simp [thinCircle, squash_zero]⟩

/-- The thinner sphere tube has the same core. -/
theorem sphereCore_thinSphere (F : SphereModel → M.carrier) (hr : 0 < r) :
    sphereCore (thinSphere r F) = sphereCore F := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, by simpa [squash_eq_zero_iff hr] using hq, rfl⟩
  · rintro ⟨⟨s, v⟩, rfl : v = 0, rfl⟩
    exact ⟨(s, (0 : EuclideanSpace ℝ (Fin 2))), rfl, by simp [thinSphere, squash_zero]⟩

/-- **Thinner tubes are exchanged by the same map.** -/
theorem IsExchange.thin (e : IsExchange Z M T F h) (hr : 0 < r) :
    IsExchange Z M (thinCircle r T) (thinSphere r F) h where
  circleTube := e.circleTube.thin hr
  sphereTube := e.sphereTube.thin hr
  isLocalDiffeomorphAt z hz := e.isLocalDiffeomorphAt z (circleCore_thinCircle T hr ▸ hz)
  preservesAt z hz := e.preservesAt z (circleCore_thinCircle T hr ▸ hz)
  injOn := circleCore_thinCircle T hr ▸ e.injOn
  image_eq := by rw [circleCore_thinCircle T hr, sphereCore_thinSphere F hr, e.image_eq]
  map_tube a ha θ := by
    show h (T (squash r a, θ)) = F (_, squash r (‖a‖ • circleVector θ))
    rw [e.map_tube _ (mt (squash_eq_zero_iff hr).1 ha) θ, norm_squash hr]
    congr 2
    · exact retraction_smul (squashFactor_pos hr a) ha
    · have : ‖‖a‖ • circleVector θ‖ = ‖a‖ := by
        rw [norm_smul, norm_norm, norm_circleVector, mul_one]
      rw [squash, this, smul_smul]

end HandleCalculus.Wall
