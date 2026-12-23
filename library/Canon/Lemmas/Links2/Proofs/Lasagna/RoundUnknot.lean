import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathFrames
import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff

/-!
# The flat unknot of space

The proofs on framings use `Canon.CircleFraming.flatUnknot`, the unit circle of the horizontal
plane of `ℝ³` with the constant vertical field.  The official framed unknot `Lasagna.roundUnknot`
lies in the 3-sphere.  The official inverse stereographic projection carries the first onto the
second, with direction and framing vectors.

## Main results

* `Published2.Links.RoundUnknot.vectors`: a framed link of the proofs as an official oriented
  framed link of `ℝ³`.
* `Published2.Links.RoundUnknot.isMappedTo_flatUnknot`: the flat unknot is carried to the official
  round unknot.
* `Published2.Links.RoundUnknot.isMappedTo_roundUnknot_iff`: it is the only oriented framed link of
  `ℝ³` carried there.
-/

open scoped Manifold ContDiff
open Canon CircleFraming HopfPair
open Real (pi)

noncomputable section

namespace Published2.Links.RoundUnknot

/-- The tangent vector `v` of `ℝ³` at the point `x`. -/
def vector (x v : EuclideanSpace ℝ (Fin 3)) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨x, v⟩

/-- The velocity of a component of a link of period one, after the change of parameter that makes
it an official link. -/
theorem mfderiv_ofPeriodOne (L : Canon.Link) (i : Fin L.numComponents) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.Link.ofPeriodOne L (Equiv.refl _) i) t (1 : ℝ) =
      (2 * pi)⁻¹ • deriv (L.curve i) ((2 * pi)⁻¹ * t) := by
  rw [mfderiv_eq_fderiv]
  exact Knot.Link.deriv_curve_comp_const_mul (L.curve i) _ t

/-- A framed link of the proofs, given by curves of period one and fields along them, as an official
oriented framed link of `ℝ³`: its directions are the positive multiples of the velocities, and its
framing vectors are the values of the fields. -/
def vectors (F : SpatialFramedLink) :
    Lasagna.OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  tangents := {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = vector (F.curve i t) (a • deriv (F.curve i) t)}
  framing := {v | ∃ i t, v = vector (F.curve i t) (F.framing i t)}
  exists_parametrization' := by
    have hp : 0 < 2 * pi := by positivity
    have hs : ContDiff ℝ ∞ fun t : ℝ => (2 * pi)⁻¹ * t := contDiff_const.mul contDiff_id
    refine ⟨F.numComponents, Knot.Link.ofPeriodOne F.toLink (Equiv.refl _),
      fun i t => vector (F.curve i ((2 * pi)⁻¹ * t)) (F.framing i ((2 * pi)⁻¹ * t)),
      fun i t => ?_, fun i t => ?_, fun i t => rfl, fun i t c h => ?_, ?_, ?_⟩
    · rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨((F.smooth i).comp hs).contMDiff t, ?_⟩
      exact ((((F.isFraming i).smooth).comp hs).contMDiff t).congr_of_eventuallyEq
        (.of_forall fun x => by simp [vector])
    · have h : (2 * pi)⁻¹ * (t + 2 * pi) = (2 * pi)⁻¹ * t + 1 := by
        rw [mul_add, inv_mul_cancel₀ hp.ne']
      exact congrArg₂ vector (by rw [h, F.periodic i]) (by rw [h, (F.isFraming i).periodic])
    · have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
      rw [mfderiv_ofPeriodOne] at h2
      exact (F.isFraming i).ne_smul_deriv _ (c * (2 * pi)⁻¹) (h2.trans (smul_smul _ _ _))
    · have key : ∀ i t (a : ℝ), (⟨Knot.Link.ofPeriodOne F.toLink (Equiv.refl _) i t, a •
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.Link.ofPeriodOne F.toLink (Equiv.refl _) i) t (1 : ℝ)⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
          vector (F.curve i ((2 * pi)⁻¹ * t))
            ((a * (2 * pi)⁻¹) • deriv (F.curve i) ((2 * pi)⁻¹ * t)) := fun i t a =>
        congrArg (vector _) (by rw [mfderiv_ofPeriodOne]; exact smul_smul _ _ _)
      ext v
      constructor
      · rintro ⟨i, t, a, ha, rfl⟩
        refine ⟨i, 2 * pi * t, a * (2 * pi), by positivity, ?_⟩
        rw [key, inv_mul_cancel_left₀ hp.ne', mul_inv_cancel_right₀ hp.ne']
      · rintro ⟨i, t, a, ha, rfl⟩
        exact ⟨i, (2 * pi)⁻¹ * t, a * (2 * pi)⁻¹, by positivity, key i t a⟩
    · ext v
      constructor
      · rintro ⟨i, t, rfl⟩
        refine ⟨i, 2 * pi * t, ?_⟩
        beta_reduce
        rw [inv_mul_cancel_left₀ hp.ne']
      · rintro ⟨i, t, rfl⟩
        exact ⟨i, _, rfl⟩

/-- The flat unknot of the proofs runs along the official round unknot of `ℝ³`, which is its own
mirror image. -/
theorem mirror_unknot_apply (i : Fin 1) (j : Fin flatUnknot.numComponents) (t : ℝ) :
    Knot.unknot.mirror i (2 * pi * t) = flatUnknot.curve j t := by
  rw [show flatUnknot.curve j = horizontalCircle from curve_unlink_one j]
  change Knot.mirrorMap (Knot.unknotCurve _) = _
  rw [Knot.mirrorMap_apply]
  ext k
  fin_cases k <;> simp [Knot.unknotCurve, horizontalCircle]

/-- The differential of the inverse stereographic projection takes the velocity of the flat unknot
to a multiple of the velocity of its image. -/
theorem tangentMap_stereoInv_velocity (i : Fin 1) (j : Fin flatUnknot.numComponents) (t a : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
        (vector (flatUnknot.curve j t) (a • deriv (flatUnknot.curve j) t)) =
      ⟨Knot.unknot.mirror.toSphere i (2 * pi * t), (a * (2 * pi)) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.mirror.toSphere i) (2 * pi * t) (1 : ℝ)⟩ := by
  set u := Knot.unknot.mirror
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (u i) (2 * pi * t) :=
    (u.contMDiff i).mdifferentiableAt (by simp)
  have hd : deriv (flatUnknot.curve j) t = (2 * pi) • deriv (u i) (2 * pi * t) := by
    rw [← Knot.Link.deriv_curve_comp_const_mul]
    exact congrArg (deriv · t) (funext fun s => (mirror_unknot_apply i j s).symm)
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (u.toSphere i) (2 * pi * t) (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (u i (2 * pi * t)) (deriv (u i) (2 * pi * t)) := by
    have h := mfderiv_comp (2 * pi * t)
      (Knot.contMDiff_stereoInv.mdifferentiableAt (x := u i (2 * pi * t)) (by simp)) hu
    refine (congrArg (fun φ => φ (1 : ℝ)) h).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hd, ← mirror_unknot_apply i, hv, smul_smul]
  exact congrArg (Bundle.TotalSpace.mk _)
    (map_smul (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (u i (2 * pi * t))) _ _)

/-- The official inverse stereographic projection carries the flat unknot of the proofs, the unit
circle of the horizontal plane with the constant vertical field, onto the official round unknot of
the 3-sphere, with direction and framing vectors. -/
theorem isMappedTo_flatUnknot :
    (vectors flatUnknot).IsMappedTo Knot.stereoInv Lasagna.roundUnknot := by
  have hp : 0 < 2 * pi := by positivity
  obtain ⟨j⟩ : Nonempty (Fin flatUnknot.numComponents) := ⟨(0 : Fin 1)⟩
  obtain ⟨h1, h2⟩ := Lasagna.DeathMovie.isVerticalMirror_roundUnknot
  constructor
  · rw [h1]
    ext v
    constructor
    · rintro ⟨_, ⟨j, t, a, ha, rfl⟩, rfl⟩
      exact ⟨0, 2 * pi * t, a * (2 * pi), by positivity, tangentMap_stereoInv_velocity 0 j t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      refine ⟨_, ⟨j, (2 * pi)⁻¹ * t, a * (2 * pi)⁻¹, by positivity, rfl⟩, ?_⟩
      rw [tangentMap_stereoInv_velocity i, mul_inv_cancel_left₀ hp.ne',
        inv_mul_cancel_right₀ hp.ne']
  · rw [h2]
    ext v
    constructor
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      refine ⟨0, 2 * pi * t, ?_⟩
      rw [mirror_unknot_apply 0 j]
      rfl
    · rintro ⟨i, t, rfl⟩
      refine ⟨_, ⟨j, (2 * pi)⁻¹ * t, rfl⟩, ?_⟩
      rw [← mirror_unknot_apply i, mul_inv_cancel_left₀ hp.ne']
      rfl

/-- The flat unknot of the proofs is the only oriented framed link of `ℝ³` that is carried to the
official round unknot. -/
theorem isMappedTo_roundUnknot_iff
    (K : Lasagna.OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    K.IsMappedTo Knot.stereoInv Lasagna.roundUnknot ↔ K = vectors flatUnknot := by
  have hinj : Function.Injective (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv) := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    obtain ⟨hx, hv⟩ := (Bundle.TotalSpace.mk.injEq _ _ _ _).mp h
    obtain rfl : x = y := Knot.stereoInv_injective hx
    exact congrArg (Bundle.TotalSpace.mk x) (Knot.mfderiv_stereoInv_injective x (eq_of_heq hv))
  refine ⟨fun h => Lasagna.OrientedFramedLink.ext ?_ ?_, fun h => h ▸ isMappedTo_flatUnknot⟩
  · exact hinj.image_injective (h.1.trans isMappedTo_flatUnknot.1.symm)
  · exact hinj.image_injective (h.2.trans isMappedTo_flatUnknot.2.symm)

end Published2.Links.RoundUnknot
