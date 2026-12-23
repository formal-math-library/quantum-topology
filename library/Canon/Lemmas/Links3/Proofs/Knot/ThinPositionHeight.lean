import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Links2.ThinPosition.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width

/-!
# The height on a knot and knots of generic height

The proof about thin position reads the height on a knot of `ℝ³`, with parameter of period one,
after inverse stereographic projection.  It is the standard height function of the 3-sphere on the
knot, and a knot has generic height there exactly when its image in the 3-sphere, with parameter
of period `2π`, is in general position with respect to the standard height function.

## Main results

* `Published3.Links.ThinPosition.height_eq_sphereHeight`: the two heights agree.
* `Published3.Links.ThinPosition.hasGenericHeight_iff`: generic height is general position.
-/

noncomputable section

open Metric Published2.ThinPosition Real Set
open scoped Manifold

namespace Published3.Links.ThinPosition

/-- The height on a knot is the standard height function of the 3-sphere at its points. -/
theorem height_eq_sphereHeight (K : Canon.Knot) (t : ℝ) :
    Canon.ThinPosition.height K t = sphereHeight (Canon.toSphereThree (K.curve t)) :=
  rfl

/-- The knot of the 3-sphere given by a knot of `ℝ³`: its image under inverse stereographic
projection, with parameter of period `2π`. -/
def sphereKnot (K : Canon.Knot) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)).toSphere

/-- The points of the knot of the 3-sphere given by a knot of `ℝ³`. -/
theorem sphereKnot_apply (K : Canon.Knot) (i : Fin 1) (s : ℝ) :
    sphereKnot K i s = Canon.toSphereThree (K.curve ((2 * π)⁻¹ * s)) := by
  rw [Knot.toSphereThree_eq_stereoInv]
  exact congrArg (fun γ : ℝ → EuclideanSpace ℝ (Fin 3) => Knot.stereoInv (γ ((2 * π)⁻¹ * s)))
    (K.curve_apply _)

/-- The standard height along the knot of the 3-sphere is the height with its parameter
rescaled. -/
theorem sphereHeight_sphereKnot (K : Canon.Knot) (i : Fin 1) :
    (fun s => sphereHeight (sphereKnot K i s)) =
      fun s => Canon.ThinPosition.height K ((2 * π)⁻¹ * s) :=
  funext fun s => by rw [sphereKnot_apply, height_eq_sphereHeight]

/-- The derivative of the standard height along the knot of the 3-sphere. -/
theorem deriv_sphereHeight_sphereKnot (K : Canon.Knot) (i : Fin 1) :
    deriv (fun s => sphereHeight (sphereKnot K i s)) =
      fun s => (2 * π)⁻¹ * deriv (Canon.ThinPosition.height K) ((2 * π)⁻¹ * s) :=
  funext fun s => by
    rw [sphereHeight_sphereKnot, deriv_comp_mul_left, smul_eq_mul]

/-- The second derivative of the standard height along the knot of the 3-sphere. -/
theorem deriv_deriv_sphereHeight_sphereKnot (K : Canon.Knot) (i : Fin 1) (s : ℝ) :
    deriv (deriv fun s => sphereHeight (sphereKnot K i s)) s =
      (2 * π)⁻¹ * ((2 * π)⁻¹ *
        deriv (deriv (Canon.ThinPosition.height K)) ((2 * π)⁻¹ * s)) := by
  rw [deriv_sphereHeight_sphereKnot, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]

/-- The height of a point of a knot of `ℝ³` is `-1` only at the origin, and never `1`. -/
theorem height_ne_iff (K : Canon.Knot) (t : ℝ) :
    (Canon.ThinPosition.height K t ≠ 1 ∧ Canon.ThinPosition.height K t ≠ -1) ↔
      K.curve t ≠ 0 := by
  have h : ‖K.curve t‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [Canon.ThinPosition.height_eq]
  have h1 : 1 - 2 / (‖K.curve t‖ ^ 2 + 1) ≠ 1 := by
    have : 2 / (‖K.curve t‖ ^ 2 + 1) ≠ 0 := by positivity
    simpa using this
  have h2 : 1 - 2 / (‖K.curve t‖ ^ 2 + 1) = -1 ↔ K.curve t = 0 := by
    rw [sub_eq_iff_eq_add, ← norm_eq_zero]
    constructor
    · intro e
      have e' : 2 / (‖K.curve t‖ ^ 2 + 1) = 2 := by linarith
      rw [div_eq_iff h] at e'
      have : ‖K.curve t‖ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · intro e
      rw [e]
      norm_num
  exact ⟨fun e => fun e' => e.2 (h2.2 e'), fun e => ⟨h1, fun e' => e (h2.1 e')⟩⟩

/-- A function of period one takes at the fractional part of a number its value at the number. -/
theorem apply_fract {β : Type*} {f : ℝ → β} (hf : Function.Periodic f 1) (r : ℝ) :
    f (Int.fract r) = f r := by
  simpa using hf.sub_int_mul_eq ⌊r⌋ (x := r)

/-- A knot of `ℝ³` has generic height exactly when its image in the 3-sphere is in general
position with respect to the standard height function. -/
theorem hasGenericHeight_iff (K : Canon.Knot) :
    Canon.ThinPosition.HasGenericHeight K ↔ IsGeneric (sphereKnot K) sphereHeight := by
  rw [isGeneric_sphereHeight_iff]
  change _ ↔ (∀ t, sphereHeight (sphereKnot K 0 t) ≠ 1 ∧ sphereHeight (sphereKnot K 0 t) ≠ -1) ∧
    (∀ t, deriv (fun s => sphereHeight (sphereKnot K 0 s)) t = 0 →
      deriv (deriv fun s => sphereHeight (sphereKnot K 0 s)) t ≠ 0) ∧
    ∀ s t, deriv (fun r => sphereHeight (sphereKnot K 0 r)) s = 0 →
      deriv (fun r => sphereHeight (sphereKnot K 0 r)) t = 0 →
        sphereHeight (sphereKnot K 0 s) = sphereHeight (sphereKnot K 0 t) →
          sphereKnot K 0 s = sphereKnot K 0 t
  have hp : (2 * π) ≠ 0 := by positivity
  have hi : (2 * π)⁻¹ ≠ 0 := inv_ne_zero hp
  have hs : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ hp
  have hper := Canon.ThinPosition.periodic_height K
  have hper' : Function.Periodic (deriv (Canon.ThinPosition.height K)) 1 := fun t => by
    rw [← deriv_comp_add_const, funext hper]
  have hcrit : ∀ s : ℝ, deriv (fun r => sphereHeight (sphereKnot K 0 r)) s = 0 ↔
      deriv (Canon.ThinPosition.height K) ((2 * π)⁻¹ * s) = 0 := fun s => by
    rw [deriv_sphereHeight_sphereKnot, mul_eq_zero, or_iff_right hi]
  have hval : ∀ s : ℝ, sphereHeight (sphereKnot K 0 s) =
      Canon.ThinPosition.height K ((2 * π)⁻¹ * s) := congrFun (sphereHeight_sphereKnot K 0)
  constructor
  · rintro ⟨h0, hsimple, hinj⟩
    refine ⟨fun t => ?_, fun t h => ?_, fun s t h h' he => ?_⟩
    · rw [hval]
      exact (height_ne_iff K _).2 (h0 _)
    · rw [deriv_deriv_sphereHeight_sphereKnot]
      exact mul_ne_zero hi (mul_ne_zero hi (hsimple _ ((hcrit t).1 h)))
    · rw [hcrit] at h h'
      rw [hval, hval] at he
      have hf : ∀ r : ℝ, deriv (Canon.ThinPosition.height K) r = 0 →
          Int.fract r ∈ Canon.ThinPosition.critical K := fun r hr =>
        ⟨⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, by rw [apply_fract hper']; exact hr⟩
      have := hinj (hf _ h) (hf _ h') (by rw [apply_fract hper, apply_fract hper]; exact he)
      rw [sphereKnot_apply, sphereKnot_apply, ← apply_fract K.periodic_curve, this,
        apply_fract K.periodic_curve]
  · rintro ⟨h0, hsimple, hinj⟩
    refine ⟨fun t => ?_, fun t h h2 => ?_, fun s hs' t ht' he => ?_⟩
    · have := h0 (2 * π * t)
      rw [hval, hs] at this
      exact (height_ne_iff K t).1 this
    · refine hsimple (2 * π * t) ((hcrit _).2 (by rw [hs]; exact h)) ?_
      rw [deriv_deriv_sphereHeight_sphereKnot, hs, h2, mul_zero, mul_zero]
    · have := hinj (2 * π * s) (2 * π * t) ((hcrit _).2 (by rw [hs]; exact hs'.2))
        ((hcrit _).2 (by rw [hs]; exact ht'.2)) (by rw [hval, hval, hs, hs]; exact he)
      rw [sphereKnot_apply, sphereKnot_apply, hs, hs] at this
      have hI : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → r ∈ Ico (0 : ℝ) (0 + 1) := fun h => by
        rwa [zero_add]
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hI hs'.1) (hI ht'.1)).1
        (K.coe_eq_of_curve_eq (Canon.toSphereThree_injective this))

end Published3.Links.ThinPosition
