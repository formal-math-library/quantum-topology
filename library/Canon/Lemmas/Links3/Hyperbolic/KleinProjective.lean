/-
Isometries as projective maps of the Klein model.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.FlipCrossing
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Links3.Geometry.RegularTransfer

/-!
# Projective maps of the Klein model

A point of the Klein model is the direction of a vector of `ℝ⁴` with a positive first coordinate.
So linear maps of `ℝ⁴`, and in particular isometries of hyperbolic space, are projective maps of the
Klein model.

## Main results

* `Hyperbolic.isProjective_of_linearEquiv`: linear maps.
* `Hyperbolic.isProjective_sphereMap`: isometries, on the sphere at infinity.
-/

noncomputable section

open Set Function
open scoped OnePoint

namespace Hyperbolic

variable {ι : Type*} {P : Set ι} {p p' : ι → Fin 3 → ℝ} {v v' : ι → Fin 4 → ℝ}

/-- An affine function of the Klein model is a linear form on the vectors over its points, divided
by their first coordinate. -/
theorem exists_affineMap_of_linearEquiv (L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hv' : ∀ i ∈ P, 0 < v' i 0)
    (hp : ∀ i ∈ P, v i = v i 0 • Matrix.vecCons 1 (p i))
    (hp' : ∀ i ∈ P, v' i = v' i 0 • Matrix.vecCons 1 (p' i)) (hL : ∀ i ∈ P, L (v i) = v' i)
    (f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ f' : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, ∀ i ∈ P, f' (p' i) = v i 0 / v' i 0 * f (p i) := by
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    f.linear ∘ₗ LinearMap.funLeft ℝ ℝ Fin.succ + f 0 • LinearMap.proj 0
  have hφ : ∀ (c : ℝ) x, φ (c • Matrix.vecCons 1 x) = c * f x := fun c x => by
    rw [map_smul, smul_eq_mul, show f x = f.linear x + f 0 from congrFun f.decomp x]
    simp [φ, LinearMap.funLeft, Function.comp_def]
  let ψ := φ ∘ₗ L.symm.toLinearMap
  let j : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := Matrix.vecCons 0
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  refine ⟨(ψ ∘ₗ j).toAffineMap + AffineMap.const ℝ _ (ψ (Pi.single 0 1)), fun i hi => ?_⟩
  have h1 : Matrix.vecCons 0 (p' i) + Pi.single 0 1 = Matrix.vecCons 1 (p' i) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  have h2 : v' i 0 * ψ (Matrix.vecCons 1 (p' i)) = v i 0 * f (p i) := by
    rw [← smul_eq_mul, ← map_smul, ← hp' i hi, ← hφ, ← hp i hi, ← hL i hi]
    exact congrArg φ (L.symm_apply_apply _)
  show ψ (Matrix.vecCons 0 (p' i)) + ψ (Pi.single 0 1) = _
  rw [← map_add, h1, div_mul_eq_mul_div, eq_div_iff (hv' i hi).ne', mul_comm, h2]

/-- **Linear maps are projective maps of the Klein model.** -/
theorem isProjective_of_linearEquiv (L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (hv : ∀ i ∈ P, 0 < v i 0)
    (hv' : ∀ i ∈ P, 0 < v' i 0) (hp : ∀ i ∈ P, v i = v i 0 • Matrix.vecCons 1 (p i))
    (hp' : ∀ i ∈ P, v' i = v' i 0 • Matrix.vecCons 1 (p' i)) (hL : ∀ i ∈ P, L (v i) = v' i)
    (hi : InjOn p P) (hi' : InjOn p' P) :
    Published3.RegularFlip.IsProjective P p p' fun i => v i 0 / v' i 0 where
  pos i hi := div_pos (hv i hi) (hv' i hi)
  injOn := hi
  injOn' := hi'
  exists_affineMap f := exists_affineMap_of_linearEquiv L hv' hp hp' hL f
  exists_affineMap' f' := by
    obtain ⟨f, hf⟩ := exists_affineMap_of_linearEquiv L.symm hv hp' hp
      (fun i hi => by rw [← hL i hi, L.symm_apply_apply]) f'
    refine ⟨f, fun i hi => ?_⟩
    have := (hv i hi).ne'
    have := (hv' i hi).ne'
    rw [hf i hi]
    field_simp

/-- Linearly independent vectors lie over affinely independent points. -/
theorem affineIndependent_of_linearIndependent (hv : ∀ i, 0 < v i 0)
    (hp : ∀ i, v i = v i 0 • Matrix.vecCons 1 (p i)) (h : LinearIndependent ℝ v) :
    AffineIndependent ℝ p := by
  refine affineIndependent_iff.2 fun s w hw hw' i hi => ?_
  have := linearIndependent_iff'.1 h s (fun i => w i / v i 0) ?_ i hi
  · exact (div_eq_zero_iff.1 this).resolve_right (hv i).ne'
  · have e : ∀ i ∈ s, (w i / v i 0) • v i = w i • Matrix.vecCons 1 (p i) := fun i _ => by
      conv_lhs => rw [hp i, smul_smul, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
        div_mul_cancel₀ _ (hv i).ne']
    rw [Finset.sum_congr rfl e]
    funext k
    rw [Finset.sum_apply]
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hw
    · simpa using congrFun hw' k

/-- A null vector of the future lies over the point of the Klein model at its ideal point. -/
theorem eq_smul_vecCons_kleinPoint {v : Fin 4 → ℝ}
    (h : _root_.UpperHalfSpace.minkowskiPairing v v = 0) (h0 : 0 < v 0) :
    v = v 0 • Matrix.vecCons 1 (kleinPoint (FurtherTheory.OctahedralKnot.idealPoint v)) := by
  rw [FurtherTheory.OctahedralKnot.kleinPoint_idealPoint h h0]
  have := h0.ne'
  funext i
  fin_cases i <;> simp [this]

/-- The null vector of a point at infinity lies over its point of the Klein model. -/
theorem nullLift_eq_smul_vecCons (w : OnePoint ℂ) :
    nullLift w = nullLift w 0 • Matrix.vecCons 1 (kleinPoint w) := by
  have h := lorentz_nullLift_self w
  rw [UpperHalfSpace.lorentz_apply] at h
  have := eq_smul_vecCons_kleinPoint (v := nullLift w)
    (by rw [_root_.UpperHalfSpace.minkowskiPairing]; linarith) (nullLift_zero_pos w)
  rwa [show FurtherTheory.OctahedralKnot.idealPoint (nullLift w) = w from nullPoint_nullLift w]
    at this

/-- **Isometries are projective maps of the Klein model.** -/
theorem isProjective_sphereMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : Set (OnePoint ℂ)) :
    ∃ s, Published3.RegularFlip.IsProjective P kleinPoint (kleinPoint ∘ sphereMap f) s := by
  have hinj : Injective (sphereMap f) :=
    LeftInverse.injective (g := sphereMap f⁻¹) (sphereMap_inv_apply f)
  refine ⟨_, isProjective_of_linearEquiv (v := nullLift) (v' := fun p => lorentzMap f (nullLift p))
    (lorentzMap f) (fun p _ => nullLift_zero_pos p) (fun p _ => lorentzMap_nullLift_zero_pos f p)
    (fun p _ => nullLift_eq_smul_vecCons p) (fun p _ => ?_) (fun _ _ => rfl)
    FurtherTheory.kleinPoint_injective.injOn
    (FurtherTheory.kleinPoint_injective.comp hinj).injOn⟩
  obtain ⟨c, hc, e⟩ := exists_nullLift_sphereMap f p
  rw [e, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← nullLift_eq_smul_vecCons]

end Hyperbolic

end
