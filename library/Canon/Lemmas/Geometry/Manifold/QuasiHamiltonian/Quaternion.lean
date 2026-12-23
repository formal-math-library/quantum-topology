/-
The trace form of the quaternion units and the area form of the plane.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The trace form of the quaternion units and the area form of the plane

* `LieGroup.exists_orthogonalStructure_re_mul`: `Re (X Y)` is an invariant form on the Lie
  algebra of `ℍˣ`.
* `LieGroup.planeArea`: the alternating form `dx ∧ dy` on `ℝ × ℝ`.
* `LieGroup.threeForm_plane_eq_zero`: the plane has no three-form but zero.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace LieGroup

/-- The adjoint action of the units of a normed algebra is conjugation. -/
theorem adjointRep_units_eq {R : Type} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    (P : Rˣ) (X : R) :
    @id R (adjointRep 𝓘(ℝ, R) P X) = (P : R) * X * ((P⁻¹ : Rˣ) : R) := by
  exact Units.mfderiv_mul_mul_apply (𝕜 := ℝ) P P⁻¹ 1 X

/-- `Re (X Y)` is an invariant inner product of signature `(1, 3)` on the Lie algebra of `ℍˣ`. -/
theorem exists_orthogonalStructure_re_mul :
    ∃ m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ, ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re := by
  have hc : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
    simp only [Quaternion.re_mul]; ring
  have key : ∀ x : ℍ[ℝ], (∀ y : ℍ[ℝ], (x * y).re = 0) → x = 0 := fun x h => by
    have hx := h (star x)
    rw [Quaternion.self_mul_star, Quaternion.re_coe] at hx
    exact Quaternion.normSq_eq_zero.1 hx
  refine ⟨{
    form := (LinearMap.mul ℝ ℍ[ℝ]).compr₂ (QuaternionAlgebra.reₗ _ _ _)
    nondegenerate := ⟨fun x h => key x h, fun y h => key y fun x => (hc y x).trans (h x)⟩
    isSymm := ⟨fun x y => hc x y⟩
    adjoint_invariant := fun P X Y => ?_ }, fun _ _ => rfl⟩
  have e : ∀ X Y : ℍ[ℝ],
      ((P : ℍ[ℝ]) * X * ↑P⁻¹ * (P * Y * ↑P⁻¹)).re = (X * Y).re := fun X Y => by
    have h : (P : ℍ[ℝ]) * X * ↑P⁻¹ * (P * Y * ↑P⁻¹) = P * (X * Y) * ↑P⁻¹ := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [h, hc, ← mul_assoc, Units.inv_mul, one_mul]
  exact (congrArg₂ (fun a b : ℍ[ℝ] => (a * b).re) (adjointRep_units_eq P X)
    (adjointRep_units_eq P Y)).trans (e X Y)

/-- The area form `dx ∧ dy` of the plane. -/
def planeArea : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℝ).compContinuousLinearMap
    ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]).alternatization

/-- The area form takes the value of the determinant of two vectors. -/
theorem planeArea_apply (v w : ℝ × ℝ) : planeArea ![v, w] = v.1 * w.2 - w.1 * v.2 := by
  unfold planeArea
  rw [ContinuousMultilinearMap.alternatization_apply_apply,
    show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp [Fin.foldr_succ, Units.smul_def]
  ring

/-- A vector annihilated by the area form is zero. -/
theorem planeArea_kernel (v : ℝ × ℝ) (h : ∀ w, planeArea ![v, w] = 0) : v = 0 := by
  have h1 := h (0, 1)
  have h2 := h (1, 0)
  rw [planeArea_apply] at h1 h2
  simp at h1 h2
  exact Prod.ext h1 h2

/-- An alternating form of degree three on the plane is zero. -/
theorem threeForm_plane_eq_zero (η : (ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ) : η = 0 := by
  ext v
  refine η.toAlternatingMap.map_linearDependent v fun hv => ?_
  simpa using hv.fintype_card_le_finrank

end LieGroup
