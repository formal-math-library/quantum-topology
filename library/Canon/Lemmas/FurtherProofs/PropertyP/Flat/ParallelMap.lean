/-
Parallel linear maps of the coefficients commute with the deformation operators.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitConnection

/-!
# Parallel maps between two connections

Linear maps `T x` of the quaternions are parallel for two connections `A` and `A'` if the covariant
derivative of `T v` for `A'` is the image of that of `v` for `A`.  On the coefficients of forms they
then carry the deformation operator of `A` to that of `A'`.

## Main result

* `FurtherProofs.PropertyP.deformationAt_mapForm`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {A A' : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace}
  {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {x : M}

/-- Parallel maps commute with the covariant derivatives of forms. -/
theorem formCovDeriv_mapForm (hT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T x) {k : Fin 4}
    (h : ∀ v, frameDeriv e k (fun y => T y v) x = T x ⁅A k x, v⁆ - ⁅A' k x, T x v⁆)
    (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) :
    formCovDeriv e A' (fun y => mapForm (T y) (w y)) k x =
      mapForm (T x) (formCovDeriv e A w k x) := by
  obtain ⟨L, hL⟩ : ∃ L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] FormSpace →L[ℝ] FormSpace,
      ∀ T, L T = mapForm T := ⟨isBoundedLinearMap_mapForm.toContinuousLinearMap, fun _ => rfl⟩
  have h1 := frameDeriv_fun_bilin e k L hT hw
  simp only [hL] at h1
  have h2 : ∀ v, frameDeriv e k T x v = T x ⁅A k x, v⁆ - ⁅A' k x, T x v⁆ := fun v =>
    (frameDeriv_clm_apply e k (ContinuousLinearMap.apply ℝ ℍ[ℝ] v) hT).symm.trans (h v)
  rw [formCovDeriv, formCovDeriv, h1, map_add, add_right_comm, add_comm]
  refine congrArg (mapForm (T x) (frameDeriv e k w x) + ·) ?_
  ext i : 1
  simp [h2, Ring.lie_def]

variable [IsManifold I ∞ M]

/-- The deformation operator in terms of the covariant derivatives. -/
theorem deformationAt_eq_sum (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (w : M → FormSpace) (x : M) : deformationAt he A w x =
      ∑ k, deformationSymbol k (formCovDeriv e A w k x) + deformationPotential he 0 x (w x) := by
  rw [deformationAt, deformationPotential_eq, _root_.add_apply, formBracket_eq_sum]
  simp only [formCovDeriv, map_add, Finset.sum_add_distrib]
  abel

/-- **Parallel maps carry deformation operators to each other.** -/
theorem deformationAt_mapForm (he : IsLocalFrameOn I E ∞ e univ)
    (hT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T x)
    (h : ∀ k v, frameDeriv e k (fun y => T y v) x = T x ⁅A k x, v⁆ - ⁅A' k x, T x v⁆)
    (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) :
    deformationAt he A' (fun y => mapForm (T y) (w y)) x =
      mapForm (T x) (deformationAt he A w x) := by
  simp only [deformationAt_eq_sum, formCovDeriv_mapForm hT (h _) hw, map_add, map_sum,
    deformationSymbol_mapForm, deformationPotential_zero_mapForm he]

end FurtherProofs.PropertyP
