/-
The pants of `SL₂` are tame.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsPairMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsTangent

/-!
# Tameness of the pants

A tangent vector killing the comoments of `ℂ² ⊗ ℂ² ⊗ ℂ²` is a combination of tangents of conics
in the fibre of the moment map, so it kills the functions vanishing on the fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.isTame_pants`: the pants are tame.
-/

noncomputable section

open MvPolynomial Matrix

namespace GarsideBaxter.MooreTachikawa

/-- The coordinates of the point with the given slices along the last index. -/
def slicesToPoint : (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] (Fin 3 → Fin 2) → ℂ where
  toFun m u := m (u 2) (u 0) (u 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The moment matrices of the coordinates along the last index, by the index. -/
theorem pants_comoment_eq_tangentValue (r : Fin 3) (ξ : _root_.SlTwo.Lie) :
    ((pants.action r).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
      tangentValue (![sliceMoment₁ lastSlices, sliceMoment₂ lastSlices,
        Matrix.of fun a b ↦ detPolar (lastSlices a) (lastSlices b)] r) ξ := by
  obtain ⟨h₀, h₁, h₂, -⟩ := pants_comoment_slices ξ
  fin_cases r
  exacts [h₀, h₁, h₂]

/-- The pants are tame. -/
theorem isTame_pants : IsTame pants := by
  intro χ v hv hcom f hf
  let P : Fin 3 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 → Fin 2) ℂ) :=
    ![sliceMoment₁ lastSlices, sliceMoment₂ lastSlices,
      Matrix.of fun a b ↦ detPolar (lastSlices a) (lastSlices b)]
  let χ' : MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] ℂ := χ
  let v' : MvPolynomial (Fin 3 → Fin 2) ℂ →ₗ[ℂ] ℂ := v
  have hv' : IsTangentAt χ' v' := hv
  let x : (Fin 3 → Fin 2) → ℂ := fun u ↦ χ' (X u)
  have hχ : χ' = aeval x := MvPolynomial.aeval_unique χ'
  let m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ Matrix.of fun i j ↦ x ![i, j, a]
  let n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ Matrix.of fun i j ↦ v' (X ![i, j, a])
  have hm : slicesToPoint m = x := funext fun u ↦ congrArg x (vecCons_three_eta u)
  have hn : slicesToPoint n = fun u ↦ v' (X u) :=
    funext fun u ↦ congrArg (fun w ↦ v' (X w)) (vecCons_three_eta u)
  have hP : ∀ (z : (Fin 3 → Fin 2) → ℂ) r, (P r).map (eval z) =
      sliceMoments (fun a ↦ Matrix.of fun i j ↦ z ![i, j, a]) r := fun z r ↦ by
    ext i j
    fin_cases r <;> simp [P, sliceMoments, sliceMoment₁, sliceMoment₂, sliceGram, detPolar,
      lastSlices, planeForm, mul_apply]
  have hsymm : ∀ r, (P r)ᵀ = P r := fun r ↦ by
    fin_cases r
    · exact sliceMoment₁_transpose _
    · exact sliceMoment₂_transpose _
    · ext i j
      simp [P, detPolar, mul_comm]
      ring1
  have hadd : sliceMoments (m + n) = sliceMoments m + sliceMoments n := funext fun r ↦ by
    have h0 : (P r).map v' = 0 := eq_zero_of_tangentValue
      (Matrix.transpose_map.symm.trans (congrArg (fun S ↦ S.map v') (hsymm r))) fun ξ ↦ by
        rw [← map_tangentValue]
        exact (congrArg v' (pants_comoment_eq_tangentValue r ξ).symm).trans (hcom r ξ)
    ext i j
    have h := congrFun (congrFun h0 i) j
    fin_cases r <;> simp [P, hv' _ _, sliceMoment₁, sliceMoment₂, detPolar, lastSlices,
      planeForm, mul_apply] at h <;>
      simp [sliceMoments, sliceMoment₁, sliceMoment₂, sliceGram, detPolar, planeForm,
        mul_apply, m, n, x] <;> linear_combination h
  let f' : MvPolynomial (Fin 3 → Fin 2) ℂ := f
  let T : Submodule ℂ (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := LinearMap.ker
    (∑ u, eval x (pderiv u f') •
      (LinearMap.proj u ∘ₗ slicesToPoint))
  have hmem : n ∈ T := mem_of_sliceMoments_add (m := m) (fun n' hn' ⟨τ, hτ⟩ ↦ by
    rw [LinearMap.mem_ker]
    refine Eq.trans (by simp [mul_comm]) (sum_mul_pderiv_eq_zero_of_conic (x := x) (f := f')
      (y := slicesToPoint n') (τ := -τ) fun c s hc ↦ ?_)
    refine hf (aeval (c • x + s • slicesToPoint n') : MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] ℂ)
      fun r ξ ↦ ?_
    rw [pants_comoment_eq_tangentValue r ξ]
    have hz : ∀ z : (Fin 3 → Fin 2) → ℂ, (aeval z : _ →ₐ[ℂ] ℂ) (tangentValue (P r) ξ) =
        tangentValue (sliceMoments (fun a ↦ Matrix.of fun i j ↦ z ![i, j, a]) r) ξ := fun z ↦ by
      rw [← hP]
      exact map_tangentValue (aeval z).toLinearMap (P r) ξ
    refine (hz _).trans ?_
    refine Eq.trans ?_
      ((congrArg (fun F : _ →ₐ[ℂ] ℂ ↦ F (tangentValue (P r) ξ)) hχ).trans (hz x)).symm
    congr 1
    rw [← hm, ← map_smul, ← map_smul, ← map_add,
      show (fun a ↦ Matrix.of fun i j ↦ slicesToPoint (c • m + s • n') ![i, j, a]) =
        c • m + s • n' from rfl,
      sliceMoments_smul_add, hn', add_sub_cancel_left, sub_self, smul_zero, add_zero, hτ,
      smul_smul, ← add_smul, show c ^ 2 + s ^ 2 * τ = 1 by linear_combination hc, one_smul]
    rfl) hadd
  show v' f' = 0
  rw [hv'.eq_sum_mul_pderiv]
  refine Eq.trans ?_ (LinearMap.mem_ker.mp hmem)
  simp [hn, hχ, mul_comm]

end GarsideBaxter.MooreTachikawa
