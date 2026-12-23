import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.Examples.RotationLifts

/-!
# The lift of the full turn

The full turn lifts to half the angle about the last axis, so around it a lift changes its sign,
whatever the rotation it starts from.

## Main results

* `HigherFusion.RotationLift.shift_fullTurn`: around the full turn the sign changes.
* `HigherFusion.RotationLift.shift_turned`: so it does around the turn of any frame.
-/

open Metric HigherBord Manifold3
open scoped Quaternion Matrix

noncomputable section

namespace HigherFusion.RotationLift

/-- The quaternion of half the turn about the last axis. -/
@[simps] def halfTurn (φ : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos φ, 0, 0, Real.sin φ⟩

/-- It is the combination of `1` and `k` with the cosine and the sine. -/
theorem halfTurn_eq (φ : ℝ) :
    halfTurn φ = Real.cos φ • (1 : ℍ[ℝ]) + Real.sin φ • halfTurn (Real.pi / 2) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

/-- Conjugation by it turns by twice the angle about the last axis. -/
theorem halfTurn_conj (φ : ℝ) (v : Fin 3 → ℝ) :
    halfTurn φ * imaginary v * star (halfTurn φ) = imaginary (axisMatrix (2 * φ) *ᵥ v) := by
  have hq := Real.sin_sq_add_cos_sq φ
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [axisMatrix, Real.cos_two_mul', Real.sin_two_mul, dotProduct,
      Fin.sum_univ_three] <;> grind

/-- A lift of the full turn along the edge: half the angle, about the last axis. -/
theorem shift_fullTurn :
    shift (fun _ : Fin 1 => (1 : Fin 2)) turnRotations =
      shift (fun _ : Fin 1 => (0 : Fin 2)) turnRotations + 1 := by
  let R : C(ExtSimplex 1, Matrix.rotationGroup 3) := turnRotations
  let f : ExtSimplex 1 → ℝ := fun s => turnAngle s / 2
  let c : C(ExtSimplex 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun s => ⟨halfTurn (f s), mem_sphere_zero_iff_norm.2
      (InstantonFloer.norm_eq_one_of_coordinates _ (by simp))⟩, by
      refine Continuous.subtype_mk ?_ _
      have := continuous_turnAngle
      exact Continuous.congr (by fun_prop) fun s => (halfTurn_eq (f s)).symm⟩
  have hc : ∀ s, Lifts (c s) (R s) := fun s v => by
    refine (halfTurn_conj (f s) v).trans ?_
    rw [show 2 * f s = turnAngle s by simp [f]; ring]
    rfl
  have hv : ∀ v : Fin 2, ExtSimplex.map (fun _ : Fin 1 => v) (ExtSimplex.vertex 0) =
      ExtSimplex.vertex v := fun v => ExtSimplex.map_vertex _ _
  have hR : ∀ v : Fin 2, carry (fun _ : Fin 1 => v) R = 1 := fun v => by
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨h₁, h₂⟩ := turnAngle_vertex v
    change axisRotation (turnAngle (ExtSimplex.map _ s)) = 1
    rw [extSimplex_zero_subsingleton s (ExtSimplex.vertex 0), hv]
    refine Subtype.ext (Subtype.ext ?_)
    change axisMatrix _ = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisMatrix, h₁, h₂]
  have hflip : c (ExtSimplex.vertex 1) = -c (ExtSimplex.vertex 0) := by
    refine Subtype.ext ?_
    change halfTurn (f _) = -halfTurn (f _)
    have h₀ : f (ExtSimplex.vertex 0) = 0 := by simp [f, turnAngle, ExtSimplex.vertex]
    have h₁ : f (ExtSimplex.vertex 1) = -Real.pi := by simp [f, turnAngle, ExtSimplex.vertex]; ring
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [h₀, h₁]
  have hsign : ∀ v : Fin 2, shift (fun _ : Fin 1 => v) R = sign (c (ExtSimplex.vertex 0))
      (lift R (ExtSimplex.vertex 0)) + sign (c (ExtSimplex.vertex v))
        (lift (1 : C(ExtSimplex 0, Matrix.rotationGroup 3)) (ExtSimplex.vertex 0)) := fun v => by
    rw [shift, hR v, hv v, sign_eq_of_lifts c (lift R) hc (lift_spec R) _ (ExtSimplex.vertex v)]
    have h1 : R (ExtSimplex.vertex v) = (1 : C(ExtSimplex 0, Matrix.rotationGroup 3))
        (ExtSimplex.vertex 0) := by
      rw [← hv v]
      exact ContinuousMap.congr_fun (hR v) _
    have hcv := hc (ExtSimplex.vertex v)
    have e := sign_add (hcv.eq_or_eq_neg (lift_spec R _))
      (hcv.eq_or_eq_neg (h1 ▸ lift_spec (1 : C(ExtSimplex 0, _)) (ExtSimplex.vertex 0)))
    rw [e]
    generalize sign (c (ExtSimplex.vertex v)) (lift R (ExtSimplex.vertex v)) = x
    generalize sign (lift R (ExtSimplex.vertex v)) (lift (1 : C(ExtSimplex 0, _)) _) = y
    revert x y
    decide
  have h0 : Lifts (c (ExtSimplex.vertex 0)) 1 := by
    have := hc (ExtSimplex.vertex 0)
    rwa [← hv 0, show R (ExtSimplex.map _ (ExtSimplex.vertex 0)) = 1 from
      ContinuousMap.congr_fun (hR 0) _, hv 0] at this
  have hlast := h0.eq_or_eq_neg
    (lift_spec (1 : C(ExtSimplex 0, Matrix.rotationGroup 3)) (ExtSimplex.vertex 0))
  rw [hsign 1, hsign 0, hflip, add_assoc]
  congr 1
  have hn := neg_ne (c (ExtSimplex.vertex 0))
  rcases hlast with e | e <;> simp [sign, e, hn, hn.symm, CharTwo.add_self_eq_zero]

/-- Around the full turn of any frame the sign changes. -/
theorem shift_turned (p : Fin 2 → Fin 1) (h : C(ExtSimplex 0, Matrix.rotationGroup 3)) :
    shift (fun _ : Fin 1 => (1 : Fin 2)) (carry p h * turnRotations) =
      shift (fun _ : Fin 1 => (0 : Fin 2)) (carry p h * turnRotations) + 1 := by
  have hR : ∀ v : Fin 2, carry (fun _ : Fin 1 => v) turnRotations = 1 := fun v => by
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨h₁, h₂⟩ := turnAngle_vertex v
    change axisRotation (turnAngle (ExtSimplex.map _ s)) = 1
    rw [extSimplex_zero_subsingleton s (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
    refine Subtype.ext (Subtype.ext ?_)
    change axisMatrix _ = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisMatrix, h₁, h₂]
  have key : ∀ v : Fin 2, ∃ c, ∀ g : C(ExtSimplex 0, Matrix.rotationGroup 3),
      shift (fun _ : Fin 1 => v) (carry p g * turnRotations) = turn p turnRotations g + c := by
    intro v
    obtain ⟨c₁, h₁⟩ := exists_turn_comp p (fun _ : Fin 1 => v) turnRotations 1
    obtain ⟨c₂, h₂⟩ := exists_turn_one (n := 1) (fun _ : Fin 1 => v)
    obtain ⟨c₃, h₃⟩ := exists_turn_one (n := 0) (id : Fin 1 → Fin 1)
    refine ⟨c₁ + c₂ + c₃, fun g => ?_⟩
    have e := h₁ g
    rw [show p ∘ (fun _ : Fin 1 => v) = id from funext fun _ => Subsingleton.elim _ _, hR, mul_one,
      h₂, h₃] at e
    have e₀ : shift (id : Fin 1 → Fin 1) g = 0 := by
      have := shift_comp id id g
      rw [show carry id g = g from
        ContinuousMap.ext fun s => congrArg g (ExtSimplex.map_id s)] at this
      exact left_eq_add.1 this
    rw [e₀, zero_add] at e
    generalize shift (fun _ : Fin 1 => v) (carry p g * turnRotations) = a at e ⊢
    generalize turn p turnRotations g = b at e ⊢
    clear h₁ h₂ h₃ e₀
    revert e a b c₁ c₂ c₃
    decide
  obtain ⟨c, hc⟩ := key 0
  obtain ⟨d, hd⟩ := key 1
  have h₁ : d = c + 1 := by
    have e := shift_fullTurn
    rw [show turnRotations = carry p 1 * turnRotations from (one_mul _).symm, hc, hd,
      add_assoc] at e
    exact add_left_cancel e
  rw [hc, hd, h₁, add_assoc]

end HigherFusion.RotationLift

end
