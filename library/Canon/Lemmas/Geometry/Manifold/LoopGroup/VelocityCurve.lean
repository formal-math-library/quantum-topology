import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction

/-!
# The velocity of curves of loops

The velocity of a curve of loops through the unit is, at every point of the circle, the velocity of
the curve of values there, so it does not depend on the charts of the loop group.  The constant
loops have constant velocities and conjugation acts on velocities by the adjoint action pointwise.

## Main results

* `LieGroup.SobolevLoop.vals_velocity_curve`: velocities of curves.
* `LieGroup.SobolevLoop.exists_constLoop_velocity`: constant loops.
* `LieGroup.SobolevLoop.vals_velocity_conj`: conjugation.
-/

open Function SobolevCircle Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup.SobolevLoop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- **The velocity of a curve of loops through the unit** consists of the velocities of the curves
of values. -/
theorem vals_velocity_curve {γ : ℝ → SobolevLoop E G s}
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) γ 0) (h0 : γ 0 = 1)
    (x : AddCircle (1 : ℝ)) :
    Vec.vals hs.out (velocity (E := E) (G := G)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) γ 0 (1 : ℝ))) x =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t => γ t x) 0 (1 : ℝ) := by
  refine (existsUnique_velocity.choose_spec.1 _ x).trans ?_
  exact (mfderiv_comp_apply_of_eq 0
    ((contMDiff_evalHom (E := E) (G := G) (s := s) x 1).mdifferentiableAt (by simp)) hγ h0
    (1 : ℝ)).symm

/-- **Constant loops have constant velocities.** -/
theorem exists_constLoop_velocity :
    ∃ c : G →* SobolevLoop E G s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) ∞ c ∧
      (∀ k x, c k x = k) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (1 : G),
        velocity (E := E) (G := G) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) c 1 v) =
          Vec.const (1 : ℝ) (show E from v) := by
  obtain ⟨c, hc, hk⟩ := exists_constLoop (E := E) (G := G) (s := s)
  refine ⟨c, hc, hk, fun v => Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_⟩
  refine (existsUnique_velocity.choose_spec.1 _ x).trans ?_
  refine (mfderiv_comp_apply_of_eq 1
    ((contMDiff_evalHom (E := E) (G := G) (s := s) x 1).mdifferentiableAt (by simp))
    ((hc 1).mdifferentiableAt (by simp)) (map_one c) v).symm.trans ?_
  rw [show evalHom (E := E) (G := G) (s := s) x ∘ c = id from funext fun k => hk k x, mfderiv_id]
  exact (Vec.vals_const (T := (1 : ℝ)) hs.out (show E from v) x).symm

/-- **Conjugation acts on velocities** by the adjoint action at each point. -/
theorem vals_velocity_conj (γ : SobolevLoop E G s)
    (X : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) (x : AddCircle (1 : ℝ)) :
    Vec.vals hs.out (velocity (E := E) (G := G) (mfderiv 𝓘(ℝ, LoopAlgebra E s)
        𝓘(ℝ, LoopAlgebra E s) (fun u : SobolevLoop E G s => γ * u * γ⁻¹) 1 X)) x =
      adjointMap E (γ x) (Vec.vals hs.out (velocity (E := E) (G := G) X) x) := by
  have hev := (contMDiff_evalHom (E := E) (G := G) (s := s) x 1).mdifferentiableAt (n := ∞)
    (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s)
      (fun u : SobolevLoop E G s => γ * u * γ⁻¹) 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, LoopAlgebra E s)) (n := ∞) (a := γ⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, LoopAlgebra E s)) (n := ∞) (a := γ)) 1).mdifferentiableAt
        (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => γ x * a * (γ x)⁻¹) 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := (γ x)⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := γ x)) 1).mdifferentiableAt (by simp)
  refine (existsUnique_velocity.choose_spec.1 _ x).trans ?_
  refine (mfderiv_comp_apply_of_eq 1 hev hc (by simp) X).symm.trans ?_
  rw [show evalHom (E := E) (G := G) (s := s) x ∘ (fun u : SobolevLoop E G s => γ * u * γ⁻¹) =
    (fun a : G => γ x * a * (γ x)⁻¹) ∘ evalHom (E := E) (G := G) (s := s) x from
      funext fun u => by simp]
  refine (mfderiv_comp_apply_of_eq 1 hG hev (map_one _) X).trans ?_
  exact congrArg (adjointMap E (γ x)) (existsUnique_velocity.choose_spec.1 X x).symm

end LieGroup.SobolevLoop

end
