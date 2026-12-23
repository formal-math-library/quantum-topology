/-
The Chern form of a spin-c structure evaluated on arbitrary tangent vectors.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.ChernFormClosed

/-!
# The Chern form on arbitrary tangent vectors

For a vector field `u` on a three-manifold with a frame `e`, with direction `n` in the frame,
the two-forms `n^* (area form) / 2π` and `n^* (area form) / 4π` take on tangent vectors `v, w`
at a point where `n` is differentiable the values `n · (dn v × dn w)` divided by `2π` and by
`4π` (`SeibergWitten.detChernForm_apply`, `SeibergWitten.halfChernForm_apply`).  The vectors
need not belong to the frame `e`, so the forms of one frame can be evaluated on another frame.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold FurtherProofs.RationalSurgery.Manifold Module

noncomputable section

namespace FurtherProofs.RationalSurgery.SeibergWitten

open _root_.SeibergWitten
open SeibergWitten.IsHalfChernClass (halfChernForm)

/-- The two-form `∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` of the space of triples is the triple
product: its value at `y` on `b, c` is `y · (b × c)`. -/
theorem solidAngleForm_apply_eq_dotProduct_cross (y b c : Fin 3 → ℝ) :
    solidAngleForm y ![b, c] = y ⬝ᵥ (b ⨯₃ c) := by
  rw [solidAngleForm_apply, cross_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The Chern form on arbitrary tangent vectors.**  At a point where the direction `n` of the
field `u` in the frame `e` is differentiable, the value of the two-form `n^* (area form) / 2π`
on tangent vectors `v, w` is the triple product `n · (dn v × dn w)` divided by `2π`. -/
theorem detChernForm_apply (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {x : M} (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x)
    (v w : TangentSpace I x) :
    detChernForm he u x ![v, w] = (2 * Real.pi)⁻¹ * (direction he u x ⬝ᵥ
      ((mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x v : Fin 3 → ℝ) ⨯₃
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x w : Fin 3 → ℝ))) := by
  set L : E →L[ℝ] (Fin 3 → ℝ) := mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x with hL
  let A : Fin 3 → E →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x
  let B : Fin 3 → E →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x
  have hA : ∀ i z, A i z = L z (i + 1) := fun i z =>
    mfderiv_direction_apply he u hn (i + 1) z
  have hB : ∀ i z, B i z = L z (i + 2) := fun i z =>
    mfderiv_direction_apply he u hn (i + 2) z
  have h1 := solidAngleForm_apply_eq_dotProduct_cross (direction he u x) (L v) (L w)
  rw [solidAngleForm_apply] at h1
  refine (smul_sum_smul_wedgeOneAt_apply (E := E) (2 * Real.pi)⁻¹ (direction he u x) A B
    v w).trans ?_
  refine (congrArg (fun r : ℝ => (2 * Real.pi)⁻¹ * r) ?_).trans
    (congrArg (fun r : ℝ => (2 * Real.pi)⁻¹ * r) h1)
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : A i v = L v (i + 1) := hA i v
  have e2 : B i w = L w (i + 2) := hB i w
  have e3 : A i w = L w (i + 1) := hA i w
  have e4 : B i v = L v (i + 2) := hB i v
  rw [e1, e2, e3, e4]

/-- The same for the two-form `n^* (area form) / 4π`. -/
theorem halfChernForm_apply (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {x : M} (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x)
    (v w : TangentSpace I x) :
    halfChernForm he u x ![v, w] = (4 * Real.pi)⁻¹ * (direction he u x ⬝ᵥ
      ((mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x v : Fin 3 → ℝ) ⨯₃
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x w : Fin 3 → ℝ))) := by
  have h := detChernForm_apply he u hn v w
  have h2 : halfChernForm he u x ![v, w] = (2 : ℝ)⁻¹ * detChernForm he u x ![v, w] := rfl
  rw [h2, h]
  ring

end FurtherProofs.RationalSurgery.SeibergWitten
