/-
Angular coordinates on the ends of 3-manifolds with torus ends.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Published3.Manifold3.GluedField

/-!
# Angular coordinates on torus ends

The ends of a 3-manifold with torus ends have the two angles of the torus and the height as local
coordinates.  In these the direction along the end and that of the first circle are constant.

## Main results

* `Published3.TorusEndedManifold.endDirection_angular`,
  `Published3.TorusEndedManifold.circleDirection_angular`: the two directions.
* `Published3.TorusEndedManifold.smul_endDirection_add_eq_zero`: they are linearly independent.
-/

open Manifold
open scoped ContDiff

namespace Published3

universe u v

namespace TorusEndedManifold

variable {ι : Type v} (M : TorusEndedManifold.{u} ι) (i : ι)

/-- An end in the two angles of the torus and the height. -/
noncomputable def angular (y : (ℝ × ℝ) × ℝ) : M.carrier :=
  M.torusEnd i ((Circle.exp y.1.1, Circle.exp y.1.2), y.2)

theorem exists_angular (p : (Circle × Circle) × ℝ) :
    ∃ y : (ℝ × ℝ) × ℝ, ((Circle.exp y.1.1, Circle.exp y.1.2), y.2) = p := by
  obtain ⟨⟨x, z⟩, t⟩ := p
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  obtain ⟨b, rfl⟩ := Circle.exp_surjective z
  exact ⟨((a, b), t), rfl⟩

theorem isLocalDiffeomorph_angular :
    IsLocalDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (M.angular i) := by
  have h : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (M.angular i) :=
    fun y => ((isLocalDiffeomorph_circleExp.prodMap isLocalDiffeomorph_circleExp).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph y).comp _ _
        (M.isLocalDiffeomorph_torusEnd i _)
  simp only [← modelWithCornersSelf_prod] at h
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
  exact h

theorem hasMFDerivAt_angular (y : (ℝ × ℝ) × ℝ) :
    HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) y
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) y) :=
  ((M.isLocalDiffeomorph_angular i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt

theorem endDirection_angular (y : (ℝ × ℝ) × ℝ) :
    M.endDirection i ((Circle.exp y.1.1, Circle.exp y.1.2), y.2) =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) y (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
  have h : HasFDerivAt (fun t : ℝ => (y.1, t)) (.inr ℝ (ℝ × ℝ) ℝ) y.2 :=
    hasFDerivAt_prodMk_right y.1 y.2
  have h1 := (M.hasMFDerivAt_angular i y).comp y.2 h.hasMFDerivAt
  exact congrArg (fun L => L (1 : ℝ)) h1.mfderiv

theorem circleDirection_angular (y : (ℝ × ℝ) × ℝ) :
    M.circleDirection i ((Circle.exp y.1.1, Circle.exp y.1.2), y.2) =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) y (((1, 0), 0) : (ℝ × ℝ) × ℝ) := by
  have h0 : HasFDerivAt (fun r : ℝ => r + y.1.1) (.id ℝ ℝ) 0 := (hasFDerivAt_id 0).add_const _
  have h := (h0.prodMk (hasFDerivAt_const y.1.2 0)).prodMk (hasFDerivAt_const y.2 0)
  have h1 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) ((0 + y.1.1, y.1.2), y.2)
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) y) := by
    rw [zero_add]
    exact M.hasMFDerivAt_angular i y
  have h2 := HasMFDerivAt.comp (0 : ℝ) h1 h.hasMFDerivAt
  have h3 : M.angular i ∘ (fun r : ℝ => ((r + y.1.1, y.1.2), y.2)) = fun r =>
      M.torusEnd i ((Circle.exp r * Circle.exp y.1.1, Circle.exp y.1.2), y.2) :=
    funext fun r => by simp [angular, Circle.exp_add]
  rw [h3] at h2
  exact congrArg (fun L => L (1 : ℝ)) h2.mfderiv

/-- The direction along the end and that of the circle are linearly independent. -/
theorem smul_endDirection_add_eq_zero {i : ι} {p : (Circle × Circle) × ℝ} {a b : ℝ}
    (h : a • M.endDirection i p + b • M.circleDirection i p = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨y, rfl⟩ := exists_angular p
  rw [M.endDirection_angular, M.circleDirection_angular] at h
  have key (L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hL : Function.Injective L)
      (h : a • L ((0, 0), 1) + b • L ((1, 0), 0) = 0) : a = 0 ∧ b = 0 := by
    rw [← map_smul, ← map_smul, ← map_add] at h
    simpa [and_comm] using hL (h.trans (map_zero L).symm)
  exact key _ ((M.isLocalDiffeomorph_angular i y).mfderivToContinuousLinearEquiv
    (by simp)).injective h

end TorusEndedManifold

end Published3
