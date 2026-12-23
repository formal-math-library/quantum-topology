/-
The sign of conditions on one point and a motion.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex

/-!
# Conditions on one point and a motion

The value of a function of a point and of a complex parameter is prescribed, and so is the image of
the point in the complex numbers, which the parameter moves.  The sign of the determinant of these
conditions is that of the function in the point alone, with the parameter which keeps the image.

## Main result

* `FurtherProofs.PropertyP.sign_det_of_unique`: the sign.
-/

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem det_id_add_comp {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (A : U →ₗ[ℝ] W) (B : W →ₗ[ℝ] U) :
    LinearMap.det (LinearMap.id + A ∘ₗ B) = LinearMap.det (LinearMap.id + B ∘ₗ A) := by
  have h1 := detOneAdd_comp (A ∘ₗ B) (LinearMap.id (R := ℝ) (M := W))
  rw [LinearMap.comp_id, LinearMap.id_comp] at h1
  rw [← h1, detOneAdd_comp]

private theorem sign_det_coprod_prod {a : ℂ →ₗ[ℝ] V} {b : V →ₗ[ℝ] V} {ζ : V →ₗ[ℝ] ℂ} {X : ℂ →ₗ[ℝ] V}
    (hζ : ∀ c, ζ (X c) = c) {α : ℂ} (hα : α ≠ 0) :
    SignType.sign (LinearMap.det
        ((b.coprod a).prod ((Algebra.lmul ℝ ℂ α ∘ₗ ζ) ∘ₗ LinearMap.fst ℝ V ℂ))) =
      SignType.sign (LinearMap.det (a ∘ₗ ζ + b ∘ₗ (LinearMap.id - X ∘ₗ ζ))) := by
  set N := (b.coprod a).prod ((Algebra.lmul ℝ ℂ α ∘ₗ ζ) ∘ₗ LinearMap.fst ℝ V ℂ)
  set D := a ∘ₗ ζ + b ∘ₗ (LinearMap.id - X ∘ₗ ζ)
  set Ψ : V × ℂ →ₗ[ℝ] V × ℂ := LinearMap.id + X.prod (-LinearMap.id) ∘ₗ
    (LinearMap.snd ℝ V ℂ - ζ ∘ₗ LinearMap.fst ℝ V ℂ)
  set S : V × ℂ →ₗ[ℝ] V × ℂ := LinearMap.id + (b ∘ₗ X ∘ₗ Algebra.lmul ℝ ℂ α⁻¹).prod 0 ∘ₗ
    LinearMap.snd ℝ V ℂ
  have h1 : N ∘ₗ Ψ = S ∘ₗ D.prodMap (Algebra.lmul ℝ ℂ α) := by
    ext x
    · simp [N, Ψ, S, D]
      abel
    · simp [N, Ψ, S, D, hζ]
    · simp [N, Ψ, S, D, hζ, hα]
    · simp [N, Ψ, S, D, hζ, hα]
  have h2 : LinearMap.det Ψ = 1 := by
    rw [det_id_add_comp]
    have h3 : LinearMap.id + (LinearMap.snd ℝ V ℂ - ζ ∘ₗ LinearMap.fst ℝ V ℂ) ∘ₗ
        X.prod (-LinearMap.id) = (-1 : ℝ) • LinearMap.id := by
      ext
      simp [hζ]
    rw [h3, LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id]
    norm_num
  have h3 : LinearMap.det S = 1 := by
    rw [det_id_add_comp]
    have h3 : LinearMap.id + LinearMap.snd ℝ V ℂ ∘ₗ (b ∘ₗ X ∘ₗ Algebra.lmul ℝ ℂ α⁻¹).prod 0 =
        LinearMap.id := by
      ext
      simp
    rw [h3, LinearMap.det_id]
  have h4 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_comp, h2, h3, one_mul, mul_one, LinearMap.det_prodMap] at h4
  have h5 : LinearMap.det (Algebra.lmul ℝ ℂ α) = Complex.normSq α := Algebra.norm_complex_apply α
  rw [h4, h5, sign_mul, sign_pos (Complex.normSq_pos.2 hα), mul_one]

/-- The sign of the determinant of conditions on one point and a motion. -/
theorem sign_det_of_unique {ι : Type*} [Unique ι] {a : ℂ →ₗ[ℝ] V} {b : V →ₗ[ℝ] V} {ζ : V →ₗ[ℝ] ℂ}
    {X : ℂ →ₗ[ℝ] V} (hζ : ∀ c, ζ (X c) = c) {α : ℂ} (hα : α ≠ 0)
    {T : (ι → V × ℂ) →ₗ[ℝ] ι → V × ℂ} (hT : ∀ v, T v default =
      (a (v default).2 + b (v default).1, α * ζ (v default).1)) :
    SignType.sign (LinearMap.det T) =
      SignType.sign (LinearMap.det (a ∘ₗ ζ + b ∘ₗ (LinearMap.id - X ∘ₗ ζ))) := by
  rw [← sign_det_coprod_prod hζ hα, ← LinearMap.det_conj T (LinearEquiv.funUnique ι ℝ (V × ℂ))]
  congr 2
  refine LinearMap.ext fun p => (hT _).trans ?_
  simp [add_comm]

end FurtherProofs.PropertyP
