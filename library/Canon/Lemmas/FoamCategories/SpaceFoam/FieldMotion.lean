/-
Colourings of the plane seen through a motion.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Decorated

/-!
# Colourings of the plane seen through a motion

A motion of the plane keeps the sign of the Jacobian determinant of two functions, and so the order
of the regions and curves around a common zero.

## Main results

* `FoamCat.SpaceFoam.IsColourField.comp`: a colouring of the plane about a foam is seen through a
  motion of the plane.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {K : Type*} {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {ν : ℂ → ℂ}
  {d e : ℂ → ℕ → K} {h : ℂ → K} {φ : ℂ ≃ₜ ℂ}

theorem jac_comp (hφ : IsPlaneMotion φ) {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : ℂ) : jac (fun z => f (φ z)) (fun z => g (φ z)) q =
      (fderiv ℝ φ q).det * jac f g (φ q) := by
  rw [jac, jac, dx, dt, dx, dt, dx, dt, dx, dt, fderiv_comp_motion hφ hf, fderiv_comp_motion hφ hg,
    ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [ContinuousLinearMap.comp_apply, apply_eq_re_im _ (fderiv ℝ φ q _),
    LinearMap.toMatrix_apply, Complex.coe_basisOneI, ContinuousLinearMap.coe_coe,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The colours around a common zero are seen through a motion. -/
theorem IsAround.comp (hφ : IsPlaneMotion φ) {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {q : ℂ} {d e : ℕ → K} (hh : IsAround f g (φ q) h d e) :
    IsAround (fun z => f (φ z)) (fun z => g (φ z)) q (fun z => h (φ z)) d e := by
  have h₁ : SignType.sign (jac (fun z => f (φ z)) (fun z => g (φ z)) q) =
      SignType.sign (jac f g (φ q)) := by
    rw [jac_comp hφ hf hg, sign_mul, sign_pos (hφ.isOrientedDiffeo.det_pos q), one_mul]
  constructor <;> rw [h₁]
  exacts [fun m hm => (φ.continuous.tendsto q).eventually (hh.gap m hm),
    fun m hm => (φ.continuous.tendsto q).eventually (hh.leg m hm)]

/-- A colouring of the plane about a foam is seen through a motion. -/
theorem IsColourField.comp (hφ : IsPlaneMotion φ) (hF : F.IsLeftDirected κ N)
    (hh : F.IsColourField ν d e h) :
    (F.comp φ).IsColourField (fun q => ν (φ q)) d e fun q => h (φ q) := by
  have hdot : ∀ i q, (F.comp φ).dot i = q ↔ F.dot i = φ q := fun i q => φ.symm_apply_eq
  refine ⟨fun q hq => ?_, fun i j q hij hi hj => (hh.isAround i j (φ q) hij hi hj).comp hφ
    (hF.smooth i) (hF.smooth j), fun i => ?_⟩
  · have hS : ∀ q, q ∈ (F.comp φ).trace ↔ φ q ∈ F.trace := fun q =>
      or_congr .rfl (exists_congr fun i => hdot i q)
    simp only [hS]
    refine (φ.continuous.tendsto q).eventually (hh.isField (φ q) fun h => hq ?_)
    exact h.imp (Exists.imp fun i => (hdot i q).2) id
  · have h₁ : φ ((F.comp φ).dot i) = F.dot i := φ.apply_symm_apply _
    have h₂ : Tendsto φ (𝓝[≠] (F.comp φ).dot i) (𝓝[≠] F.dot i) := by
      rw [← h₁]
      exact φ.continuous.continuousWithinAt.tendsto_nhdsWithin fun q hq h => hq (φ.injective h)
    simp only [h₁]
    exact h₂.eventually (hh.dot i)

end FoamCat.SpaceFoam
