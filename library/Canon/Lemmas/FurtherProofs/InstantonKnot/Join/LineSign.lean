/-
Two lines which turn in the same sense about a curve.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Mathlib.Analysis.Complex.Basic

/-!
# Lines which turn in the same sense

Two oriented three-dimensional spaces are identified with `V × ℝ`.  On each of them a
complex-valued function is given which does not depend on the second component.  If the functions
and the directions of the second components give the orientations, the functions have the same sign
on `V`.

## Main results

* `FurtherProofs.InstantonKnot.exists_im_mul_im_pos`: the signs agree.
-/

open Module Manifold Manifold3
open scoped ComplexConjugate

namespace FurtherProofs.InstantonKnot

/-- A triangular map which preserves the orientation of `ℝ × ℂ` preserves that of `ℂ`. -/
theorem im_conj_mul_pos {M : (ℝ × ℂ) ≃ₗ[ℝ] ℝ × ℂ} {r : ℝ} (hr : 0 < r) (h : M (1, 0) = (r, 0))
    (hM : 0 < LinearMap.det (M : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) :
    0 < (conj (M (0, 1)).2 * (M (0, Complex.I)).2).im := by
  rw [← LinearMap.det_toMatrix realComplexBasis, Matrix.det_fin_three] at hM
  simp only [LinearMap.toMatrix_apply, realComplexBasis_zero, realComplexBasis_one,
    realComplexBasis_two, LinearEquiv.coe_coe, h, realComplexBasis_repr_zero,
    realComplexBasis_repr_one, realComplexBasis_repr_two, Complex.zero_re, Complex.zero_im] at hM
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  refine pos_of_mul_pos_right (a := r) ?_ hr.le
  linarith

variable {V E₀ E₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- Cancellation of orientations. -/
theorem reindex_map_trans_symm {A : V ≃ₗ[ℝ] E₀} {B : E₁ ≃ₗ[ℝ] E₀}
    {w : Orientation ℝ V (Fin (finrank ℝ V))} {w' : Orientation ℝ E₁ (Fin (finrank ℝ E₁))}
    (h : (w.map _ A).reindex ℝ E₀ (finCongr A.finrank_eq) =
      (w'.map _ B).reindex ℝ E₀ (finCongr B.finrank_eq)) :
    (w.map _ (A.trans B.symm)).reindex ℝ E₁ (finCongr (A.trans B.symm).finrank_eq) = w' := by
  have h1 := Orientation.PreservesAt.reindex_map_trans (A.trans B.symm) B
    (A.trans B.symm).finrank_eq B.finrank_eq A.finrank_eq w
  rw [show (A.trans B.symm).trans B = A by ext v; simp] at h1
  exact (Orientation.map _ B).injective
    ((Orientation.reindex ℝ _ (finCongr B.finrank_eq)).injective (h1.symm.trans h))

/-- The functions `f₀` and `f₁` have the same sign on `V`. -/
theorem exists_im_mul_im_pos {O : Orientation ℝ (V × ℝ) (Fin (finrank ℝ (V × ℝ)))}
    {o₀ : Orientation ℝ E₀ (Fin (finrank ℝ E₀))} {o₁ : Orientation ℝ E₁ (Fin (finrank ℝ E₁))}
    {A₀ : ℝ × ℂ →L[ℝ] E₀} {A₁ : ℝ × ℂ →L[ℝ] E₁} {B₀ : V × ℝ →L[ℝ] E₀} {B₁ : V × ℝ →L[ℝ] E₁}
    (hA₀ : CarriesOrientation stdOrientationRealComplex o₀ A₀)
    (hA₁ : CarriesOrientation stdOrientationRealComplex o₁ A₁)
    (hB₀ : CarriesOrientation O o₀ B₀) (hB₁ : CarriesOrientation O o₁ B₁) {a₀ a₁ : ℝ}
    (h₀ : A₀ (1, 0) = B₀ (0, a₀)) (h₁ : A₁ (1, 0) = B₁ (0, a₁)) (ha : 0 < a₀ * a₁)
    {f₀ : E₀ →L[ℝ] ℂ} {f₁ : E₁ →L[ℝ] ℂ} {d₀ d₁ : V →L[ℝ] ℂ} (hf₀ : ∀ p, f₀ (A₀ p) = p.2)
    (hf₁ : ∀ p, f₁ (A₁ p) = p.2) (hd₀ : ∀ v, f₀ (B₀ v) = d₀ v.1) (hd₁ : ∀ v, f₁ (B₁ v) = d₁ v.1) :
    ∃ v v', 0 < (conj (d₀ v) * d₀ v').im * (conj (d₁ v) * d₁ v').im := by
  obtain ⟨a, ha₀, hao⟩ := hA₀
  obtain ⟨a', ha₁, hao'⟩ := hA₁
  obtain ⟨b, hb₀, hbo⟩ := hB₀
  obtain ⟨b', hb₁, hbo'⟩ := hB₁
  have hM := reindex_map_trans_symm ((reindex_map_trans_symm (hao.trans hbo.symm)).trans
    (reindex_map_trans_symm (hao'.trans hbo'.symm)).symm)
  rw [Orientation.PreservesAt.reindex_map_eq_self_iff] at hM
  set M := (a.trans b.symm).trans (a'.trans b'.symm).symm
  have h1 (p : ℝ × ℂ) : d₀ (b.symm (a p)).1 = p.2 := by
    rw [← hd₀, ← hb₀, LinearEquiv.apply_symm_apply, ha₀, hf₀]
  have h2 (p : ℝ × ℂ) : d₁ (b.symm (a p)).1 = (M p).2 := by
    rw [← hd₁, ← hf₁, ← hb₁, ← ha₁]
    simp [M]
  refine ⟨(b.symm (a (0, 1))).1, (b.symm (a (0, Complex.I))).1, ?_⟩
  have h3 : M (1, 0) = (a₀ / a₁, 0) := by
    have h4 : a (1, 0) = b (0, a₀) := by rw [ha₀, hb₀, h₀]
    have h5 : a' (a₀ / a₁, 0) = b' (0, a₀) := by
      have h6 : (a₀ / a₁, (0 : ℂ)) = (a₀ / a₁) • ((1, 0) : ℝ × ℂ) := by simp
      have h7 : ((0 : V), a₀) = (a₀ / a₁) • ((0 : V), a₁) := by
        simp [div_mul_cancel₀ _ (right_ne_zero_of_mul ha.ne')]
      rw [h6, h7, map_smul, map_smul, ha₁, hb₁, h₁]
    change a'.symm (b' (b.symm (a (1, 0)))) = _
    rw [h4, LinearEquiv.symm_apply_apply, ← h5, LinearEquiv.symm_apply_apply]
  have h4 := im_conj_mul_pos (div_pos_iff.2 (mul_pos_iff.1 ha)) h3 hM
  rw [h1, h1, h2, h2]
  simpa using h4

end FurtherProofs.InstantonKnot
