/-
The positive frames of an oriented surface: every positively related basis is one.
-/
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Positive frames of a surface

A positive parametrization of a piece of a surface can be composed with affine maps of the plane
of positive determinant.  So, at each point, every basis of the tangent plane that is positively
related to the partial derivatives of one positive parametrization consists of those of another.

## Main results

* `FurtherNotions.PositiveFrames.exists_isPositiveChart`: the parametrization with given derivatives.
-/

open Knot Set
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PositiveFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {co : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} {r : ℝ × ℝ}

/-- At a point of a positive parametrization, every pair of combinations of its partial derivatives
with a matrix of positive determinant is the pair of partial derivatives of another one. -/
theorem exists_isPositiveChart (h : IsPositiveChart S co V φ) (hr : r ∈ V) {a b c d : ℝ}
    (hdet : 0 < a * d - b * c) :
    ∃ W ξ q, IsPositiveChart S co W ξ ∧ q ∈ W ∧ ξ q = φ r ∧
      fderiv ℝ ξ q (1, 0) = a • fderiv ℝ φ r (1, 0) + c • fderiv ℝ φ r (0, 1) ∧
      fderiv ℝ ξ q (0, 1) = b • fderiv ℝ φ r (1, 0) + d • fderiv ℝ φ r (0, 1) := by
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let f : ℝ × ℝ → ℝ × ℝ := fun z => r + A z
  let g : ℝ × ℝ → ℝ × ℝ := fun w =>
    (((w.1 - r.1) * d - (w.2 - r.2) * b) / (a * d - b * c),
      ((w.2 - r.2) * a - (w.1 - r.1) * c) / (a * d - b * c))
  have hinv : (a * d - b * c) * (a * d - b * c)⁻¹ = 1 := mul_inv_cancel₀ hdet.ne'
  have hfg : ∀ w, f (g w) = w := fun w => by
    refine Prod.ext ?_ ?_ <;> simp only [f, g, A, div_eq_mul_inv] <;> simp
    · linear_combination (w.1 - r.1) * hinv
    · linear_combination (w.2 - r.2) * hinv
  have hgf : ∀ z, g (f z) = z := fun z => by
    refine Prod.ext ?_ ?_ <;> simp only [f, g, A, div_eq_mul_inv] <;> simp
    · linear_combination z.1 * hinv
    · linear_combination z.2 * hinv
  have hf : ContDiff ℝ ∞ f := contDiff_const.add A.contDiff
  have hg : Continuous g := by fun_prop
  have hd : ∀ z, f z ∈ V → ∀ w, fderiv ℝ (φ ∘ f) z w = fderiv ℝ φ (f z) (A w) := fun z hz w => by
    rw [((h.differentiableAt hz).hasFDerivAt.comp z (A.hasFDerivAt.const_add r)).fderiv]
    rfl
  have hA1 : A (1, 0) = (a, c) := by simp [A]
  have hA2 : A (0, 1) = (b, d) := by simp [A]
  have hf0 : f 0 = r := by simp [f]
  have h0 : f 0 ∈ V := hf0.symm ▸ hr
  refine ⟨f ⁻¹' V, φ ∘ f, 0, ⟨h.isOpen.preimage hf.continuous,
    h.contDiffOn.comp hf.contDiffOn fun _ h => h, fun z hz z' hz' he => ?_, fun V' hV' ho => ?_,
    fun z hz => ?_⟩, h0, congrArg φ hf0, ?_, ?_⟩
  · rw [← hgf z, h.injOn hz hz' he, hgf]
  · have him : f '' V' = g ⁻¹' V' := by
      ext w
      exact ⟨fun ⟨z, hz, e⟩ => by rw [← e, mem_preimage, hgf]; exact hz,
        fun h => ⟨g w, h, hfg w⟩⟩
    rw [image_comp]
    exact h.exists_isOpen_image (image_subset_iff.2 hV') (him ▸ ho.preimage hg)
  · rw [hd z hz, hd z hz, hA1, hA2, continuousLinearMap_apply_prodMk _ a,
      continuousLinearMap_apply_prodMk _ b]
    have h := h.wedge_pos (show f z ∈ V from hz)
    simp only [wedge, map_add, map_smul, smul_eq_mul, Function.comp] at h ⊢
    nlinarith [mul_pos hdet h]
  · rw [hd 0 h0, hA1, continuousLinearMap_apply_prodMk, hf0]
  · rw [hd 0 h0, hA2, continuousLinearMap_apply_prodMk, hf0]

end FurtherNotions.PositiveFrames

end
