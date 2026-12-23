import Canon.Lemmas.Manifold.ProperFunction
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Homomorphisms from the smooth functions on a manifold to the complex numbers

On a σ-compact Hausdorff manifold every homomorphism from the algebra of smooth real functions to
the complex numbers is the evaluation at a point.

## Main results

* `Manifold.existsUnique_eq_eval`: the point exists and is unique.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X]

/-- Every homomorphism from the smooth functions to the complex numbers is the evaluation at exactly
one point. -/
theorem existsUnique_eq_eval (χ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] ℂ) : ∃! y : X, ∀ f, χ f = f y := by
  refine existsUnique_of_exists_of_unique ?_ fun y z hy hz => ?_
  · by_contra! h
    choose f hf using h
    let Q : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := fun f =>
      (f - algebraMap ℝ _ (χ f).re) ^ 2 + algebraMap ℝ _ ((χ f).im ^ 2)
    have hQ : ∀ f, χ (Q f) = 0 := fun f => by
      simp only [Q, map_add, map_pow, map_sub, AlgHom.commutes]
      apply Complex.ext <;> simp [pow_two]
    have hQx : ∀ f x, Q f x = (f x - (χ f).re) ^ 2 + (χ f).im ^ 2 := fun f x => rfl
    have hQ0 : ∀ f x, 0 ≤ Q f x := fun f x => by rw [hQx]; positivity
    obtain ⟨ρ, hρ, hK⟩ := exists_contMDiff_isCompact_preimage_Iic I X
    let r : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := ⟨ρ, hρ⟩
    have hpos : ∀ y, 0 < Q (f y) y := fun y => by
      rcases (hQ0 (f y) y).lt_or_eq with h | h
      · exact h
      · rw [hQx, eq_comm, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
          sq_eq_zero_iff, sub_eq_zero] at h
        exact absurd (Complex.ext h.1.symm h.2) (hf y)
    obtain ⟨t, ht⟩ := (hK ((χ r).re + 1)).elim_finite_subcover (fun y => {x | 0 < Q (f y) x})
      (fun y => isOpen_lt continuous_const (Q (f y)).contMDiff.continuous)
      fun y _ => mem_iUnion.2 ⟨y, hpos y⟩
    let G := Q r + ∑ y ∈ t, Q (f y)
    have hGx : ∀ x, G x = Q r x + ∑ y ∈ t, Q (f y) x := fun x =>
      (map_add (ContMDiffMap.evalRingHom x) (Q r) (∑ y ∈ t, Q (f y))).trans
        (congrArg (Q r x + ·) (map_sum (ContMDiffMap.evalRingHom x) (fun y => Q (f y)) t))
    have hG : ∀ x, G x ≠ 0 := fun x => by
      rw [hGx]
      by_cases hx : ρ x ≤ (χ r).re + 1
      · obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.1 (ht hx)
        exact (add_pos_of_nonneg_of_pos (hQ0 _ _)
          (Finset.sum_pos' (fun z _ => hQ0 _ _) ⟨y, hy, hyx⟩)).ne'
      · refine (add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun z _ => hQ0 _ _)).ne'
        rw [hQx]
        have : (χ r).re + 1 < r x := not_le.1 hx
        nlinarith [sq_nonneg (χ r).im]
    have hχ : χ G = 0 := by simp [G, hQ]
    let G' : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := ⟨fun x => (G x)⁻¹, G.contMDiff.inv₀ hG⟩
    have : G * G' = 1 := ContMDiffMap.ext fun x => mul_inv_cancel₀ (hG x)
    have := congrArg χ this
    rw [map_mul, hχ, zero_mul, map_one] at this
    exact zero_ne_one this
  · by_contra hne
    obtain ⟨f, hfy, hfz, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
      (isClosed_singleton (x := y)) (isClosed_singleton (x := z)) (by simpa using hne)
    have := (hy f).symm.trans (hz f)
    rw [hfy rfl, hfz rfl] at this
    simp at this

end Manifold
