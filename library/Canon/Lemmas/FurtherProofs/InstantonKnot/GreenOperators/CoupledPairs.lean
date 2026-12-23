/-
Two operators over a line which are coupled by a bounded term.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumPaths

/-!
# Coupled pairs of operators

An operator `A` with further equations `θ` stands beside an invertible operator `T`.  The pair
becomes linear for a complex structure which mixes both parts.  It stays bounded below on the way if
each path which the coupling sees is seen for a solution of `A`, too.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPairStructure`: complex structures on pairs.
* `FurtherProofs.InstantonKnot.BecomesLinearBeside`: operators which become linear on pairs.

## Main results

* `FurtherProofs.InstantonKnot.exists_le_coupled`: coupled operators are bounded below.
* `FurtherProofs.InstantonKnot.IsPairStructure.becomesLinearBeside`: **the operator becomes
  complex linear**.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory WithLp
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Pairs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The conjugate of a pair of operators. -/
private theorem conj_eq {p q c d b b' : E →L[ℝ] E}
    (h1 : ∀ u, p (p u) - q (q u) = -u) (h2 : ∀ u, p (q u) = q (p u)) (h3 : ∀ u, p (c u) = q (d u))
    (h4 : ∀ u, b (p u) = p (b u)) (h5 : ∀ u, b (q u) = q (b' u)) (h6 : ∀ u, q (b u) = b' (q u))
    (h7 : ∀ u, b' (p u) = p (b' u)) (f g x y : E) :
    p (p f + c x - (q g + d y) + b (p x - q y)) - q (q f + d x - (p g + c y) + b' (q x - p y)) =
      q (c y) - p (d y) - (f + b x) ∧
    q (p f + c x - (q g + d y) + b (p x - q y)) - p (q f + d x - (p g + c y) + b' (q x - p y)) =
      q (c x) - p (d x) - (g + b' y) := by
  simp only [map_add, map_sub, h4, h5, h3, h2, ← h6, h7]
  exact ⟨by linear_combination (norm := module) h1 f + h1 (b x),
    by linear_combination (norm := module) h1 g + h1 (b' y)⟩

/-- **Two coupled operators** are bounded below if the coupling `N` does not see their difference.
-/
theorem exists_le_coupled {D T N : E →L[ℝ] E} {θ : E →L[ℝ] F}
    (hD : (D.prod θ).IsInvertible) (hT : T.IsInvertible) (hN : IsBelow (T - N))
    (hN' : IsBelow (T + N)) (h : ∀ f g, T f = N g → ∃ f', D f' = N g ∧ θ f' = 0 ∧ N f' = N f) :
    ∃ c > 0, ∀ f g, c * ‖(f, g)‖ ≤ ‖((D f - N g, T g - N f), θ f)‖ := by
  obtain ⟨c₁, hc₁, h1⟩ := isBelow_of_isInvertible hD
  obtain ⟨c₂, hc₂, h2⟩ := hN
  obtain ⟨c₃, hc₃, h3⟩ := hN'
  let K := ‖N‖
  let a := (c₂⁻¹ + c₃⁻¹) * (1 + K / c₁)
  have ha : 0 < a := by positivity
  refine ⟨(a + (1 + K * a) / c₁)⁻¹, by positivity, fun f g => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  set W := ‖((D f - N g, T g - N f), θ f)‖
  obtain ⟨f₀, hf₀⟩ := hD.surjective (D f - N g, θ f)
  obtain ⟨φ, hφ⟩ := hT.surjective (N g)
  obtain ⟨f', k1, k2, k3⟩ := h φ g hφ
  have hf : f = f₀ + f' := hD.injective (by
    rw [map_add, hf₀]
    change (D f, θ f) = (D f - N g + D f', θ f + θ f')
    rw [k1, k2, sub_add_cancel, add_zero])
  have hv : T g - N φ = T g - N f + N f₀ := by
    rw [hf, map_add, k3]
    abel
  have h4 : ‖D f - N g‖ ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have h5 : ‖T g - N f‖ ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  have h6 : ‖f₀‖ ≤ W / c₁ := (le_div_iff₀' hc₁).2
    ((h1 f₀).trans (by rw [hf₀]; exact max_le h4 (le_max_right _ _)))
  have h7 : ‖f'‖ ≤ K * ‖g‖ / c₁ := (le_div_iff₀' hc₁).2 ((h1 f').trans (by
    change max ‖D f'‖ ‖θ f'‖ ≤ _
    rw [k1, k2, norm_zero, max_eq_left (norm_nonneg _)]
    exact N.le_opNorm g))
  have h8 : ‖T g - N φ‖ ≤ (1 + K / c₁) * W := by
    rw [hv]
    refine (norm_add_le _ _).trans ((add_le_add h5 ((N.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h6 (norm_nonneg N)))).trans_eq ?_)
    ring
  have h9 : ‖g + φ‖ ≤ c₂⁻¹ * ‖T g - N φ‖ := (le_inv_mul_iff₀ hc₂).2
    ((h2 (g + φ)).trans_eq (congrArg norm (by
      change T (g + φ) - N (g + φ) = _
      rw [map_add, map_add, hφ]
      abel)))
  have h10 : ‖g - φ‖ ≤ c₃⁻¹ * ‖T g - N φ‖ := (le_inv_mul_iff₀ hc₃).2
    ((h3 (g - φ)).trans_eq (congrArg norm (by
      change T (g - φ) + N (g - φ) = _
      rw [map_sub, map_sub, hφ]
      abel)))
  have h11 : ‖g‖ ≤ a * W := by
    have h12 := norm_add_le (g + φ) (g - φ)
    rw [add_add_sub_cancel, ← two_smul ℝ, norm_smul, Real.norm_two] at h12
    have h13 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ c₂⁻¹ + c₃⁻¹ by positivity)
    linarith [norm_nonneg g]
  have hW : 0 ≤ W := norm_nonneg _
  rw [add_mul]
  refine max_le ?_ (h11.trans (le_add_of_nonneg_right (by positivity)))
  refine (hf ▸ norm_add_le f₀ f').trans ((add_le_add h6 h7).trans ?_)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← add_div, div_mul_eq_mul_div]
  gcongr
  linarith [mul_le_mul_of_nonneg_left h11 (norm_nonneg N)]

/-- The complex structure `(x, y) ↦ (P x - Q y, Q x - P y)` on pairs commutes with the inverse of
`R` up to the term `(x, y) ↦ (C x - D y, D x - C y)`. -/
structure IsPairStructure (R P Q C D : E →L[ℝ] E) : Prop where
  comm (f : E) : R (P f + C (R f)) = P (R f)
  comm' (f : E) : R (Q f + D (R f)) = Q (R f)
  apply_sub_apply (f : E) : P (P f) - Q (Q f) = -f
  apply_comm (f : E) : P (Q f) = Q (P f)
  apply_eq (f : E) : P (C f) = Q (D f)

/-- The operator `A` with the further equations `θ` stays bounded below while it becomes complex
linear beside the operator `T`, for the complex structure `(x, y) ↦ (P x - Q y, Q x - P y)` on pairs
and the complex structure `I` of the values of `θ`. -/
def BecomesLinearBeside (R P Q T A : E →L[ℝ] E) (θ : E →L[ℝ] F) (I : F →L[ℝ] F) : Prop :=
  ∀ z : unitInterval, ∃ c > 0, ∀ f g f' g', R f' = P (R f) - Q (R g) → R g' = Q (R f) - P (R g) →
    c * ‖(f, g)‖ ≤ ‖((A f - (z / 2 : ℝ) • (A f + (P (A f') - Q (T g'))),
      T g - (z / 2 : ℝ) • (T g + (Q (A f') - P (T g')))),
        θ (R f) - (z / 2 : ℝ) • (θ (R f) + I (θ (R f'))))‖

/-- **An operator beside a static one** becomes complex linear. -/
theorem IsPairStructure.becomesLinearBeside {R P Q C D B B' : E →L[ℝ] E}
    (h : IsPairStructure R P Q C D) (hR : Function.Injective R) (hB : ∀ u, B (P u) = P (B u))
    (hBQ : ∀ u, B (Q u) = Q (B' u)) (hQB : ∀ u, Q (B u) = B' (Q u)) (hB' : ∀ u, B' (P u) = P (B' u))
    {θ : E →L[ℝ] F} {I : F →L[ℝ] F} (hI : ∀ y, I (I y) = -y) (hP : ∀ u, θ (P u) = I (θ u))
    (hQ : ∀ u, θ (Q u) = 0) {A T N : E →L[ℝ] E} (hA : ∀ f, A f = f + B (R f))
    (hT : ∀ f, T f = f + B' (R f)) (hN : ∀ f, N f = Q (C (R f)) - P (D (R f)))
    (hAi : (A.prod (θ ∘L R)).IsInvertible)
    (hTb : ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2), (T + z • N).IsInvertible)
    (hTA : ∀ f g, T f = N g → ∃ f', A f' = N g ∧ θ (R f') = 0 ∧ N f' = N f) :
    BecomesLinearBeside R P Q T A θ I := fun z => by
  have hz := z.2.1
  have hz' := z.2.2
  have h0 : (T + (0 : ℝ) • N).IsInvertible := hTb 0 (by norm_num)
  rw [zero_smul, add_zero] at h0
  have h1 := isBelow_of_isInvertible (hTb (-(z / 2)) ⟨by linarith, by linarith⟩)
  rw [neg_smul, ← sub_eq_add_neg] at h1
  obtain ⟨c, hc, h2⟩ := exists_le_coupled hAi h0 h1
    (isBelow_of_isInvertible (hTb (z / 2) ⟨by linarith, by linarith⟩)) fun f g hf => by
      obtain ⟨f', h2, h3, h4⟩ := hTA f ((z / 2 : ℝ) • g) (hf.trans (map_smul N _ g).symm)
      exact ⟨f', h2.trans (map_smul N _ g), h3, congrArg ((z / 2 : ℝ) • ·) h4⟩
  refine ⟨c, hc, fun f g f' g' hf hg => (h2 f g).trans_eq (congrArg norm ?_)⟩
  have k1 : f' = P f + C (R f) - (Q g + D (R g)) :=
    hR (by rw [map_sub, h.comm, h.comm', hf])
  have k2 : g' = Q f + D (R f) - (P g + C (R g)) :=
    hR (by rw [map_sub, h.comm, h.comm', hg])
  obtain ⟨k3, k4⟩ :=
    conj_eq h.apply_sub_apply h.apply_comm h.apply_eq hB hBQ hQB hB' f g (R f) (R g)
  rw [← k1, ← k2, ← hf, ← hg, ← hA, ← hT, ← hN, ← hA] at k3
  rw [← k1, ← k2, ← hf, ← hg, ← hA, ← hT, ← hN, ← hT] at k4
  rw [k3, k4, hf, map_sub, hP, hQ, sub_zero, hI, add_neg_cancel, smul_zero, sub_zero,
    add_sub_cancel, add_sub_cancel]
  rfl

end Pairs

end FurtherProofs.InstantonKnot
