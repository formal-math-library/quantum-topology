/-
Small terms of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Small terms

A large term of an operator `1 + B R` may be small in products with the values of the adjoint of
`R`.  Then the operator stays bounded below with this term, also while it becomes complex linear.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSmallTerm ε R B E`: these terms.
* `FurtherProofs.InstantonKnot.IsSmallTermWith ε M R B E`: the same with a given bound `M`.
* `FurtherProofs.InstantonKnot.IsNearlyLinear K R J C β`: operators that are complex linear up to
  terms which they bound.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_le_of_isSmallTerm`: **operators stay bounded below.**
* `FurtherProofs.InstantonKnot.IsSmallTerm.fst`, `FurtherProofs.InstantonKnot.IsSmallTerm.snd`:
  small terms of a direct summand.
* `FurtherProofs.InstantonKnot.exists_norm_le_linearTerm`: **operators that become complex
  linear** stay bounded below.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open AffineMap (lineMap_apply_module')
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- The arithmetic of small terms. -/
private theorem small_bound {C M v s t r e i j k : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : r ≤ C * v) (hk : k ≤ s * r) (hj : |i| ≤ j) (hi : v ^ 2 = k - i)
    (h1 : t ≤ s + e) (h2 : e ≤ (8 * (C + 1))⁻¹ * t + M * v)
    (h3 : M * j ≤ (8 * (C + 1))⁻¹ * ((v + t) * (r + v))) : v ≤ (2 * C + 1) * s := by
  have h4 : (8 * (C + 1))⁻¹ ≤ 1 / 8 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have h5 : t ≤ 8 / 7 * (s + M * v) := by
    have := mul_le_mul_of_nonneg_right h4 ht
    linarith
  have h6 : M * j ≤ M * (v / 8 * (15 / 7 * v + 8 / 7 * s)) := by
    calc M * j ≤ (8 * (C + 1))⁻¹ * ((v + t) * (C * v + v)) := h3.trans (by gcongr)
      _ = v / 8 * (v + t) := by field_simp
      _ ≤ v / 8 * (v + 8 / 7 * (s + M * v)) := by gcongr
      _ ≤ v / 8 * (M * (15 / 7 * v + 8 / 7 * s)) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_right hM hv, mul_le_mul_of_nonneg_right hM hs]
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_left h6 (by linarith)
  rcases hv.eq_or_lt with rfl | h8
  · positivity
  · refine le_of_mul_le_mul_right ?_ h8
    have h9 : v ^ 2 ≤ s * (C * v) + v / 8 * (15 / 7 * v + 8 / 7 * s) := by
      have h9 := mul_le_mul_of_nonneg_left hr hs
      linarith [neg_abs_le i]
    have h10 : 0 ≤ C * s * v := by positivity
    have h11 : 0 ≤ s * v := by positivity
    linarith

/-- The term `E` is small in comparison with the operator `1 + B R`: this is so for its products
with the values of the adjoint of `R`, even if they are multiplied with the number `M`, which bounds
the term after `R`. -/
abbrev IsSmallTermWith {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (ε M : ℝ) (R B E : X →L[ℝ] X) : Prop :=
  1 ≤ M ∧ ∀ f, ‖E (R f)‖ ≤ ε * ‖f + B (R f)‖ + M * ‖R f‖ ∧
    ∀ g, M * |⟪E (R f), adjoint R g⟫| ≤ ε * ((‖R f‖ + ‖f + B (R f)‖) *
      (‖adjoint R g‖ + ‖g + adjoint B (adjoint R g)‖))

/-- The term `E` is small in comparison with the operator `1 + B R`. -/
def IsSmallTerm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (ε : ℝ) (R B E : X →L[ℝ] X) : Prop :=
  ∃ M, IsSmallTermWith ε M R B E

theorem IsSmallTerm.mono {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {ε ε' : ℝ} {R B E : X →L[ℝ] X} (h : IsSmallTerm ε R B E) (hε : ε ≤ ε') :
    IsSmallTerm ε' R B E := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, fun f => ⟨(h f).1.trans (by gcongr), fun g => ((h f).2 g).trans (by gcongr)⟩⟩

section Adjoint

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {R B : X →L[ℝ] X}

private theorem isInvertible_adjoint (h : (.id ℝ X + B ∘L R).IsInvertible) :
    (.id ℝ X + adjoint B ∘L adjoint R).IsInvertible := by
  have h1 := isInvertible_of_adjoint (p := 0) (q := 0) (R := R) (B := B) (e := nofun) (c := nofun)
    (S₁ := withoutBorder (.id ℝ X + B ∘L R))
    (S₂ := withoutBorder (.id ℝ X + adjoint B ∘L adjoint R))
    (fun x => Prod.ext (by simp [withoutBorder]) (Subsingleton.elim _ _))
    (fun x => Prod.ext (by simp [withoutBorder]) (Subsingleton.elim _ _))
    (isInvertible_withoutBorder h)
  exact .comp ⟨ContinuousLinearEquiv.prodUnique ℝ X (Fin 0 → ℝ), rfl⟩
    (h1.comp ⟨(ContinuousLinearEquiv.prodUnique ℝ X (Fin 0 → ℝ)).symm, rfl⟩)

private theorem inner_add_comp (f g : X) :
    ⟪f + B (R f), adjoint R g⟫ = ⟪R f, g + adjoint B (adjoint R g)⟫ := by
  rw [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right R f,
    ContinuousLinearMap.adjoint_inner_right B]

/-- If the inverse of `1 + B R` is bounded after `R`, this is so for the adjoint operators. -/
private theorem norm_adjoint_le {C : ℝ} (hC : 0 ≤ C) (hi : (.id ℝ X + B ∘L R).IsInvertible)
    (h : ∀ f, ‖R f‖ ≤ C * ‖f + B (R f)‖) (g : X) :
    ‖adjoint R g‖ ≤ C * ‖g + adjoint B (adjoint R g)‖ := by
  obtain ⟨f, hf⟩ := hi.surjective (adjoint R g)
  replace hf : f + B (R f) = adjoint R g := hf
  have h1 := (inner_add_comp (R := R) (B := B) f g).trans_le (real_inner_le_norm _ _)
  have h2 := h f
  rw [hf] at h1 h2
  rw [real_inner_self_eq_norm_sq] at h1
  rcases (norm_nonneg (adjoint R g)).eq_or_lt with h3 | h3
  · rw [← h3]
    positivity
  · refine le_of_mul_le_mul_right ?_ h3
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (g + adjoint B (adjoint R g)))]

end Adjoint

/-- Operators stay bounded below if small terms are added. -/
private theorem exists_norm_le_of_small {C : ℝ} (hC : 0 ≤ C) : ∃ ε > 0, ∀ {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {R B E : X →L[ℝ] X},
    (.id ℝ X + B ∘L R).IsInvertible → (∀ f, ‖R f‖ ≤ C * ‖f + B (R f)‖) → IsSmallTerm ε R B E →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ f, ‖R f‖ ≤ (2 * C + 1) * ‖f + (B + θ • E) (R f)‖ := by
  refine ⟨(8 * (C + 1))⁻¹, by positivity, fun {X} _ _ _ {R B E} hi h1 h2 θ hθ f => ?_⟩
  obtain ⟨M, hM, h2⟩ := h2
  -- a solution of the adjoint equation
  obtain ⟨g, hg⟩ := (isInvertible_adjoint hi).surjective (R f)
  replace hg : g + adjoint B (adjoint R g) = R f := hg
  have h3 := norm_adjoint_le hC hi h1 g
  have h4 := inner_add_comp (R := R) (B := B) f g
  rw [hg] at h3 h4
  have h5 : f + (B + θ • E) (R f) = f + B (R f) + θ • E (R f) := (add_assoc _ _ _).symm
  rw [h5]
  have h6 : ‖R f‖ ^ 2 = ⟪f + B (R f) + θ • E (R f), adjoint R g⟫ - θ * ⟪E (R f), adjoint R g⟫ := by
    rw [inner_add_left, real_inner_smul_left, add_sub_cancel_right, h4, real_inner_self_eq_norm_sq]
  have h7 : ‖f + B (R f)‖ ≤ ‖f + B (R f) + θ • E (R f)‖ + ‖E (R f)‖ := by
    refine (norm_le_add_norm_add _ (θ • E (R f))).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have h8 : |θ * ⟪E (R f), adjoint R g⟫| ≤ |⟪E (R f), adjoint R g⟫| := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  have h9 := (h2 f).2 g
  rw [hg] at h9
  exact small_bound hC hM (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h3
    (real_inner_le_norm _ _) h8 h6 h7 (h2 f).1 h9

/-- **Operators stay bounded below** if terms with small adjoints are added. -/
theorem exists_norm_le_of_isSmallTerm {C : ℝ} (hC : 0 ≤ C) : ∃ ε > 0, ∀ {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {R B E : PathOperator H},
    (.id ℝ _ + B ∘L R).IsInvertible → (∀ f, ‖R f‖ ≤ C * ‖f + B (R f)‖) →
    IsSmallTerm ε (adjoint R) (adjoint B) (adjoint E) →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ f, ‖R f‖ ≤ (2 * C + 1) * ‖f + (B + θ • E) (R f)‖ := by
  obtain ⟨ε, hε, h⟩ := exists_norm_le_of_small hC
  refine ⟨ε, hε, fun {H} _ _ _ {R B E} hi h1 h2 θ hθ f => ?_⟩
  have h3 := h (isInvertible_adjoint hi) (norm_adjoint_le hC hi h1) h2
  have h4 := isInvertible_of_isBelow
    (T := fun w : unitInterval => .id ℝ _ + (adjoint B + (w : ℝ) • adjoint E) ∘L adjoint R)
    (by fun_prop) (fun w => isBelow_id_add_comp dense_univ fun g _ => h3 w w.2 g) (z₀ := 0)
    (by simpa using isInvertible_adjoint hi) ⟨θ, hθ⟩
  have h5 := norm_adjoint_le (by positivity : 0 ≤ 2 * C + 1) h4 (h3 θ hθ) f
  rwa [ContinuousLinearMap.adjoint_adjoint, map_add, map_smul, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_adjoint] at h5

section Conjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {R B j c : X →L[ℝ] X} {K : ℝ}
  (hj : ∀ f, j (j f) = -f) (hc : ∀ f, j (R f) - R (j f) = R (c (R f)))
  (hcj : ∀ f, c (j f) = -j (c f)) (hK : ‖j‖ ≤ K)
  (hB : ∀ f, ‖(B + j ∘L c + j ∘L B ∘L j) (R f)‖ ≤ K * ‖R f‖ + ‖f + B (R f)‖)

include hj hc hK hB in
/-- The equation for the conjugate of an unknown. -/
private theorem exists_conjugate (f : X) : ∃ f', R f' = j (R f) ∧
    ‖f' + B (R f')‖ ≤ K * (K * ‖R f‖ + 2 * ‖f + B (R f)‖) := by
  refine ⟨j f + c (R f), by rw [map_add, ← hc, add_sub_cancel], ?_⟩
  have h1 : R (j f + c (R f)) = j (R f) := by rw [map_add, ← hc, add_sub_cancel]
  have h2 : j (j f + c (R f) + B (j (R f))) =
      (B + j ∘L c + j ∘L B ∘L j) (R f) - (f + B (R f)) := by
    change _ = B (R f) + j (c (R f)) + j (B (j (R f))) - (f + B (R f))
    rw [map_add, map_add, hj]
    abel
  have h3 := j.le_of_opNorm_le hK (j (j f + c (R f) + B (j (R f))))
  rw [hj, norm_neg, h2] at h3
  rw [h1]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg j).trans hK))
  linarith [norm_sub_le ((B + j ∘L c + j ∘L B ∘L j) (R f)) (f + B (R f)), hB f]

variable [CompleteSpace X]
  (hB' : ∀ g, ‖adjoint (B + j ∘L c + j ∘L B ∘L j) (adjoint R g)‖ ≤
    K * ‖adjoint R g‖ + ‖g + adjoint B (adjoint R g)‖)

include hj hc hcj hK hB' in
/-- The adjoint equation for the conjugate of an unknown. -/
private theorem exists_adjoint_conjugate (g : X) : ∃ g',
    adjoint R g' = adjoint j (adjoint R g) ∧ ‖adjoint R g'‖ ≤ K * ‖adjoint R g‖ ∧
    ‖g' + adjoint B (adjoint R g')‖ ≤
      K * (K * ‖adjoint R g‖ + 2 * ‖g + adjoint B (adjoint R g)‖) := by
  have hadj (g) : ‖adjoint j g‖ ≤ K * ‖g‖ :=
    (adjoint j).le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map]) g
  have h1 : adjoint R (adjoint j g - adjoint c (adjoint R g)) = adjoint j (adjoint R g) :=
    ext_inner_right ℝ fun u => by
      simp only [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, ← inner_sub_right, ← hc,
        sub_sub_cancel]
  refine ⟨_, h1, h1 ▸ hadj _, ?_⟩
  have h2 := hB' g
  obtain ⟨A, hA⟩ : ∃ A, B + j ∘L c + j ∘L B ∘L j = A := ⟨_, rfl⟩
  rw [hA] at h2
  have h3 : adjoint j g - adjoint c (adjoint R g) + adjoint B (adjoint j (adjoint R g)) =
      adjoint j (g + adjoint B (adjoint R g) - adjoint A (adjoint R g)) :=
    ext_inner_right ℝ fun u => by
      have h3 : A (j u) = B (j u) + c u - j (B u) := by
        rw [← hA]
        change B (j u) + j (c (j u)) + j (B (j (j u))) = _
        rw [hcj, map_neg, hj, hj, map_neg, map_neg]
        abel
      simp only [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_add_left, h3,
        inner_add_right, inner_sub_right]
      ring
  rw [h1, h3]
  refine (hadj _).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg j).trans hK))
  linarith [norm_sub_le (g + adjoint B (adjoint R g)) (adjoint A (adjoint R g))]

/-- The arithmetic of conjugate terms. -/
private theorem conjugate_norm {M ε v t t₁ a : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hv : 0 ≤ v) (ht1 : 0 ≤ t₁) (ht : t ≤ 2 * t₁ + K * v)
    (ha : a ≤ ε * t + M * v + K * (ε * (K * (K * v + 2 * t)) + M * (K * v))) :
    a ≤ 120 * K ^ 9 * ε * t₁ + 6 * K ^ 3 * M * v := by
  have e1 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have e2 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have e3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have e4 : K ^ 3 ≤ K ^ 9 := pow_le_pow_right₀ hK (by norm_num)
  calc a ≤ ε * (1 + 2 * K ^ 2) * t + (M * (1 + K ^ 2) + ε * K ^ 3) * v := ha.trans_eq (by ring)
    _ ≤ ε * (1 + 2 * K ^ 2) * (2 * t₁ + K * v) + (M * (1 + K ^ 2) + ε * K ^ 3) * v := by gcongr
    _ = ε * (2 + 4 * K ^ 2) * t₁ + (M * (1 + K ^ 2) + ε * (K + 3 * K ^ 3)) * v := by ring
    _ ≤ ε * (120 * K ^ 9) * t₁ + (M * (K ^ 3 + K ^ 3) + M * (K ^ 3 + 3 * K ^ 3)) * v := by
        gcongr <;> linarith
    _ = _ := by ring

/-- The arithmetic of products with conjugate terms. -/
private theorem conjugate_product {M ε v t t₁ v' t' t₁' b : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (ht0 : 0 ≤ t) (ht1 : 0 ≤ t₁) (ht0' : 0 ≤ t') (ht1' : 0 ≤ t₁')
    (ht : t ≤ 2 * t₁ + K * v) (ht' : t' ≤ 2 * t₁' + K * v')
    (hb : M * b ≤ ε * ((v + t) * (v' + t')) +
      ε * ((K * v + K * (K * v + 2 * t)) * (K * v' + K * (K * v' + 2 * t')))) :
    6 * K ^ 3 * M * b ≤ 120 * K ^ 9 * ε * ((v + t₁) * (v' + t₁')) := by
  have h0 {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
      K * v + K * (K * v + 2 * t) ≤ 2 * K ^ 2 * (v + t) := by
    nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) hv,
      mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) ht]
  have h1 : v + t ≤ 2 * K * (v + t₁) := by nlinarith
  have h2 : v' + t' ≤ 2 * K * (v' + t₁') := by nlinarith
  have h3 : M * b ≤ ε * (1 + 4 * K ^ 4) * ((v + t) * (v' + t')) := by
    refine hb.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul (h0 hv ht0)
      (h0 hv' ht0') (by positivity) (by positivity)) hε) _).trans_eq (by ring))
  calc 6 * K ^ 3 * M * b = 6 * K ^ 3 * (M * b) := by ring
    _ ≤ 6 * K ^ 3 * (ε * (1 + 4 * K ^ 4) * ((v + t) * (v' + t'))) := by gcongr
    _ ≤ 6 * K ^ 3 * (ε * (K ^ 4 + 4 * K ^ 4) * ((2 * K * (v + t₁)) * (2 * K * (v' + t₁')))) := by
        gcongr
        exact one_le_pow₀ hK
    _ = _ := by ring

include hj hc hcj hK hB hB'

/-- Small terms stay small beside their conjugates. -/
private theorem IsSmallTerm.sub_smul {E : X →L[ℝ] X} {ε y : ℝ}
    (h : IsSmallTerm ε R B E) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK1 : 1 ≤ K)
    (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    IsSmallTerm (120 * K ^ 9 * ε) R (B - y • (B + j ∘L c + j ∘L B ∘L j))
      (E - y • (E + j ∘L E ∘L j)) := by
  obtain ⟨M, hM, h⟩ := h
  have hK0 : 0 ≤ K := by linarith
  have h8 (a : X) : ‖(1 - y) • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hy.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hy.1])
  have h9 (a : X) : ‖y • a‖ ≤ 1 / 2 * ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)
  refine ⟨6 * K ^ 3 * M, ?_, fun f => ?_⟩
  · have := one_le_pow₀ (n := 3) hK1
    nlinarith
  obtain ⟨f', h1, h2⟩ := exists_conjugate hj hc hK hB f
  have h3 : ‖R f'‖ ≤ K * ‖R f‖ := h1 ▸ j.le_of_opNorm_le hK _
  have h4 : (E - y • (E + j ∘L E ∘L j)) (R f) = (1 - y) • E (R f) - y • j (E (R f')) := by
    change E (R f) - y • (E (R f) + j (E (j (R f)))) = _
    rw [h1]
    module
  have h5 : ‖(E - y • (E + j ∘L E ∘L j)) (R f)‖ ≤ ε * ‖f + B (R f)‖ + M * ‖R f‖ +
      K * (ε * (K * (K * ‖R f‖ + 2 * ‖f + B (R f)‖)) + M * (K * ‖R f‖)) := by
    rw [h4]
    refine (norm_sub_le _ _).trans (add_le_add ((h8 _).trans (h f).1) ((h9 _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_)))
    refine j.le_of_opNorm_le_of_le hK ((h f').1.trans ?_)
    gcongr
  have h6 : ‖f + B (R f)‖ ≤
      2 * ‖f + (B - y • (B + j ∘L c + j ∘L B ∘L j)) (R f)‖ + K * ‖R f‖ := by
    have e1 : f + (B - y • (B + j ∘L c + j ∘L B ∘L j)) (R f) =
        f + B (R f) - y • (B + j ∘L c + j ∘L B ∘L j) (R f) := (add_sub_assoc _ _ _).symm
    rw [e1]
    have e2 := norm_le_norm_sub_add (f + B (R f)) (y • (B + j ∘L c + j ∘L B ∘L j) (R f))
    linarith [h9 ((B + j ∘L c + j ∘L B ∘L j) (R f)), hB f]
  refine ⟨conjugate_norm hK1 hM hε hε1 (norm_nonneg _) (norm_nonneg _) h6 h5, fun g => ?_⟩
  obtain ⟨g', h7, h10, h11⟩ := exists_adjoint_conjugate hj hc hcj hK hB' g
  have h12 : ‖g + adjoint B (adjoint R g)‖ ≤
      2 * ‖g + adjoint (B - y • (B + j ∘L c + j ∘L B ∘L j)) (adjoint R g)‖ +
        K * ‖adjoint R g‖ := by
    have e1 : g + adjoint (B - y • (B + j ∘L c + j ∘L B ∘L j)) (adjoint R g) =
        g + adjoint B (adjoint R g) - y • adjoint (B + j ∘L c + j ∘L B ∘L j) (adjoint R g) := by
      rw [map_sub, map_smul]
      exact (add_sub_assoc _ _ _).symm
    rw [e1]
    have e2 := norm_le_norm_sub_add (g + adjoint B (adjoint R g))
      (y • adjoint (B + j ∘L c + j ∘L B ∘L j) (adjoint R g))
    linarith [h9 (adjoint (B + j ∘L c + j ∘L B ∘L j) (adjoint R g)), hB' g]
  refine conjugate_product hK1 hε (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) h6 h12 ?_
  have h13 : ⟪(E - y • (E + j ∘L E ∘L j)) (R f), adjoint R g⟫ =
      (1 - y) * ⟪E (R f), adjoint R g⟫ - y * ⟪E (R f'), adjoint R g'⟫ := by
    rw [h4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h7,
      ContinuousLinearMap.adjoint_inner_right j]
  have h14 : |⟪(E - y • (E + j ∘L E ∘L j)) (R f), adjoint R g⟫| ≤
      |⟪E (R f), adjoint R g⟫| + |⟪E (R f'), adjoint R g'⟫| := by
    rw [h13]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith [hy.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hy.1])
    · rw [abs_mul, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hy.2])
  refine (mul_le_mul_of_nonneg_left h14 (by linarith)).trans ?_
  rw [mul_add]
  refine add_le_add ((h f).2 g) (((h f').2 g').trans ?_)
  gcongr

/-- Terms with small adjoints stay small beside their conjugates. -/
private theorem IsSmallTerm.adjoint_sub_smul {E : X →L[ℝ] X} {ε y : ℝ}
    (h : IsSmallTerm ε (adjoint R) (adjoint B) (adjoint E)) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hK1 : 1 ≤ K) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    IsSmallTerm (120 * K ^ 9 * ε) (adjoint R) (adjoint (B - y • (B + j ∘L c + j ∘L B ∘L j)))
      (adjoint (E - y • (E + j ∘L E ∘L j))) := by
  have h1 : adjoint (j ∘L c) = adjoint j ∘L (-adjoint c) := by
    have h1 : j ∘L c = -(c ∘L j) := ContinuousLinearMap.ext fun f =>
      (neg_eq_iff_eq_neg.2 (hcj f)).symm
    rw [h1, map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_neg]
  have h2 (B : X →L[ℝ] X) : adjoint (j ∘L B ∘L j) = adjoint j ∘L adjoint B ∘L adjoint j := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc]
  have h3 : adjoint B + adjoint j ∘L (-adjoint c) + adjoint j ∘L adjoint B ∘L adjoint j =
      adjoint (B + j ∘L c + j ∘L B ∘L j) := by
    rw [← h1, ← h2, map_add, map_add]
  have h4 := h.sub_smul (K := K) (y := y) (j := adjoint j) (c := -adjoint c)
    (fun f => ext_inner_right ℝ fun u => ?_) (fun f => ext_inner_right ℝ fun u => ?_)
      (fun f => ext_inner_right ℝ fun u => ?_) ?_ (fun f => h3 ▸ hB' f) (fun f => ?_) hε hε1 hK1 hy
  · rwa [h3, ← h2, ← map_add, ← map_smul, ← map_smul, ← map_sub, ← map_sub] at h4
  · simp only [ContinuousLinearMap.adjoint_inner_left, hj, inner_neg_left, inner_neg_right]
  · simp only [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, neg_apply, inner_neg_left,
      ← inner_sub_right, ← inner_neg_right, ← hc, neg_sub]
  · simp only [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left, map_neg, hcj,
      inner_neg_right, neg_neg]
  · rwa [LinearIsometryEquiv.norm_map]
  · rw [h3, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
    exact hB f

end Conjugate

/-- Small terms stay small if a bounded term is added to the operator. -/
theorem IsSmallTerm.add {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {R B E Y : X →L[ℝ] X} {ε K : ℝ} (h : IsSmallTerm ε R B E) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hK : 0 ≤ K) (hY : ‖Y‖ ≤ K) : IsSmallTerm ((1 + K) ^ 3 * ε) R (B + Y) E := by
  obtain ⟨M, hM, h⟩ := h
  have h0 (Z R B : X →L[ℝ] X) (hZ : ‖Z‖ ≤ K) (f : X) :
      ‖f + B (R f)‖ ≤ ‖f + (B (R f) + Z (R f))‖ + K * ‖R f‖ := by
    have h1 := norm_le_norm_sub_add (f + B (R f)) (f + (B (R f) + Z (R f)))
    rw [← add_assoc, sub_add_cancel_left, norm_neg] at h1
    rw [← add_assoc]
    linarith [Z.le_of_opNorm_le hZ (R f)]
  have h1 : 1 ≤ (1 + K) ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨(1 + K) * M, by nlinarith, fun f => ⟨?_, fun g => ?_⟩⟩
  · have h2 := h0 Y R B hY f
    calc ‖E (R f)‖ ≤ ε * ‖f + B (R f)‖ + M * ‖R f‖ := (h f).1
      _ ≤ ε * (‖f + (B (R f) + Y (R f))‖ + K * ‖R f‖) + M * ‖R f‖ := by gcongr
      _ = 1 * ε * ‖f + (B (R f) + Y (R f))‖ + (ε * K + M) * ‖R f‖ := by ring
      _ ≤ (1 + K) ^ 3 * ε * ‖f + (B (R f) + Y (R f))‖ + (1 + K) * M * ‖R f‖ := by
          gcongr
          nlinarith
  · have h2 := h0 Y R B hY f
    have h3 := h0 (adjoint Y) (adjoint R) (adjoint B) (by rwa [LinearIsometryEquiv.norm_map]) g
    have h4 : adjoint (B + Y) (adjoint R g) =
        adjoint B (adjoint R g) + adjoint Y (adjoint R g) := by
      rw [map_add]
      rfl
    rw [h4]
    change _ ≤ (1 + K) ^ 3 * ε * ((‖R f‖ + ‖f + (B (R f) + Y (R f))‖) * _)
    calc (1 + K) * M * |⟪E (R f), adjoint R g⟫|
      _ = (1 + K) * (M * |⟪E (R f), adjoint R g⟫|) := by ring
      _ ≤ (1 + K) * (ε * ((‖R f‖ + ‖f + B (R f)‖) *
          (‖adjoint R g‖ + ‖g + adjoint B (adjoint R g)‖))) := by
          exact mul_le_mul_of_nonneg_left ((h f).2 g) (by linarith)
      _ ≤ (1 + K) * (ε * (((1 + K) * (‖R f‖ + ‖f + (B (R f) + Y (R f))‖)) * ((1 + K) *
          (‖adjoint R g‖ + ‖g + (adjoint B (adjoint R g) + adjoint Y (adjoint R g))‖)))) := by
          gcongr <;> nlinarith [norm_nonneg (f + (B (R f) + Y (R f))),
            norm_nonneg (g + (adjoint B (adjoint R g) + adjoint Y (adjoint R g)))]
      _ = _ := by ring

/-- Terms with small adjoints of a part of the unknowns. -/
private theorem IsSmallTerm.of_part {X X' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [CompleteSpace X']
    {R B E : X →L[ℝ] X} {R' B' E' : X' →L[ℝ] X'} {ε : ℝ} {P : X' → X} {I : X → X'}
    (h : IsSmallTerm ε (adjoint R) (adjoint B) (adjoint E)) (hε : 0 ≤ ε)
    (hadd : ∀ f g, P (f + g) = P f + P g) (hP : ∀ f, ‖P f‖ ≤ ‖f‖) (hI : ∀ f, ‖I f‖ = ‖f‖)
    (hPI : ∀ f g, ⟪P f, g⟫ = ⟪f, I g⟫) (hR : ∀ f, P (R' f) = R (P f))
    (hR' : ∀ f, R' (I f) = I (R f)) (hB : ∀ f, P (B' f) = B (P f))
    (hB' : ∀ f, B' (I f) = I (B f)) (hE : ∀ f, E' f = I (E (P f))) :
    IsSmallTerm ε (adjoint R') (adjoint B') (adjoint E') := by
  obtain ⟨M, hM, h⟩ := h
  simp only [ContinuousLinearMap.adjoint_adjoint] at h
  have h1 {A : X →L[ℝ] X} {A' : X' →L[ℝ] X'} (hA : ∀ f, A' (I f) = I (A f)) (g) :
      P (adjoint A' g) = adjoint A (P g) := ext_inner_right ℝ fun f => by
    rw [hPI, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hPI,
      hA]
  have h2 (g) : adjoint E' g = I (adjoint E (P g)) := ext_inner_right ℝ fun f => by
    rw [ContinuousLinearMap.adjoint_inner_left, hE, ← hPI, real_inner_comm f, ← hPI,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have h3 (f) : P f + B (R (P f)) = P (f + B' (R' f)) := by rw [hadd, hB, hR]
  have h4 (g) : P g + adjoint B (adjoint R (P g)) = P (g + adjoint B' (adjoint R' g)) := by
    rw [hadd, h1 hB', h1 hR']
  refine ⟨M, hM, fun g => ⟨?_, fun f => ?_⟩⟩
  · rw [h2, hI, h1 hR']
    refine (h (P g)).1.trans ?_
    rw [h4, ← h1 hR']
    gcongr <;> exact hP _
  · rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint, h2,
      real_inner_comm, ← hPI, real_inner_comm, hR, h1 hR']
    refine ((h (P g)).2 (P f)).trans ?_
    rw [h3, h4, ← hR, ← h1 hR']
    gcongr <;> exact hP _

section Summand

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {β δ : H →L[ℝ] H} {β' δ' : H' →L[ℝ] H'} {ε : ℝ}

omit [CompleteSpace H] [CompleteSpace H'] in
private theorem norm_sq_eq (f : SquarePaths (WithLp 2 (H × H'))) : ‖f‖ ^ 2 =
    ‖(lpProd H H' volume f).1‖ ^ 2 + ‖(lpProd H H' volume f).2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_add_inner_lpProd f f

omit [CompleteSpace H] in
private theorem zero_compLpL (f : SquarePaths H) : (0 : H →L[ℝ] H).compLpL 2 volume f = 0 := by
  simpa using DFunLike.congr_fun (ContinuousLinearMap.add_compLpL (p := 2) (μ := volume)
    (0 : H →L[ℝ] H) 0) f

/-- **Small terms of the first summand.** -/
theorem IsSmallTerm.fst
    (h : IsSmallTerm ε (adjoint R) (adjoint (β.compLpL 2 volume)) (adjoint (δ.compLpL 2 volume)))
    (hε : 0 ≤ ε) :
    IsSmallTerm ε (adjoint (greenSum R R')) (adjoint ((termSum β β').compLpL 2 volume))
      (adjoint ((termSum δ (0 : H' →L[ℝ] H')).compLpL 2 volume)) := by
  have h1 (f : SquarePaths H) : lpProd H H' volume ((lpProd H H' volume).symm (f, 0)) = (f, 0) :=
    (lpProd H H' volume).apply_symm_apply _
  refine h.of_part hε (P := fun f => (lpProd H H' volume f).1)
    (I := fun f => (lpProd H H' volume).symm (f, 0)) (fun f g => by rw [map_add]; rfl)
    (fun f => ?_) (fun f => ?_) (fun f g => ?_) (fun f => ?_) (fun f => ?_) (fun f => ?_)
    (fun f => ?_) fun f => ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, h1, norm_zero]
    ring
  · rw [inner_eq_add_inner_lpProd, h1, inner_zero_right, add_zero]
  · rw [lpProd_greenSum]
    rfl
  · rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_greenSum, h1]
    exact Prod.ext rfl (map_zero R')
  · rw [lpProd_compLpL_termSum]
  · rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_compLpL_termSum, h1]
    exact Prod.ext rfl (map_zero (β'.compLpL 2 volume))
  · rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_compLpL_termSum]
    exact Prod.ext rfl (zero_compLpL _)

/-- **Small terms of the second summand.** -/
theorem IsSmallTerm.snd
    (h : IsSmallTerm ε (adjoint R') (adjoint (β'.compLpL 2 volume)) (adjoint (δ'.compLpL 2 volume)))
    (hε : 0 ≤ ε) :
    IsSmallTerm ε (adjoint (greenSum R R')) (adjoint ((termSum β β').compLpL 2 volume))
      (adjoint ((termSum (0 : H →L[ℝ] H) δ').compLpL 2 volume)) := by
  have h1 (f : SquarePaths H') : lpProd H H' volume ((lpProd H H' volume).symm (0, f)) = (0, f) :=
    (lpProd H H' volume).apply_symm_apply _
  refine h.of_part hε (P := fun f => (lpProd H H' volume f).2)
    (I := fun f => (lpProd H H' volume).symm (0, f)) (fun f g => by rw [map_add]; rfl)
    (fun f => ?_) (fun f => ?_) (fun f g => ?_) (fun f => ?_) (fun f => ?_) (fun f => ?_)
    (fun f => ?_) fun f => ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, h1, norm_zero]
    ring
  · rw [inner_eq_add_inner_lpProd, h1, inner_zero_right, zero_add]
  · rw [lpProd_greenSum]
    rfl
  · rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_greenSum, h1]
    exact Prod.ext (map_zero R) rfl
  · rw [lpProd_compLpL_termSum]
  · rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_compLpL_termSum, h1]
    exact Prod.ext (map_zero (β.compLpL 2 volume)) rfl
  · rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_compLpL_termSum]
    exact Prod.ext (zero_compLpL _) rfl

end Summand

/-- **Static operators** stay bounded below with small terms. -/
theorem exists_norm_le_add_smul {K : ℝ} (hK : 0 ≤ K) : ∃ ε > 0, ∀ {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {R : PathOperator H}
    {β δ : H →L[ℝ] H}, (greenOperator R (.const ℝ β)).IsInvertible →
    (∀ f, ‖R f‖ ≤ K * ‖greenOperator R (.const ℝ β) f‖) →
    IsSmallTerm ε (adjoint R) (adjoint (β.compLpL 2 volume)) (adjoint (δ.compLpL 2 volume)) →
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ f,
      ‖R f‖ ≤ (2 * K + 1) * ‖greenOperator R (.const ℝ (β + θ • δ)) f‖ := by
  obtain ⟨ε, hε, h⟩ := exists_norm_le_of_isSmallTerm.{u} hK
  refine ⟨ε, hε, fun {H} _ _ _ {R β δ} hi h1 h2 θ hθ f => ?_⟩
  have h3 (γ : H →L[ℝ] H) : greenOperator R (.const ℝ γ) = .id ℝ _ + γ.compLpL 2 volume ∘L R :=
    ContinuousLinearMap.ext fun f => congrArg (f + ·) (fibreMul_const γ (R f))
  rw [h3] at hi h1 ⊢
  rw [ContinuousLinearMap.add_compLpL, ContinuousLinearMap.smul_compLpL]
  exact h hi h1 h2 θ hθ f

/-- The operator `1 + β R` is nearly complex linear: it differs from its conjugate by a term that is
bounded by `K` after `R`, up to the operator itself, and this is so for the adjoint operators. -/
structure IsNearlyLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : ℝ) (R : PathOperator H) (J C β : H →L[ℝ] H) : Prop where
  norm_le (f : SquarePaths H) : ‖(β - conjugateTerm J C β).compLpL 2 volume (R f)‖ ≤
    K * ‖R f‖ + ‖greenOperator R (.const ℝ β) f‖
  norm_adjoint_le (g : SquarePaths H) :
    ‖(adjoint (β - conjugateTerm J C β)).compLpL 2 volume (adjoint R g)‖ ≤
      K * ‖adjoint R g‖ + ‖greenOperator (adjoint R) (.const ℝ (adjoint β)) g‖

section Nearly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {K : ℝ}
  {R : PathOperator H} {J C β : H →L[ℝ] H}

private theorem adjoint_compLpL (A : H →L[ℝ] H) :
    (adjoint A).compLpL 2 volume = adjoint (A.compLpL 2 (volume : Measure ℝ)) := by
  have h (A : H →L[ℝ] H) : A.compLpL 2 (volume : Measure ℝ) =
      FloerAnalysis.fibreMul volume 2 (.const ℝ A) :=
    ContinuousLinearMap.ext fun f => (fibreMul_const A f).symm
  rw [h, h, adjoint_fibreMul, adjointTerm_const]

private theorem IsNearlyLinear.norm_apply_le (h : IsNearlyLinear K R J C β) (f : SquarePaths H) :
    ‖(β - conjugateTerm J C β).compLpL 2 volume (R f)‖ ≤
      K * ‖R f‖ + ‖f + β.compLpL 2 volume (R f)‖ := by
  rw [← fibreMul_const β]
  exact h.norm_le f

private theorem IsNearlyLinear.norm_adjoint_apply_le (h : IsNearlyLinear K R J C β)
    (f : SquarePaths H) : ‖adjoint ((β - conjugateTerm J C β).compLpL 2 volume) (adjoint R f)‖ ≤
      K * ‖adjoint R f‖ + ‖f + adjoint (β.compLpL 2 volume) (adjoint R f)‖ := by
  rw [← adjoint_compLpL, ← adjoint_compLpL, ← fibreMul_const (adjoint β)]
  exact h.norm_adjoint_le f

end Nearly

/-- **Nearly complex linear operators** stay bounded below with small terms while they become
complex linear. -/
theorem exists_norm_le_linearTerm {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {R : PathOperator H}
    {J C β δ : H →L[ℝ] H}, IsComplexFor R J C → (greenOperator R (.const ℝ β)).IsInvertible →
    ‖J‖ ≤ K → IsNearlyLinear K R J C β → (∀ (z : unitInterval) f,
      ‖R f‖ ≤ K * ‖greenOperator R (.const ℝ (linearTerm J C z β)) f‖) →
    IsSmallTerm ε (adjoint R) (adjoint (β.compLpL 2 volume)) (adjoint (δ.compLpL 2 volume)) →
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (z : unitInterval) f, ‖R f‖ ≤
        (2 * K + 1) * ‖greenOperator R (.const ℝ (linearTerm J C z (β + θ • δ))) f‖ := by
  obtain ⟨ε, hε, h⟩ := exists_norm_le_of_isSmallTerm.{u} (C := K) (by linarith)
  obtain ⟨ε', hε', h1, h2⟩ : ∃ ε' > 0, ε' ≤ 1 ∧ 120 * K ^ 9 * ε' ≤ ε := by
    refine ⟨min 1 (ε / (120 * K ^ 9)), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  refine ⟨ε', hε', fun {H} _ _ _ {R J C β δ} hJ hi hJK hβK h3 h4 θ hθ z f => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, J.compLpL 2 (volume : Measure ℝ) = j := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, C.compLpL 2 (volume : Measure ℝ) = c := ⟨_, rfl⟩
  have hjj (f) : j (j f) = -f := hj ▸ hJ.apply_apply f
  have hcj (f) : c (j f) = -j (c f) := by
    rw [← hj, ← hc, compLpL_compLpL, compLpL_compLpL, hJ.comp_comm, neg_compLpL]
  have hcomm (f) : j (R f) - R (j f) = R (c (R f)) := by
    rw [← hj, ← hc]
    exact hJ.comm f
  have hcomp (A B : H →L[ℝ] H) : (A ∘L B).compLpL 2 (volume : Measure ℝ) =
      A.compLpL 2 volume ∘L B.compLpL 2 volume :=
    ContinuousLinearMap.ext fun f => (compLpL_compLpL A B f).symm
  have hconj (γ : H →L[ℝ] H) : (γ - conjugateTerm J C γ).compLpL 2 (volume : Measure ℝ) =
      γ.compLpL 2 volume + j ∘L c + j ∘L γ.compLpL 2 volume ∘L j := by
    rw [conjugateTerm, sub_neg_eq_add, ContinuousLinearMap.add_compLpL,
      ContinuousLinearMap.add_compLpL, hcomp, hcomp, hcomp, hj, hc]
    abel
  have hlin (z : unitInterval) (γ : H →L[ℝ] H) : greenOperator R (.const ℝ (linearTerm J C z γ)) =
      .id ℝ _ + (γ.compLpL 2 volume - (z / 2 : ℝ) •
        (γ.compLpL 2 volume + j ∘L c + j ∘L γ.compLpL 2 volume ∘L j)) ∘L R := by
    have h5 : linearTerm J C z γ = γ + (-(z / 2) : ℝ) • (γ - conjugateTerm J C γ) := by
      rw [linearTerm, lineMap_apply_module']
      module
    rw [← hconj, sub_eq_add_neg, ← neg_smul, ← ContinuousLinearMap.smul_compLpL,
      ← ContinuousLinearMap.add_compLpL, ← h5]
    exact ContinuousLinearMap.ext fun f => congrArg (f + ·) (fibreMul_const _ (R f))
  have h5 := (h4.adjoint_sub_smul (K := K) (y := z / 2) hjj hcomm hcj
    (hj ▸ (ContinuousLinearMap.norm_compLpL_le J).trans hJK)
      (fun f => hconj β ▸ hβK.norm_apply_le f) (fun f => hconj β ▸ hβK.norm_adjoint_apply_le f)
        hε'.le h1 hK ⟨by linarith [z.2.1], by linarith [z.2.2]⟩).mono h2
  have h6 (z : unitInterval) :
      (greenOperator R (.const ℝ (linearTerm J C z β))).IsInvertible := by
    refine isInvertible_of_isBelow (continuous_greenOperator_const continuous_const
      (continuous_linearTerm J C β)) (fun z => ?_) (z₀ := 0) (by rwa [linearTerm_zero]) z
    exact isBelow_id_add_comp dense_univ fun f _ => h3 z f
  have h7 := h6 z
  have h8 := h3 z
  simp only [hlin] at h7 h8 ⊢
  refine (h h7 h8 h5 θ hθ f).trans_eq (congrArg (fun x => (2 * K + 1) * ‖f + x‖) ?_)
  rw [ContinuousLinearMap.add_compLpL, ContinuousLinearMap.smul_compLpL]
  generalize β.compLpL 2 (volume : Measure ℝ) = B
  generalize δ.compLpL 2 (volume : Measure ℝ) = E
  change B (R f) - (z / 2 : ℝ) • (B (R f) + j (c (R f)) + j (B (j (R f)))) +
      θ • (E (R f) - (z / 2 : ℝ) • (E (R f) + j (E (j (R f))))) = B (R f) + θ • E (R f) -
    (z / 2 : ℝ) • (B (R f) + θ • E (R f) + j (c (R f)) + j (B (j (R f)) + θ • E (j (R f))))
  rw [map_add, map_smul]
  module

end FurtherProofs.InstantonKnot
