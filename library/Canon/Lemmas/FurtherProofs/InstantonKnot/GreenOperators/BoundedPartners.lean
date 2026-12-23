/-
Bounded inverses of coupled operators beside each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

/-!
# Bounded inverses of coupled operators beside each other

Two copies of coupled static operators become complex linear beside each other, and all inverses
are bounded.  If small terms are added to both copies, then the inverses are still bounded.

## Main definition

* `FurtherProofs.InstantonKnot.AreBoundedEnds`: static limits with bounded inverses.

## Main results

* `FurtherProofs.InstantonKnot.IsSmallTermWith.sum`: direct sums of small terms.
* `FurtherProofs.InstantonKnot.AreBoundedEnds.exists_of_isSmallTerm`: **small terms** in both
  copies.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open scoped RealInnerProductSpace
open private norm_coupling_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
open private isBelow_greenOperator from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds
open private adjoint_compLpL from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

section Parts

variable {x y x₁ x₂ y₁ y₂ : ℝ}

/-- Products of lengths in the plane. -/
private theorem mul_add_mul_le (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = x₁ ^ 2 + x₂ ^ 2)
    (h' : y ^ 2 = y₁ ^ 2 + y₂ ^ 2) : x₁ * y₁ + x₂ * y₂ ≤ x * y := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (mul_nonneg hx hy))
  rw [mul_pow, h, h']
  linarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]

/-- Sums of lengths in the plane. -/
private theorem le_mul_add_mul {z z₁ z₂ ε M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (h : x ^ 2 = x₁ ^ 2 + x₂ ^ 2) (h' : y ^ 2 = y₁ ^ 2 + y₂ ^ 2) (hz : z ^ 2 = z₁ ^ 2 + z₂ ^ 2)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (h₁ : z₁ ≤ ε * x₁ + M * y₁) (h₂ : z₂ ≤ ε * x₂ + M * y₂) :
    z ≤ ε * x + M * y := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  have h3 := mul_le_mul_of_nonneg_left (mul_add_mul_le hx hy h h') (mul_nonneg hε hM)
  calc z ^ 2 ≤ (ε * x₁ + M * y₁) ^ 2 + (ε * x₂ + M * y₂) ^ 2 := by
        rw [hz]
        gcongr
    _ = ε ^ 2 * (x₁ ^ 2 + x₂ ^ 2) + M ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
        2 * (ε * M * (x₁ * y₁ + x₂ * y₂)) := by ring
    _ ≤ (ε * x + M * y) ^ 2 := by
        rw [← h, ← h']
        linarith

variable {X X₁ X₂ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
  [InnerProductSpace ℝ X₂] [CompleteSpace X₂] {P : X ≃L[ℝ] X₁ × X₂}
  (hP : ∀ f g, ⟪f, g⟫ = ⟪(P f).1, (P g).1⟫ + ⟪(P f).2, (P g).2⟫)
include hP

/-- The adjoints of direct sums. -/
private theorem apply_adjoint {A : X →L[ℝ] X} {A₁ : X₁ →L[ℝ] X₁} {A₂ : X₂ →L[ℝ] X₂}
    (hA : ∀ f, P (A f) = A₁.prodMap A₂ (P f)) (g : X) :
    P (adjoint A g) = (adjoint A₁).prodMap (adjoint A₂) (P g) := by
  refine Prod.ext (ext_inner_right ℝ fun u => ?_) (ext_inner_right ℝ fun u => ?_)
  · have h := ContinuousLinearMap.adjoint_inner_left A (P.symm (u, 0)) g
    rw [hP, hP, hA, P.apply_symm_apply] at h
    simpa [ContinuousLinearMap.adjoint_inner_left] using h
  · have h := ContinuousLinearMap.adjoint_inner_left A (P.symm (0, u)) g
    rw [hP, hP, hA, P.apply_symm_apply] at h
    simpa [ContinuousLinearMap.adjoint_inner_left] using h

/-- Direct sums of small terms with the same bound. -/
private theorem isSmallTermWith_of_parts {R B E : X →L[ℝ] X} {R₁ B₁ E₁ : X₁ →L[ℝ] X₁}
    {R₂ B₂ E₂ : X₂ →L[ℝ] X₂} {ε M : ℝ} (h₁ : IsSmallTermWith ε M R₁ B₁ E₁)
    (h₂ : IsSmallTermWith ε M R₂ B₂ E₂) (hε : 0 ≤ ε) (hR : ∀ f, P (R f) = R₁.prodMap R₂ (P f))
    (hB : ∀ f, P (B f) = B₁.prodMap B₂ (P f)) (hE : ∀ f, P (E f) = E₁.prodMap E₂ (P f)) :
    IsSmallTermWith ε M R B E := by
  have h3 (f : X) : ‖f‖ ^ 2 = ‖(P f).1‖ ^ 2 + ‖(P f).2‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact hP f f
  have h4 (f : X) : P (f + B (R f)) =
      ((P f).1 + B₁ (R₁ (P f).1), (P f).2 + B₂ (R₂ (P f).2)) := by
    rw [map_add, hB, hR]
    rfl
  have h5 (g : X) : P (g + adjoint B (adjoint R g)) = ((P g).1 + adjoint B₁ (adjoint R₁ (P g).1),
      (P g).2 + adjoint B₂ (adjoint R₂ (P g).2)) := by
    rw [map_add, apply_adjoint hP hB, apply_adjoint hP hR]
    rfl
  have h6 (f : X) : ‖R f‖ ^ 2 = ‖R₁ (P f).1‖ ^ 2 + ‖R₂ (P f).2‖ ^ 2 := by
    rw [h3, hR]
    rfl
  have h7 (f : X) := h3 (f + B (R f))
  have h8 (g : X) := h3 (g + adjoint B (adjoint R g))
  simp only [h4, h5] at h7 h8
  have h9 (g : X) : ‖adjoint R g‖ ^ 2 =
      ‖adjoint R₁ (P g).1‖ ^ 2 + ‖adjoint R₂ (P g).2‖ ^ 2 := by
    rw [h3, apply_adjoint hP hR]
    rfl
  have hM : 0 ≤ M := zero_le_one.trans h₁.1
  refine ⟨h₁.1, fun f => ⟨?_, fun g => ?_⟩⟩
  · have h10 := h3 (E (R f))
    rw [hE, hR] at h10
    exact le_mul_add_mul (norm_nonneg _) (norm_nonneg _) hε hM (h7 f) (h6 f) h10 (norm_nonneg _)
      (norm_nonneg _) (h₁.2 _).1 (h₂.2 _).1
  · have h10 : ⟪E (R f), adjoint R g⟫ = ⟪E₁ (R₁ (P f).1), adjoint R₁ (P g).1⟫ +
        ⟪E₂ (R₂ (P f).2), adjoint R₂ (P g).2⟫ := by
      rw [hP, hE, hR, apply_adjoint hP hR]
      rfl
    have n1 := norm_nonneg (R f)
    have n2 := norm_nonneg (f + B (R f))
    have n3 := norm_nonneg (adjoint R g)
    have n4 := norm_nonneg (g + adjoint B (adjoint R g))
    have e1 := mul_add_mul_le n1 n3 (h6 f) (h9 g)
    have e2 := mul_add_mul_le n1 n4 (h6 f) (h8 g)
    have e3 := mul_add_mul_le n2 n3 (h7 f) (h9 g)
    have e4 := mul_add_mul_le n2 n4 (h7 f) (h8 g)
    rw [h10]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hM).trans ?_
    rw [mul_add]
    refine (add_le_add ((h₁.2 _).2 _) ((h₂.2 _).2 _)).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε
    linarith

end Parts

section Sum

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {β δ : H →L[ℝ] H} {β' δ' : H' →L[ℝ] H'} {ε M : ℝ}

/-- **Direct sums** of small terms with the same bound are small. -/
theorem IsSmallTermWith.sum (h : IsSmallTermWith ε M (adjoint R) (adjoint (β.compLpL 2 volume))
      (adjoint (δ.compLpL 2 volume)))
    (h' : IsSmallTermWith ε M (adjoint R') (adjoint (β'.compLpL 2 volume))
      (adjoint (δ'.compLpL 2 volume))) (hε : 0 ≤ ε) :
    IsSmallTermWith ε M (adjoint (greenSum R R')) (adjoint ((termSum β β').compLpL 2 volume))
      (adjoint ((termSum δ δ').compLpL 2 volume)) :=
  isSmallTermWith_of_parts inner_eq_add_inner_lpProd h h' hε
    (apply_adjoint inner_eq_add_inner_lpProd lpProd_greenSum)
    (apply_adjoint inner_eq_add_inner_lpProd (lpProd_compLpL_termSum β β'))
    (apply_adjoint inner_eq_add_inner_lpProd (lpProd_compLpL_termSum δ δ'))

omit [CompleteSpace H] [CompleteSpace H'] in
private theorem termSum_add (β γ : H →L[ℝ] H) (β' γ' : H' →L[ℝ] H') :
    termSum (β + γ) (β' + γ') = termSum β β' + termSum γ γ' :=
  rfl

omit [CompleteSpace H] [CompleteSpace H'] in
private theorem norm_termSum_le {K : ℝ} (h : ‖β‖ ≤ K) (h' : ‖β'‖ ≤ K) : ‖termSum β β'‖ ≤ K := by
  have hK := (norm_nonneg β).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h1 : ‖termSum β β' x‖ ^ 2 = ‖β x.fst‖ ^ 2 + ‖β' x.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [h1, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add, ← mul_pow, ← mul_pow]
  gcongr
  exacts [β.le_of_opNorm_le h _, β'.le_of_opNorm_le h' _]

end Sum

section Coupled

variable {H S : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] {R₁ : PathOperator H}
  {R₂ : PathOperator S} {s : CoupledEnd H S} {δ : S →L[ℝ] S} {ε K M κ : ℝ}

private theorem path_eq_add (z : unitInterval) :
    s.path κ z = s.path κ 0 + (z * κ : ℝ) • coupling s.n s.n' := by
  rw [CoupledEnd.path_zero]
  rfl

/-- A term of the second operator is a term of the coupled operators. -/
private theorem path_add (z : unitInterval) : CoupledEnd.path { s with β₂ := s.β₂ + δ } κ z =
    s.path κ z + termSum 0 (adjoint δ) := by
  have h1 := termSum_add s.β₁ 0 (adjoint s.β₂) (adjoint δ)
  rw [add_zero] at h1
  rw [CoupledEnd.path, CoupledEnd.path, map_add, h1]
  abel

private theorem norm_smul_coupling_le (hκ : 0 ≤ κ) (h : κ * (‖s.n‖ + ‖s.n'‖) ≤ K)
    (z : unitInterval) : ‖(z * κ : ℝ) • coupling s.n s.n'‖ ≤ K := by
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg z.2.1 hκ)]
  calc z * κ * ‖coupling s.n s.n'‖ ≤ 1 * κ * (‖s.n‖ + ‖s.n'‖) := by
        gcongr
        exacts [z.2.2, norm_coupling_le _ _]
    _ ≤ K := by rwa [one_mul]

/-- Coupled static operators are invertible if their inverses are bounded. -/
private theorem isInvertible_path (h₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (h₂ : (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible)
    (h : ∀ (z : unitInterval) f, ‖greenSum R₁ (adjoint R₂) f‖ ≤
      K * ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z)) f‖)
    (z : unitInterval) :
    (greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z))).IsInvertible := by
  have h3 := isInvertible_greenOperator_adjoint h₂
  rw [adjointTerm_const] at h3
  refine isInvertible_of_isBelow (T := fun z => greenOperator (greenSum R₁ (adjoint R₂))
    (.const ℝ (s.path κ z))) (continuous_greenOperator_const continuous_const
      (continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const)))
    (fun z => isBelow_greenOperator (h z)) (z₀ := 0) ?_ z
  rw [CoupledEnd.path_zero]
  exact isInvertible_greenOperator_termSum h₁ h3

/-- Small terms of the second operator are small for the direct sum. -/
private theorem isSmallTermWith_path
    (h : IsSmallTermWith ε M R₂ (s.β₂.compLpL 2 volume) (δ.compLpL 2 volume)) (hε : 0 ≤ ε) :
    IsSmallTermWith ε M (adjoint (greenSum R₁ (adjoint R₂)))
      (adjoint ((s.path κ 0).compLpL 2 volume))
      (adjoint ((termSum (0 : H →L[ℝ] H) (adjoint δ)).compLpL 2 volume)) := by
  have h0 : (0 : H →L[ℝ] H).compLpL 2 (volume : Measure ℝ) = 0 := by
    simpa using ContinuousLinearMap.add_compLpL (p := 2) (μ := (volume : Measure ℝ))
      (0 : H →L[ℝ] H) 0
  have hM : 0 ≤ M := zero_le_one.trans h.1
  rw [CoupledEnd.path_zero]
  refine IsSmallTermWith.sum ⟨h.1, fun f => ?_⟩ ?_ hε
  · rw [h0, map_zero, zero_apply, norm_zero]
    refine ⟨by positivity, fun g => ?_⟩
    rw [inner_zero_left, abs_zero, mul_zero]
    positivity
  · rwa [adjoint_compLpL, adjoint_compLpL, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- Small terms in both copies are small for the coupled operators beside each other. -/
private theorem isSmallTerm_copies {H' S' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S']
    {R₁' : PathOperator H'} {R₂' : PathOperator S'} {s' : CoupledEnd H' S'} {δ' : S' →L[ℝ] S'}
    (hκ : 0 ≤ κ) (hn : κ * (‖s.n‖ + ‖s.n'‖) ≤ K) (hn' : κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K)
    (h : IsSmallTermWith ε M R₂ (s.β₂.compLpL 2 volume) (δ.compLpL 2 volume))
    (h' : IsSmallTermWith ε M R₂' (s'.β₂.compLpL 2 volume) (δ'.compLpL 2 volume)) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hK : 0 ≤ K) :
    IsSmallTerm ((1 + K) ^ 3 * ε) (adjoint (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')))
      (adjoint ((termSum (s.path κ 1) (s'.path κ 1)).compLpL 2 volume))
      (adjoint ((termSum (termSum (0 : H →L[ℝ] H) (adjoint δ))
        (termSum (0 : H' →L[ℝ] H') (adjoint δ'))).compLpL 2 volume)) := by
  have h3 := IsSmallTerm.add ⟨M, (isSmallTermWith_path (R₁ := R₁) (κ := κ) h hε).sum
    (isSmallTermWith_path (R₁ := R₁') (κ := κ) h' hε) hε⟩ hε hε1 hK
    (Y := adjoint ((termSum (((1 : unitInterval) * κ : ℝ) • coupling s.n s.n')
      (((1 : unitInterval) * κ : ℝ) • coupling s'.n s'.n')).compLpL 2 volume)) (by
        rw [LinearIsometryEquiv.norm_map]
        exact (ContinuousLinearMap.norm_compLpL_le _).trans
          (norm_termSum_le (norm_smul_coupling_le hκ hn 1) (norm_smul_coupling_le hκ hn' 1)))
  rwa [← map_add, ← ContinuousLinearMap.add_compLpL, ← termSum_add, ← path_eq_add,
    ← path_eq_add] at h3

end Coupled

/-- Coupled static operators stay bounded below if a small term is added to the second one. -/
private theorem exists_norm_le_path {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H S : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] {R₁ : PathOperator H} {R₂ : PathOperator S} {κ : ℝ}
    {s : CoupledEnd H S} {δ : S →L[ℝ] S}, 0 ≤ κ → (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible →
    (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible → κ * (‖s.n‖ + ‖s.n'‖) ≤ K →
    (∀ (z : unitInterval) f, ‖greenSum R₁ (adjoint R₂) f‖ ≤
      K * ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z)) f‖) →
    IsSmallTerm ε R₂ (s.β₂.compLpL 2 volume) (δ.compLpL 2 volume) →
    ∀ (z : unitInterval) f, ‖greenSum R₁ (adjoint R₂) f‖ ≤
      (2 * K + 1) * ‖greenOperator (greenSum R₁ (adjoint R₂))
        (.const ℝ (CoupledEnd.path { s with β₂ := s.β₂ + δ } κ z)) f‖ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_add_smul.{u} (K := K) (by linarith)
  obtain ⟨ε, hε, hε1, h2⟩ : ∃ ε > 0, ε ≤ 1 ∧ (1 + K) ^ 3 * ε ≤ ε₁ := by
    refine ⟨min 1 (ε₁ / (1 + K) ^ 3), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  refine ⟨ε, hε, ?_⟩
  intro H S _ _ _ _ _ _ R₁ R₂ κ s δ hκ i₁ i₂ hn h ⟨M, hδ⟩ z f
  have h3 := IsSmallTerm.add ⟨M, isSmallTermWith_path (R₁ := R₁) (κ := κ) hδ hε.le⟩ hε.le hε1
    (by linarith : 0 ≤ K) (Y := adjoint (((z * κ : ℝ) • coupling s.n s.n').compLpL 2 volume)) (by
      rw [LinearIsometryEquiv.norm_map]
      exact (ContinuousLinearMap.norm_compLpL_le _).trans (norm_smul_coupling_le hκ hn z))
  rw [← map_add, ← ContinuousLinearMap.add_compLpL, ← path_eq_add] at h3
  have h4 := h1 (isInvertible_path i₁ i₂ h z) (h z) (h3.mono h2) 1 (right_mem_Icc.2 zero_le_one) f
  rwa [one_smul, ← path_add] at h4

/-- The coupled static operators with the limits `s` and `s'` have inverses that are bounded by `K`
after the Green operators, and this is so while they become complex linear beside each other. -/
structure AreBoundedEnds {H S H' S' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S']
    [InnerProductSpace ℝ S'] [CompleteSpace S'] (K : ℝ) (R : PathOperator H) (G : PathOperator S)
    (R' : PathOperator H') (G' : PathOperator S') (J C : Copies H S H' S' →L[ℝ] Copies H S H' S')
    (κ : ℝ) (s : CoupledEnd H S) (s' : CoupledEnd H' S') : Prop where
  norm_le_fst (z : unitInterval) (f : SquarePaths (WithLp 2 (H × S))) : ‖greenSum R G f‖ ≤
    K * ‖greenOperator (greenSum R G) (.const ℝ (s.path κ z)) f‖
  norm_le_snd (z : unitInterval) (f : SquarePaths (WithLp 2 (H' × S'))) : ‖greenSum R' G' f‖ ≤
    K * ‖greenOperator (greenSum R' G') (.const ℝ (s'.path κ z)) f‖
  norm_le_linearTerm (z : unitInterval) (f : SquarePaths (Copies H S H' S')) :
    ‖copiesGreen R G R' G' f‖ ≤ K * ‖greenOperator (copiesGreen R G R' G')
      (.const ℝ (linearTerm J C z (termSum (s.path κ 1) (s'.path κ 1)))) f‖

/-- **Small terms** in both copies: the inverses are still bounded. -/
theorem AreBoundedEnds.exists_of_isSmallTerm {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0,
    ∀ {H S H' S' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
      [CompleteSpace S'] {R₁ : PathOperator H} {R₂ : PathOperator S} {R₁' : PathOperator H'}
      {R₂' : PathOperator S'} {M : ℝ} {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {κ : ℝ}
      {s : CoupledEnd H S} {s' : CoupledEnd H' S'} {δ : S →L[ℝ] S} {δ' : S' →L[ℝ] S'},
    IsComplexFor (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C → ‖J‖ ≤ K → 0 ≤ κ →
    (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible →
    (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible →
    (greenOperator R₁' (.const ℝ s'.β₁)).IsInvertible →
    (greenOperator R₂' (.const ℝ s'.β₂)).IsInvertible →
    κ * (‖s.n‖ + ‖s.n'‖) ≤ K → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K →
    IsNearlyLinear K (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C
      (termSum (s.path κ 1) (s'.path κ 1)) →
    AreBoundedEnds K R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ s s' →
    IsSmallTermWith ε M R₂ (s.β₂.compLpL 2 volume) (δ.compLpL 2 volume) →
    IsSmallTermWith ε M R₂' (s'.β₂.compLpL 2 volume) (δ'.compLpL 2 volume) →
      AreBoundedEnds (2 * K + 1) R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ
        { s with β₂ := s.β₂ + δ } { s' with β₂ := s'.β₂ + δ' } := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_path.{u} hK
  obtain ⟨ε₂, hε₂, h2⟩ := exists_norm_le_linearTerm.{u} hK
  obtain ⟨ε, hε, hε1, e1, e2⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ ε₁ ∧ (1 + K) ^ 3 * ε ≤ ε₂ := by
    refine ⟨min 1 (min ε₁ (ε₂ / (1 + K) ^ 3)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀' (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro H S H' S' _ _ _ _ _ _ _ _ _ _ _ _ R₁ R₂ R₁' R₂' M J C κ s s' δ δ' hJ hJK hκ i₁ i₂ i₁' i₂'
    hn hn' hC hs hδ hδ'
  refine ⟨h1 hκ i₁ i₂ hn hs.norm_le_fst (.mono ⟨M, hδ⟩ e1),
    h1 hκ i₁' i₂' hn' hs.norm_le_snd (.mono ⟨M, hδ'⟩ e1), fun z f => ?_⟩
  have h4 := h2 hJ (isInvertible_greenOperator_termSum (isInvertible_path i₁ i₂ hs.norm_le_fst 1)
    (isInvertible_path i₁' i₂' hs.norm_le_snd 1)) hJK hC hs.norm_le_linearTerm
      ((isSmallTerm_copies hκ hn hn' hδ hδ' hε.le hε1 (by linarith)).mono e2) 1
        (right_mem_Icc.2 zero_le_one) z f
  rwa [one_smul, ← termSum_add, ← path_add, ← path_add] at h4

end FurtherProofs.InstantonKnot
