/-
Static ends of coupled operators with small terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms

/-!
# Static ends with small terms

Let the coupled operators with the static limits `s` have bounded inverses, also while they become
complex linear beside a static operator.  If a small term is added to the second operator, then they
are still invertible.

## Main definition

* `FurtherProofs.InstantonKnot.IsBoundedEnd`: static limits with bounded inverses.

## Main results

* `FurtherProofs.InstantonKnot.IsBoundedEnd.isLinearEnd`: they become complex linear.
* `FurtherProofs.InstantonKnot.exists_isLinearEnd_of_isSmallTerm`: **ends with small terms** do
  so, too.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open AffineMap (lineMap lineMap_apply_module')
open scoped RealInnerProductSpace
open private norm_coupling_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
open private norm_sq_eq adjoint_compLpL from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u v

/-- Static operators which become complex linear. -/
private theorem linearised_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} {J C β : H →L[ℝ] H} (hJ : IsComplexFor R J C) (z : unitInterval) :
    linearised R J C z (withoutBorder (greenOperator R (.const ℝ β))) =
      withoutBorder (greenOperator R (.const ℝ (linearTerm J C z β))) := by
  have h1 := hJ.comp_greenOperator_comp (b := .const ℝ β) (b' := .const ℝ (conjugateTerm J C β))
    fun _ => rfl
  have h2 : greenOperator R (.const ℝ (linearTerm J C z β)) = lineMap (greenOperator R (.const ℝ β))
      (greenOperator R (.const ℝ (conjugateTerm J C β))) (z / 2 : ℝ) := by
    rw [← greenOperator_lineMap]
    exact congrArg (greenOperator R) (BoundedContinuousFunction.ext fun _ => rfl)
  refine eq_of_corner_eq ?_
  rw [corner_linearised, h2]
  exact congrArg (fun T => lineMap (greenOperator R (.const ℝ β)) T (z / 2 : ℝ))
    (neg_eq_iff_eq_neg.2 h1)

/-- Operators `1 + β R` are bounded below if this is so after `R`. -/
private theorem isBelow_greenOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {R : PathOperator H} {β : H →L[ℝ] H} {K : ℝ}
    (h : ∀ f, ‖R f‖ ≤ K * ‖greenOperator R (.const ℝ β) f‖) :
    IsBelow (greenOperator R (.const ℝ β)) :=
  isBelow_id_add_comp dense_univ fun f _ => h f

private theorem isBelow_withoutBorder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E →L[ℝ] F} (h : IsBelow K) :
    IsBelow (withoutBorder K) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
  exact (h x.1).trans (le_max_left _ _)

section Sum

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

private theorem termSum_add_smul_fst (β δ : H →L[ℝ] H) (β' : H' →L[ℝ] H') (θ : ℝ) :
    termSum (β + θ • δ) β' = termSum β β' + θ • termSum δ 0 :=
  ContinuousLinearMap.ext fun x => (WithLp.prodContinuousLinearEquiv 2 ℝ H H').injective <|
    Prod.ext rfl (by simp [termSum])

private theorem termSum_add_smul_snd (β : H →L[ℝ] H) (β' δ' : H' →L[ℝ] H') (θ : ℝ) :
    termSum β (β' + θ • δ') = termSum β β' + θ • termSum 0 δ' :=
  ContinuousLinearMap.ext fun x => (WithLp.prodContinuousLinearEquiv 2 ℝ H H').injective <|
    Prod.ext (by simp [termSum]) rfl

private theorem norm_eq_of_lpProd {f : SquarePaths (WithLp 2 (H × H'))} {g : SquarePaths H'}
    (h : lpProd H H' volume f = (0, g)) : ‖f‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, h, norm_zero]
  ring

end Sum

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type v}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- The coupled static operators with the limits `s` have inverses that are bounded by `K` after the
Green operators.  In the end they become complex linear beside the static operator `1 + β' R'`, and
this is so for them all the time. -/
structure IsBoundedEnd (K : ℝ) (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (R' : PathOperator H')
    (J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')) (κ : ℝ)
    (s : CoupledEnd H₁ H₂) (β' : H' →L[ℝ] H') : Prop where
  isInvertible_fst : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible
  isInvertible_snd : (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible
  norm_coupling_le : κ * (‖s.n‖ + ‖s.n'‖) ≤ K
  norm_le (z : unitInterval) (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ‖greenSum R₁ (adjoint R₂) f‖ ≤
      K * ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z)) f‖
  isNearlyLinear :
    IsNearlyLinear K (greenSum (greenSum R₁ (adjoint R₂)) R') J C (termSum (s.path κ 1) β')
  norm_le_linearTerm (z : unitInterval) (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H'))) :
    ‖greenSum (greenSum R₁ (adjoint R₂)) R' f‖ ≤ K * ‖greenOperator (greenSum (greenSum R₁
      (adjoint R₂)) R') (.const ℝ (linearTerm J C z (termSum (s.path κ 1) β'))) f‖

variable {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R' : PathOperator H'} {κ K : ℝ}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {s : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'}

/-- Ends become complex linear if their operators have bounded inverses. -/
private theorem isLinearEnd_of_forall
    (hJ : IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C) (hκ : 0 < κ)
    (h : ∀ (z : unitInterval) f, ‖greenSum R₁ (adjoint R₂) f‖ ≤
      K * ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z)) f‖)
    (h' : ∀ (z : unitInterval) f, ‖greenSum (greenSum R₁ (adjoint R₂)) R' f‖ ≤
      K * ‖greenOperator (greenSum (greenSum R₁ (adjoint R₂)) R')
        (.const ℝ (linearTerm J C z (termSum (s.path κ 1) β'))) f‖) :
    IsLinearEnd R₁ R₂ R' J C κ s β' where
  isBelow z hz := by
    obtain ⟨w, hw⟩ : ∃ w : unitInterval, (w * κ : ℝ) = z :=
      ⟨⟨z / κ, by have := hz.1; positivity, (div_le_one hκ).2 hz.2⟩, div_mul_cancel₀ _ hκ.ne'⟩
    have h1 := isBelow_greenOperator (h w)
    rwa [CoupledEnd.path, hw, greenOperator_coupling] at h1
  isLinearBeside z := by
    rw [← greenOperator_coupling, ← CoupledEnd.path_one, greenTogether_withoutBorder,
      linearised_const hJ]
    exact isBelow_withoutBorder (isBelow_greenOperator (h' z))

/-- Ends with bounded inverses **become complex linear.** -/
theorem IsBoundedEnd.isLinearEnd (h : IsBoundedEnd K R₁ R₂ R' J C κ s β')
    (hJ : IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C) (hκ : 0 < κ) :
    IsLinearEnd R₁ R₂ R' J C κ s β' :=
  isLinearEnd_of_forall hJ hκ h.norm_le h.norm_le_linearTerm

/-- **Ends with small terms** become complex linear, too. -/
theorem exists_isLinearEnd_of_isSmallTerm {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type v} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {R' : PathOperator H'} {κ : ℝ}
    {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
    {s : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} {δ : H₂ →L[ℝ] H₂},
    IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C → ‖J‖ ≤ K → 0 < κ →
    (greenOperator R' (.const ℝ β')).IsInvertible → IsBoundedEnd K R₁ R₂ R' J C κ s β' →
    IsSmallTerm ε R₂ (s.β₂.compLpL 2 volume) (δ.compLpL 2 volume) →
    ∀ θ ∈ Icc (0 : ℝ) 1, (greenOperator R₂ (.const ℝ (s.β₂ + θ • δ))).IsInvertible ∧
      IsLinearEnd R₁ R₂ R' J C κ { s with β₂ := s.β₂ + θ • δ } β' := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_add_smul.{u} (K := K) (by linarith)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_norm_le_linearTerm.{max u v} hK
  have hK3 : 1 ≤ (1 + K) ^ 3 := one_le_pow₀ (by linarith)
  obtain ⟨ε, hε, hε1, e1, e2⟩ : ∃ ε > 0, ε ≤ 1 ∧ (1 + K) ^ 3 * ε ≤ ε₁ ∧ (1 + K) ^ 3 * ε ≤ ε₂ := by
    refine ⟨min 1 (min ε₁ ε₂ / (1 + K) ^ 3), by positivity, min_le_left _ _, ?_, ?_⟩ <;>
      rw [← le_div_iff₀' (by positivity)] <;> refine (min_le_right _ _).trans ?_ <;> gcongr
    exacts [min_le_left _ _, min_le_right _ _]
  refine ⟨ε, hε, ?_⟩
  intro H₁ H₂ _ _ _ _ _ _ H' _ _ _ R₁ R₂ R' κ J C s β' δ hJ hJK hκ hi' hs hδ θ hθ
  have h3 : ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) fun _ => β' :=
    (hs.isLinearEnd hJ hκ).arePartnerPaths hκ hs.isInvertible_fst hs.isInvertible_snd
      continuous_const fun _ => hi'
  replace hδ : IsSmallTerm ε (adjoint (adjoint R₂)) (adjoint ((adjoint s.β₂).compLpL 2 volume))
      (adjoint ((adjoint δ).compLpL 2 volume)) := by
    rwa [adjoint_compLpL, adjoint_compLpL, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
  -- small terms of the coupled operators
  have h4 (z : unitInterval) : IsSmallTerm ((1 + K) ^ 3 * ε) (adjoint (greenSum R₁ (adjoint R₂)))
      (adjoint ((s.path κ z).compLpL 2 volume))
      (adjoint ((termSum (0 : H₁ →L[ℝ] H₁) (adjoint δ)).compLpL 2 volume)) := by
    have h5 := (hδ.snd (R := R₁) (β := s.β₁) hε.le).add hε.le hε1 (by linarith : 0 ≤ K)
      (Y := adjoint (((z * κ : ℝ) • coupling s.n s.n').compLpL 2 volume)) ?_
    · rwa [← map_add, ← ContinuousLinearMap.add_compLpL] at h5
    · rw [LinearIsometryEquiv.norm_map]
      refine (ContinuousLinearMap.norm_compLpL_le _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg z.2.1 hκ.le)]
      calc z * κ * ‖coupling s.n s.n'‖ ≤ 1 * κ * (‖s.n‖ + ‖s.n'‖) := by
            gcongr
            exacts [z.2.2, norm_coupling_le _ _]
        _ ≤ K := by rw [one_mul]; exact hs.norm_coupling_le
  have h5 (z : unitInterval) : CoupledEnd.path { s with β₂ := s.β₂ + θ • δ } κ z =
      s.path κ z + θ • termSum (0 : H₁ →L[ℝ] H₁) (adjoint δ) := by
    rw [CoupledEnd.path, CoupledEnd.path, map_add, map_smul, termSum_add_smul_snd]
    abel
  refine ⟨?_, isLinearEnd_of_forall (K := 2 * K + 1) hJ hκ (fun z f => ?_) fun z f => ?_⟩
  · have h6 (g : SquarePaths H₂) : ‖adjoint R₂ g‖ ≤
        K * ‖greenOperator (adjoint R₂) (.const ℝ (adjoint s.β₂)) g‖ := by
      obtain ⟨f, hf⟩ := (lpProd H₁ H₂ (volume : Measure ℝ)).surjective (0, g)
      have h7 := lpProd_greenSum (R := R₁) (R' := adjoint R₂) f
      have h8 := lpProd_greenOperator (R := R₁) (R' := adjoint R₂) (b := .const ℝ s.β₁)
        (b' := .const ℝ (adjoint s.β₂)) (c := .const ℝ (termSum s.β₁ (adjoint s.β₂)))
          (fun _ => rfl) f
      rw [hf] at h7 h8
      have h9 := hs.norm_le 0 f
      rwa [CoupledEnd.path_zero, norm_eq_of_lpProd (h7.trans (Prod.ext (map_zero R₁) rfl)),
        norm_eq_of_lpProd (h8.trans (Prod.ext (map_zero (greenOperator R₁ _)) rfl))] at h9
    have h7 : (greenOperator (adjoint R₂) (.const ℝ (adjoint s.β₂))).IsInvertible := by
      rw [← adjointTerm_const]
      exact isInvertible_greenOperator_adjoint hs.isInvertible_snd
    have h8 := isInvertible_of_isBelow (T := fun w : unitInterval => greenOperator (adjoint R₂)
      (.const ℝ (adjoint s.β₂ + (w : ℝ) • adjoint δ))) (continuous_greenOperator_const
        continuous_const (by fun_prop)) (fun w => isBelow_greenOperator
          (h1 h7 h6 (hδ.mono ((le_mul_of_one_le_left hε.le hK3).trans e1)) w w.2)) (z₀ := 0)
            (by simpa using h7) ⟨θ, hθ⟩
    have h9 := isInvertible_greenOperator_adjoint h8
    rwa [ContinuousLinearMap.adjoint_adjoint, adjointTerm_const, map_add, map_smul,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h9
  · rw [h5]
    exact h1 (h3.isInvertible_fst z) (hs.norm_le z) ((h4 z).mono e1) θ hθ f
  · rw [h5, termSum_add_smul_fst]
    exact h2 hJ (isInvertible_greenOperator_termSum (h3.isInvertible_fst 1) hi') hJK
      hs.isNearlyLinear hs.norm_le_linearTerm
      (((h4 1).fst (by positivity)).mono e2) θ hθ z f

end FurtherProofs.InstantonKnot
