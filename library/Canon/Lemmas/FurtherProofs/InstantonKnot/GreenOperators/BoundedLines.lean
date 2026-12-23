/-
The ends of coupled operators with bounded inverses.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LimitBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

/-!
# The ends of coupled operators with bounded inverses

Let coupled operators over a line have bounded inverses, also while they become complex linear
beside a static operator.  Then this is so for the coupled static operators at both ends of the
line, with a bound that depends on the given one alone.

## Main result

* `FurtherProofs.InstantonKnot.IsCoupledLine.isBoundedEnd`: **ends with bounded inverses.**
-/

open MeasureTheory Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction
open private path_eq_lineMap corner_fst_mem corner_snd_mem from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
open private norm_sq_eq from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

section Sum

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

private theorem norm_fst_le (f : SquarePaths (WithLp 2 (H × H'))) :
    ‖(lpProd H H' volume f).1‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem norm_snd_le (f : SquarePaths (WithLp 2 (H × H'))) :
    ‖(lpProd H H' volume f).2‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem norm_le_add (f : SquarePaths (WithLp 2 (H × H'))) :
    ‖f‖ ≤ ‖(lpProd H H' volume f).1‖ + ‖(lpProd H H' volume f).2‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq]
  nlinarith [norm_nonneg (lpProd H H' volume f).1, norm_nonneg (lpProd H H' volume f).2]

variable [CompleteSpace H] [CompleteSpace H']

/-- Bounds of the second unknown by constant operators. -/
private theorem norm_apply_snd_le {R : PathOperator H} {R' : PathOperator H'} (hR : IsGreen R)
    (hR' : IsGreen R') {σ : ℝ} (hσ : σ * σ = 1)
    {β₀ β₁ : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {T : PathOperator (WithLp 2 (H × H'))}
    (hT : T ∈ greenHull σ (greenSum R R') β₀ β₁) {C : ℝ}
    (h : ∀ f, ‖R' (lpProd H H' volume f).2‖ ≤ C * ‖T f‖) (f : SquarePaths (WithLp 2 (H × H'))) :
    ‖R' (lpProd H H' volume f).2‖ ≤ C * ‖greenOperator (greenSum R R') (.const ℝ β₀) f‖ ∧
      ‖R' (lpProd H H' volume f).2‖ ≤ C * ‖greenOperator (greenSum R R') (.const ℝ β₁) f‖ :=
  (hR.sum hR').norm_le_of_mem_greenHull hσ hT (B := fun f => R' (lpProd H H' volume f).2)
    (fun c f => by
      rw [movePath_apply, lpProd_cutPath]
      exact (congrArg norm (hR'.apply_movePath c _)).trans ((movePath c).norm_map _)) h f

/-- Bounds by constant operators which become complex linear. -/
private theorem norm_le_linearTerm {R : PathOperator H} {R' : PathOperator H'} (hR : IsGreen R)
    (hR' : IsGreen R') {σ : ℝ} (hσ : σ * σ = 1) {β₀ β₁ : H →L[ℝ] H} {β' : H' →L[ℝ] H'}
    {J J' : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} (hJ : IsComplexFor (greenSum R R') J J')
    {T : PathOperator H} (hT : T ∈ greenHull σ R β₀ β₁) {m : ℕ} {a : Fin m → SquarePaths H} {C : ℝ}
    {z : unitInterval} (h : ∀ f, ‖greenSum R R' f‖ ≤ C * ‖linearised (greenSum R R') J J' z
      (greenTogether (withColumns T a) (withoutBorder (greenOperator R' (.const ℝ β')))) (f, 0)‖)
    (f : SquarePaths (WithLp 2 (H × H'))) :
    ‖greenSum R R' f‖ ≤ C * ‖greenOperator (greenSum R R')
        (.const ℝ (linearTerm J J' z (termSum β₀ β'))) f‖ ∧
      ‖greenSum R R' f‖ ≤ C * ‖greenOperator (greenSum R R')
        (.const ℝ (linearTerm J J' z (termSum β₁ β'))) f‖ := by
  have h1 := corner_greenTogether_mem (S := withColumns T a) (by rwa [corner_withColumns])
    (T := withoutBorder (greenOperator R' (.const ℝ β')))
    (subset_hull _ (const_mem_greenOperators σ R' β'))
  refine (hR.sum hR').norm_le_of_mem_greenHull hσ (lineMap_mem_greenHull h1
    (hJ.neg_comp_comp_mem_greenHull h1) (z / 2 : ℝ)) (B := greenSum R R') (fun c f => ?_)
    (fun f => (h f).trans_eq ?_) f
  · rw [(hR.sum hR').apply_movePath, LinearIsometryEquiv.norm_map]
  · rw [← corner_linearised, corner_apply, Prod.norm_def,
      Subsingleton.elim (α := Fin 0 → ℝ) (Prod.snd _) 0, norm_zero, max_eq_left (norm_nonneg _)]

end Sum

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {R' : PathOperator H'} {σ κ C : ℝ}
  {J J' : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {s t e : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
  {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {m : ℕ} {a : Fin m → SquarePaths H₂}

/-- The second unknown is bounded by the coupled operator. -/
private theorem norm_apply_snd_le_coupled (hC : 0 ≤ C) (h : ∀ f g, ‖adjoint R₂ g‖ ≤
      C * (‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f)‖))
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) : ‖adjoint R₂ (lpProd H₁ H₂ volume f).2‖ ≤
      2 * C * ‖coupledOperator R₁ R₂ N N' b₁ b₂ κ f‖ := by
  have h1 := lpProd_coupledOperator (R₁ := R₁) (R₂ := R₂) (N := N) (N' := N') (b₁ := b₁)
    (b₂ := b₂) (κ := κ) (lpProd H₁ H₂ volume f).1 (lpProd H₁ H₂ volume f).2
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at h1
  generalize coupledOperator R₁ R₂ N N' b₁ b₂ κ f = F at h1 ⊢
  have h2 := norm_fst_le F
  have h3 := norm_snd_le F
  rw [h1] at h2 h3
  exact (h _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC).trans_eq (by ring))

/-- Static operators are bounded below if they bound the second unknown. -/
private theorem norm_le_path (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hβ : ∀ f, ‖R₁ f‖ ≤ C * ‖greenOperator R₁ (.const ℝ e.β₁) f‖)
    (hn : κ * (‖e.n‖ + ‖e.n'‖) ≤ C) {z : unitInterval} {f : SquarePaths (WithLp 2 (H₁ × H₂))}
    (h : ‖adjoint R₂ (lpProd H₁ H₂ volume f).2‖ ≤ 2 * C *
      ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (e.path κ z)) f‖) :
    ‖greenSum R₁ (adjoint R₂) f‖ ≤ 2 * (1 + C) ^ 3 *
      ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (e.path κ z)) f‖ := by
  have h1 := lpProd_coupledOperator (R₁ := R₁) (R₂ := R₂) (N := e.n.compLpL 2 volume)
    (N' := e.n'.compLpL 2 volume) (b₁ := .const ℝ e.β₁) (b₂ := .const ℝ e.β₂) (κ := z * κ)
    (lpProd H₁ H₂ volume f).1 (lpProd H₁ H₂ volume f).2
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, ← greenOperator_coupling,
    ← CoupledEnd.path] at h1
  have h2 := norm_le_add (greenSum R₁ (adjoint R₂) f)
  rw [lpProd_greenSum] at h2
  generalize greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (e.path κ z)) f = F at h h1 ⊢
  obtain ⟨x, hx⟩ : ∃ x, (z * κ : ℝ) • adjoint (e.n'.compLpL 2 (volume : Measure ℝ))
    (adjoint R₂ (lpProd H₁ H₂ volume f).2) = x := ⟨_, rfl⟩
  have h3 : ‖x‖ ≤ C * (2 * C * ‖F‖) := by
    have h3 : ‖adjoint (e.n'.compLpL 2 (volume : Measure ℝ))‖ ≤ ‖e.n'‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.norm_compLpL_le _
    rw [← hx, norm_smul, Real.norm_of_nonneg (mul_nonneg z.2.1 hκ)]
    calc z * κ * ‖adjoint (e.n'.compLpL 2 (volume : Measure ℝ))
          (adjoint R₂ (lpProd H₁ H₂ volume f).2)‖
        ≤ κ * (‖e.n'‖ * (2 * C * ‖F‖)) := by
          gcongr
          exacts [mul_le_of_le_one_left hκ z.2.2,
            (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans (by gcongr)]
      _ = κ * ‖e.n'‖ * (2 * C * ‖F‖) := by ring
      _ ≤ _ := by
          gcongr
          exact le_trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _)) hn
  have h4 := norm_fst_le F
  rw [h1, hx] at h4
  have h5 := (hβ (lpProd H₁ H₂ volume f).1).trans
    (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ x).trans (add_le_add h4 h3)) hC)
  refine h2.trans ((add_le_add h5 h).trans ?_)
  have h6 : C * (1 + 2 * C ^ 2) + 2 * C ≤ 2 * (1 + C) ^ 3 := by
    nlinarith [pow_nonneg hC 3, pow_nonneg hC 2]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right h6 (norm_nonneg F))

/-- **The ends of coupled operators** whose inverses are bounded have bounded inverses, too. -/
theorem IsCoupledLine.isBoundedEnd (h : IsCoupledLine σ R₁ R₂ R' J J' κ s t β' b₁ b₂ N N' a)
    (hσ : σ * σ = 1) (h₁ : IsGreen R₁) (h₂ : IsGreen R₂) (h' : IsGreen R')
    (hJ : IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J J') (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hK : ∀ z ∈ Icc 0 κ, ∀ f g, ‖adjoint R₂ g‖ ≤
      C * (‖greenOperator R₁ b₁ f - z • adjoint N' (adjoint R₂ g)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + z • N (R₁ f)‖))
    (hL : ∀ z f, ‖greenSum (greenSum R₁ (adjoint R₂)) R' f‖ ≤
      C * ‖linearised (greenSum (greenSum R₁ (adjoint R₂)) R') J J' z (greenTogether
        (withColumns (coupledOperator R₁ R₂ N N' b₁ b₂ κ) fun i => (lpProd H₁ H₂ volume).symm
          (0, a i)) (withoutBorder (greenOperator R' (.const ℝ β')))) (f, 0)‖)
    (he : e = s ∨ e = t) (hi₁ : (greenOperator R₁ (.const ℝ e.β₁)).IsInvertible)
    (hi₂ : (greenOperator R₂ (.const ℝ e.β₂)).IsInvertible)
    (hβ : ∀ f, ‖R₁ f‖ ≤ C * ‖greenOperator R₁ (.const ℝ e.β₁) f‖)
    (hn : κ * (‖e.n‖ + ‖e.n'‖) ≤ C)
    (hl : IsNearlyLinear C (greenSum (greenSum R₁ (adjoint R₂)) R') J J'
      (termSum (e.path κ 1) β')) :
    IsBoundedEnd (2 * (1 + C) ^ 3) R₁ R₂ R' J J' κ e β' := by
  have hC1 : C ≤ 2 * (1 + C) ^ 3 := by nlinarith [pow_nonneg hC 3, pow_nonneg hC 2]
  refine ⟨hi₁, hi₂, hn.trans hC1, fun z f => norm_le_path hC hκ hβ hn ?_,
    ⟨fun f => (hl.norm_le f).trans (by gcongr), fun f => (hl.norm_adjoint_le f).trans (by gcongr)⟩,
    fun z f => ?_⟩
  · have h1 : coupledOperator R₁ R₂ N N' b₁ b₂ (z * κ) ∈
        greenHull σ (greenSum R₁ (adjoint R₂)) (s.path κ z) (t.path κ z) := by
      rw [← lineMap_coupledOperator, path_eq_lineMap s, path_eq_lineMap t, CoupledEnd.path_zero,
        CoupledEnd.path_zero]
      exact lineMap_mem_greenHull (prodMap_mem_pairHull (corner_fst_mem h) (corner_snd_mem h))
        h.mem_greenHull _
    have h2 := norm_apply_snd_le h₁ h₂.adjoint hσ h1 (norm_apply_snd_le_coupled hC
      (hK _ ⟨mul_nonneg z.2.1 hκ, mul_le_of_le_one_left hκ z.2.2⟩)) f
    rcases he with rfl | rfl
    exacts [h2.1, h2.2]
  · have h1 := norm_le_linearTerm (h₁.sum h₂.adjoint) h' hσ hJ h.mem_greenHull (hL z) f
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    rcases he with rfl | rfl
    exacts [h1.1, h1.2]

end FurtherProofs.InstantonKnot
