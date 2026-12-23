/-
The ends of coupled operators which become complex linear.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LimitBounds

/-!
# The ends of coupled operators

If coupled operators over a line are bounded below until they are complex linear beside a static
operator, then so are the coupled static operators at both ends of the line.

## Main results

* `FurtherProofs.InstantonKnot.IsLinearBeside.const_of_mem_greenHull`: the limits of operators
  which become complex linear.
* `FurtherProofs.InstantonKnot.IsCoupledLine.isLinearEnd`: **the ends of coupled operators.**
-/

open MeasureTheory Set
open AffineMap (lineMap)
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction
open private path_eq_lineMap corner_fst_mem corner_snd_mem from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
open private isBelow_withoutBorder from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators are bounded below if this is so with further unknowns. -/
private theorem isBelow_of_columns {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin 0 → ℝ)}
    (h : IsBelow S) : IsBelow (corner S) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  have h1 := h (x, 0)
  rwa [Prod.norm_def, Prod.norm_def, Subsingleton.elim (S (x, 0)).2 0, norm_zero, norm_zero,
    max_eq_left (norm_nonneg _), max_eq_left (norm_nonneg _)] at h1

section Linear

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}

/-- Static operators which become complex linear. -/
private theorem IsComplexFor.linearised_const {J C β : H →L[ℝ] H} (h : IsComplexFor R J C)
    (z : unitInterval) : linearised R J C z (withoutBorder (greenOperator R (.const ℝ β))) =
      withoutBorder (greenOperator R (.const ℝ (linearTerm J C z β))) := by
  have h1 := h.comp_greenOperator_comp (b := .const ℝ β) (b' := .const ℝ (conjugateTerm J C β))
    fun _ => rfl
  refine eq_of_corner_eq ((corner_linearised _ z).trans ?_)
  change lineMap (greenOperator R (.const ℝ β)) (-(J.compLpL 2 volume ∘L
    greenOperator R (.const ℝ β) ∘L onUnknowns R J C)) (z / 2 : ℝ) = greenOperator R _
  rw [h1, neg_neg, ← greenOperator_lineMap]
  rfl

/-- **The limits of operators which become complex linear** do so, too. -/
theorem IsLinearBeside.const_of_mem_greenHull [CompleteSpace H] [CompleteSpace H']
    {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β' : H' →L[ℝ] H'} {m : ℕ}
    {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin 0 → ℝ)}
    (h : IsLinearBeside R R' J C β' S) (hJ : IsComplexFor (greenSum R R') J C) (hR : IsGreen R)
    (hR' : IsGreen R') {σ : ℝ} (hσ : σ * σ = 1) {β₀ β₁ : H →L[ℝ] H}
    (hS : corner S ∈ greenHull σ R β₀ β₁) :
    IsLinearBeside R R' J C β' (withoutBorder (greenOperator R (.const ℝ β₀))) ∧
      IsLinearBeside R R' J C β' (withoutBorder (greenOperator R (.const ℝ β₁))) := by
  refine forall_and.1 fun z => ?_
  have h1 := isBelow_of_columns (h z)
  have h2 := corner_greenTogether_mem hS (T := withoutBorder (greenOperator R' (.const ℝ β')))
    (subset_hull _ (const_mem_greenOperators σ R' β'))
  rw [corner_linearised] at h1
  have h3 := (hR.sum hR').isBelow_of_mem_greenHull hσ
    (lineMap_mem_greenHull h2 (hJ.neg_comp_comp_mem_greenHull h2) _) h1
  rw [greenTogether_withoutBorder, greenTogether_withoutBorder, hJ.linearised_const,
    hJ.linearised_const]
  exact h3.imp isBelow_withoutBorder isBelow_withoutBorder

end Linear

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {R' : PathOperator H'} {σ κ : ℝ}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {s t : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
  {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {m : ℕ} {a : Fin m → SquarePaths H₂}

/-- **The ends of coupled operators** which become complex linear. -/
theorem IsCoupledLine.isLinearEnd (h : IsCoupledLine σ R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a)
    (hσ : σ * σ = 1) (h₁ : IsGreen R₁) (h₂ : IsGreen R₂) (h' : IsGreen R')
    (hJ : IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C) :
    IsLinearEnd R₁ R₂ R' J C κ s β' ∧ IsLinearEnd R₁ R₂ R' J C κ t β' := by
  have h3 := h₁.sum h₂.adjoint
  have h4 (z : ℝ) (hz : z ∈ Ioc 0 κ) :
      IsBelow (greenOperator (greenSum R₁ (adjoint R₂))
        (.const ℝ (termSum s.β₁ (adjoint s.β₂) + z • coupling s.n s.n'))) ∧
      IsBelow (greenOperator (greenSum R₁ (adjoint R₂))
        (.const ℝ (termSum t.β₁ (adjoint t.β₂) + z • coupling t.n t.n'))) := by
    have hκ : 0 < κ := hz.1.trans_le hz.2
    obtain ⟨w, rfl⟩ : ∃ w : unitInterval, w * κ = z :=
      ⟨⟨z / κ, (div_pos hz.1 hκ).le, div_le_one_of_le₀ hz.2 hκ.le⟩, div_mul_cancel₀ z hκ.ne'⟩
    have h4 := isBelow_of_columns (h.isBelow _ hz)
    rw [corner_withColumns, ← lineMap_coupledOperator] at h4
    have h5 := h3.isBelow_of_mem_greenHull hσ (lineMap_mem_greenHull
      (prodMap_mem_pairHull (corner_fst_mem h) (corner_snd_mem h)) h.mem_greenHull w) h4
    rwa [← CoupledEnd.path_zero (κ := κ), ← path_eq_lineMap, ← CoupledEnd.path_zero (κ := κ),
      ← path_eq_lineMap] at h5
  have h5 := h.isLinearBeside.const_of_mem_greenHull hJ h3 h' hσ (β₀ := s.path κ 1)
    (β₁ := t.path κ 1) (by rw [corner_withColumns]; exact h.mem_greenHull)
  rw [CoupledEnd.path_one, CoupledEnd.path_one] at h5
  simp only [greenOperator_coupling] at h4 h5
  exact ⟨⟨fun z hz => (h4 z hz).1, h5.1⟩, ⟨fun z hz => (h4 z hz).2, h5.2⟩⟩

end FurtherProofs.InstantonKnot
