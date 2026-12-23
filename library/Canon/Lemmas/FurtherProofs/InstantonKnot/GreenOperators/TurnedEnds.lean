/-
Turns of the ends of coupled operators beside a partner.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointStatics
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns

/-!
# Turned ends of coupled operators

An operator over a line and the adjoint of another one are coupled, and they stand beside a partner.
An isometry of the values of the second operator carries an end of the coupled operators to another
one.  It commutes with the complex structure where it is not the identity, so both ends have the
same signs.

## Main definition

* `FurtherProofs.InstantonKnot.IsTurnedEnd`: an end and its image.

## Main results

* `FurtherProofs.InstantonKnot.exists_isTurnedEnd`: each end has an image.
* `FurtherProofs.InstantonKnot.ArePairSigns.eq_of_isTurnedEnd`: **their signs are equal.**
-/

open ContinuousLinearMap MeasureTheory WithLp
open private injective_adjoint_of_denseRange denseRange_adjoint_of_injective from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointStatics

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₂ : PathOperator H₂}
  {g c : H₂ →L[ℝ] H₂} {s s' : MovedEnd H₁ H₂} {κ : ℝ}

variable (g c s s') in
/-- The map `g` of the values of the second operator, with the term `c`, carries the end `s` of
coupled operators to the end `s'`. It is meant for isometries `g`, which is not required here: the
adjoint of `n'` leads back to the first operator, and only an isometry turns it along with `n'`. -/
structure IsTurnedEnd : Prop where
  β₁_eq : s'.β₁ = s.β₁
  comp_terms (z : unitInterval) : g ∘L s.terms z = c + s'.terms z ∘L g
  n_eq : s'.n = g ∘L s.n
  n'_eq : s'.n' = g ∘L s.n'

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Each end has an image** under an isomorphism. -/
theorem exists_isTurnedEnd (U : H₂ ≃ₗᵢ[ℝ] H₂) (hU : ∀ x, g x = U x) (c : H₂ →L[ℝ] H₂)
    (s : MovedEnd H₁ H₂) : ∃ s', IsTurnedEnd g c s s' ∧
      ∀ {b : H₂ →L[ℝ] H₂}, g ∘L s.start = c + b ∘L g → s'.start = b := by
  let g' : H₂ →L[ℝ] H₂ := U.symm.toContinuousLinearEquiv
  have h1 : Continuous fun b : H₂ →L[ℝ] H₂ => (g ∘L b - c) ∘L g' := by fun_prop
  have h2 : g' ∘L g = .id ℝ H₂ := ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.comp_apply, hU]
    exact U.symm_apply_apply x
  have h3 : g ∘L g' = .id ℝ H₂ := ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.comp_apply, hU]
    exact U.apply_symm_apply x
  refine ⟨⟨⟨s.β₁, (g ∘L s.β₂ - c) ∘L g', g ∘L s.n, g ∘L s.n'⟩, (g ∘L s.start - c) ∘L g',
    s.terms.map h1⟩, ⟨rfl, fun z => ?_, rfl, rfl⟩, fun {b} hb => ?_⟩
  · change g ∘L s.terms z = c + ((g ∘L s.terms z - c) ∘L g') ∘L g
    rw [ContinuousLinearMap.comp_assoc _ g', h2]
    exact (add_sub_cancel c (g ∘L s.terms z)).symm
  · change (g ∘L s.start - c) ∘L g' = b
    rw [hb, add_sub_cancel_left, ContinuousLinearMap.comp_assoc, h3]
    rfl

/-- The paths of limits of an end and of its image. -/
private theorem IsTurnedEnd.termSum_comp_path (h : IsTurnedEnd g c s s')
    (hg : IsTurn R₂ (.const ℝ g) (.const ℝ c)) (hgi : ∀ v, ‖g v‖ = ‖v‖) (z : unitInterval) :
    termSum (.id ℝ H₁) g ∘L s.path κ z = termSum 0 (g ∘L adjoint c ∘L g) +
      s'.path κ z ∘L termSum (.id ℝ H₁) g := by
  have h1 : (.id ℝ H₁) ∘L s.β₁ = 0 + s'.β₁ ∘L (.id ℝ H₁) := by
    rw [h.β₁_eq, zero_add]
    rfl
  have h2 (w) := IsTurn.comp_adjoint_eq hg hgi (h.comp_terms w)
  have h3 := h2 1
  rw [s.terms.target, s'.terms.target] at h3
  have h4 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self g).1 hgi
  have h5 := CoupledEnd.termSum_comp_path (s := s.toCoupledEnd) (t := s'.toCoupledEnd) h1 h3
    h.n_eq.symm (by
      rw [h.n'_eq, adjoint_comp, ContinuousLinearMap.comp_assoc, h4]
      rfl) κ
  rw [MovedEnd.path, MovedEnd.path, Path.trans_apply, Path.trans_apply]
  split_ifs with hz
  · exact termSum_comp_termSum h1 (h2 _)
  · exact h5 _

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {R₁ : PathOperator H₁} {R' : PathOperator H'} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*}
  {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {β' : 𝓜 → H' →L[ℝ] H'}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))
    (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {E : LimitPath (fun s => termSum (β₁ s) (adjoint (β₂ s))) → LimitPath β' → ℤ} {x x' y y' : 𝓛}
  {I C₂ : H₂ →L[ℝ] H₂}

/-- **The signs of ends do not change if the second operator turns.** -/
theorem ArePairSigns.eq_of_isTurnedEnd (h : ArePairSigns hσ (greenSum R₁ (adjoint R₂)) R' J C
      (fun s => termSum (β₁ s) (adjoint (β₂ s))) β' τ₀ τ' τ E)
    (h₀ : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ₀)
    (i₁ : Function.Injective R₁ ∧ DenseRange R₁) (i₂ : Function.Injective R₂ ∧ DenseRange R₂)
    (i' : Function.Injective R' ∧ DenseRange R')
    (hg : IsComplexTurn R₂ σ β₂ σ₂ g c I C₂ x x' y y') (hJ : ActsAs J I g) (hx : β₁ x' = β₁ x)
    (hy : β₁ y' = β₁ y) (hσxy : σ₁ x' y' = σ₁ x y) (hσy : σ₁ y y' = σ₁ y y)
    (hs : IsTurnedEnd g c s s') {p p' : LimitPath fun s => termSum (β₁ s) (adjoint (β₂ s))}
    (hp : p.1 = (x, ⇑(s.path κ))) (hp' : p'.1 = (x', ⇑(s'.path κ))) {q : LimitPath β'}
    (hq : ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C p.1.2 q.1.2) : E p' q = E p q := by
  obtain ⟨d, υ, h₂, h₁⟩ := h₀.exists_areAdjointSigns
  obtain ⟨_, hsx⟩ := p
  obtain ⟨_, hsx'⟩ := p'
  subst hp hp'
  exact h.eq_of_isComplexTurn h₀.isGreenLine_left h₂.isGreenLine h₁
    (injective_greenSum (injective_greenSum i₁.1 (injective_adjoint_of_denseRange i₂.2)) i'.1)
    (denseRange_greenSum (denseRange_greenSum i₁.2 (denseRange_adjoint_of_injective i₂.1)) i'.2)
    (hg.adjoint h₂) hJ hx hy hσxy hσy hsx hsx' (hs.termSum_comp_path hg.isTurn hg.norm_apply) hq

end FurtherProofs.InstantonKnot
