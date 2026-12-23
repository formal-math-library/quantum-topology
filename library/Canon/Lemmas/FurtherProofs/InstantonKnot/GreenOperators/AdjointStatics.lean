/-
The signs of adjoint operators over a line do not jump along turned limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ComplexTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums

/-!
# Signs of adjoint operators along turned limits

Coherent signs of operators over a line determine those of the adjoint operators.  Isometries of the
values which keep the former keep the latter.  If a path of such isometries begins at the identity,
then the signs of the adjoint operators do not jump along the turned limits.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexTurn.adjoint`: **isometries** keep the signs of adjoint
  operators.
* `FurtherProofs.InstantonKnot.AreAdjointSigns.isStaticSign`: **these signs do not jump.**
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : PathOperator H}

/-- Operators are injective if the values of their adjoints are dense. -/
private theorem injective_adjoint_of_denseRange (h : DenseRange R) :
    Function.Injective (adjoint R) := by
  have h1 := R.orthogonal_range
  rw [(Submodule.topologicalClosure_eq_top_iff (K := R.range)).1
    (Submodule.dense_iff_topologicalClosure_eq_top.1 h)] at h1
  exact LinearMap.ker_eq_bot.1 h1.symm

/-- The values of the adjoint of an injective operator are dense. -/
private theorem denseRange_adjoint_of_injective (h : Function.Injective R) :
    DenseRange (adjoint R) := by
  have h1 := (adjoint R).orthogonal_range
  rw [ContinuousLinearMap.adjoint_adjoint, LinearMap.ker_eq_bot.2 h] at h1
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    ((Submodule.topologicalClosure_eq_top_iff (K := (adjoint R).range)).2 h1)

variable {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {d : 𝓛 → ZMod 2}
  {g c I C : H →L[ℝ] H} {x x' y y' : 𝓛}

/-- Isometries of the values which do not depend on the time are turns for the adjoint operator. -/
private theorem isTurn_adjoint_of_isometry (h : IsTurn R (.const ℝ g) (.const ℝ c))
    (hg : ∀ v, ‖g v‖ = ‖v‖) :
    IsTurn (adjoint R) (.const ℝ g) (.const ℝ (g ∘L adjoint c ∘L g)) :=
  h.adjoint_of_norm_eq (by intros; exact hg _)

/-- **Isometries keep the signs of adjoint operators.** -/
protected theorem IsComplexTurn.adjoint (h : IsComplexTurn R σ β τ g c I C x x' y y')
    (hυ : AreAdjointSigns hσ R β d τ υ) : IsComplexTurn (adjoint R) σ (fun s => adjoint (β s)) υ g
      (g ∘L adjoint c ∘L g) I (adjoint C) x x' y y' := by
  have h1 := h.isTurn.comp_adjoint_eq h.norm_apply h.comp_left
  have h2 := h.isTurn.comp_adjoint_eq h.norm_apply h.comp_right
  have h3 := h.isComplexFor.conjugateTerm_adjoint h.norm_complex h.conjugateTerm_eq
  have h4 := h.isComplexFor.conjugateTerm_adjoint h.norm_complex h.conjugateTerm_eq'
  have h5 : d x' = d x := (CharTwo.add_eq_zero.1 ((hυ.hasParity x x').unique
    (hυ.isGreenLine.hasParity_of_turned (isTurn_adjoint_of_isometry h.isTurn h.norm_apply)
      (h.isComplexFor.adjoint h.norm_complex) h1 h2 h3 h4)
    (hυ.isGreenLine.isSignedLine.isOperatorClass x x'))).symm
  exact ⟨isTurn_adjoint_of_isometry h.isTurn h.norm_apply, h.norm_apply, h1, h2,
    fun {p q S S'} hS hSi hSS' => hυ.eq_of_isTurn h5 h.isTurn h.norm_apply h.comp_left h.comp_right
      (fun {p q T T'} hT => h.keepsGreenSigns (subset_hull _ hT)) hS hSi hSS',
    h.isComplexFor.adjoint h.norm_complex, h.norm_complex, h.comp_complex, h3, h4,
    hυ.isMultiple_complexSigns h.isComplexFor h.norm_complex h.conjugateTerm_eq h.conjugateTerm_eq'
      fun _ _ S hS => h.isMultiple_complexSigns S (subset_hull _ hS)⟩

/-- **The signs of adjoint operators do not jump** along turned limits. -/
theorem AreAdjointSigns.isStaticSign (hυ : AreAdjointSigns hσ R β d τ υ)
    (hR : Function.Injective R) (hRd : DenseRange R) {g c : unitInterval → H →L[ℝ] H}
    (h : IsComplexTurn R σ β τ (g 1) (c 1) I C x x' y y') (hgc : Continuous g) (hc : Continuous c)
    (hg0 : g 0 = .id ℝ H) (hc0 : c 0 = 0) (hg : ∀ z, IsTurn R (.const ℝ (g z)) (.const ℝ (c z)))
    (hgi : ∀ z v, ‖g z v‖ = ‖v‖) (hgI : ∀ z, I ∘L g z = g z ∘L I)
    {q : unitInterval → H →L[ℝ] H} (hq : ∀ z, g z ∘L β x = c z + q z ∘L g z) (hq1 : q 1 = β x') :
    IsStaticSign σ (adjoint R) (fun z => adjoint (q z)) (υ x x') := by
  have h1 := h.adjoint hυ
  exact hυ.isGreenLine.isStaticSign_of_turned (injective_adjoint_of_denseRange hRd)
    (denseRange_adjoint_of_injective hR) h1.isComplexFor hgc
    (hgc.clm_comp (((adjoint (𝕜 := ℝ)).continuous.comp hc).clm_comp hgc)) hg0 (by simp [hc0])
    (fun z => isTurn_adjoint_of_isometry (hg z) (hgi z)) hgI
    (fun z => (hg z).comp_adjoint_eq (hgi z) (hq z))
    (by rw [hq1]) h1.comp_right h1.conjugateTerm_eq h1.isMultiple_complexSigns h1.keepsGreenSigns

end FurtherProofs.InstantonKnot
