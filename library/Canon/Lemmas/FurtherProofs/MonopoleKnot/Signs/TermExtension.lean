/-
The extensions of converging terms to the completion.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingFamily

/-!
# The extensions of converging terms

The converging terms of order zero extend to the completion.  This is a homomorphism of algebras to
the bounded continuous paths of bounded operators.  So formulas for the terms hold for the
extensions too, and quotients of terms depend continuously on parameters.

## Main definition

* `FurtherProofs.MonopoleKnot.termExtension hT`: the extensions.

## Main results

* `FurtherProofs.MonopoleKnot.isOrderZero_termExtension`,
  `FurtherProofs.MonopoleKnot.exists_tendsto_termExtension`: the terms and their limits.
* `FurtherProofs.MonopoleKnot.continuous_termExtension_mul`: quotients of terms.
-/

open Set Module Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

private theorem exists_extension (K : convergingTerms hT) :
    ∃ (B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)) (B₀ B₁ : Completion S →L[ℝ] Completion S),
      IsOrderZero hT (fun t : ℝ => K.1 t) B ∧ Tendsto B atBot (𝓝 B₀) ∧ Tendsto B atTop (𝓝 B₁) ∧
        (∀ v : S, B₀ v = (K.1 ⊥ v : Completion S)) ∧ ∀ v : S, B₁ v = (K.1 ⊤ v : Completion S) := by
  obtain ⟨K, K', h⟩ := K
  obtain ⟨B, B₀, B₁, h1, h2, h3, h4, h5, -⟩ := h.exists_isOrderZero
  exact ⟨B, B₀, B₁, h1, h2, h3, h4, h5⟩

/-- Bounded operators on the completion which agree on the vectors are equal. -/
theorem eq_of_forall_coe {B B' : Completion S →L[ℝ] Completion S} (h : ∀ v : S, B v = B' v) :
    B = B' :=
  DFunLike.coe_injective (Completion.ext B.continuous B'.continuous h)

variable (hT) in
/-- **The extensions of the converging terms** to the completion. -/
def termExtension : convergingTerms hT →ₐ[ℝ] ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
  have h (K : convergingTerms hT) (t : ℝ) (v : S) :
    (exists_extension K).choose t v = (K.1 t v : Completion S) :=
      (exists_extension K).choose_spec.choose_spec.choose_spec.1.apply_coe t v
  .ofLinearMap
    { toFun := fun K => (exists_extension K).choose
      map_add' := fun K N => BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun v => by
        rw [h]
        exact (Completion.coe_add _ _).trans (congrArg₂ (· + ·) (h K t v) (h N t v)).symm
      map_smul' := fun r K => BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun v => by
        rw [h]
        exact (Completion.coe_smul _ _).trans (congrArg (r • ·) (h K t v)).symm }
    (BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun v => h 1 t v)
    fun K N => BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun v => by
      refine (h (K * N) t v).trans ((h K t (N.1 t v)).symm.trans ?_)
      rw [← h N t v]
      rfl

theorem isOrderZero_termExtension (K : convergingTerms hT) :
    IsOrderZero hT (fun t : ℝ => K.1 t) (termExtension hT K) :=
  (exists_extension K).choose_spec.choose_spec.choose_spec.1

theorem exists_tendsto_termExtension (K : convergingTerms hT) : ∃ B₀ B₁,
    Tendsto (termExtension hT K) atBot (𝓝 B₀) ∧ Tendsto (termExtension hT K) atTop (𝓝 B₁) ∧
      (∀ v : S, B₀ v = (K.1 ⊥ v : Completion S)) ∧ ∀ v : S, B₁ v = (K.1 ⊤ v : Completion S) :=
  (exists_extension K).choose_spec.imp fun _ => Exists.imp fun _ h => h.2

/-- **Quotients of terms** depend continuously on a parameter if the terms do. -/
theorem continuous_termExtension_mul {Z : Type*} [TopologicalSpace Z]
    {R P K : Z → convergingTerms hT} (h : ∀ z, P z * R z = 1) (h' : ∀ z, R z * P z = 1)
    (hR : Continuous fun z => termExtension hT (R z))
    (hK : Continuous fun z => termExtension hT (K z)) :
    Continuous fun z => termExtension hT (P z * K z) := by
  let U (z : Z) : (ℝ →ᵇ (Completion S →L[ℝ] Completion S))ˣ :=
    ⟨termExtension hT (R z), termExtension hT (P z), by rw [← map_mul, h', map_one],
      by rw [← map_mul, h, map_one]⟩
  have h1 (z : Z) : termExtension hT (P z) = Ring.inverse (termExtension hT (R z)) :=
    (Ring.inverse_unit (U z)).symm
  simp only [map_mul, h1]
  refine .mul (continuous_iff_continuousAt.2 fun z => ?_) hK
  exact ContinuousAt.comp (g := Ring.inverse) (f := fun z => termExtension hT (R z))
    (NormedRing.inverse_continuousAt (U z)) hR.continuousAt

end FurtherProofs.MonopoleKnot
