/-
Closed problems in another frame near infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedOperator

/-!
# Another frame near infinity

A problem on the closed disc keeps its sign in another frame that is the identity where its added
unknowns and equations are.

## Main definitions

* `KnotContact.EndProblem.reframed`: the problem in another frame.

## Main results

* `KnotContact.EndProblem.HasClosedSign.of_reframed`: its sign.
-/

open SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The problem in the frame `Θ`, which is the identity at its added unknowns and equations. -/
def EndProblem.reframed (E : EndProblem) (Θ : ℂ → Vec →L[ℂ] Vec) : EndProblem :=
  { E with
    frame := fun s => ((Θ s).inverse.restrictScalars ℝ).comp (E.frame s)
    potential := gaugePotential Θ E.potential }

variable {C' : EndOperator} {ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

/-- **The closed sign in another frame** that extends to the point at infinity. -/
theorem EndProblem.HasClosedSign.of_reframed {E : EndProblem} {σ : ℤˣ}
    (h : (E.reframed Θ).HasClosedSign σ) (hΘ : C'.IsFarFrame ρ Θ)
    (hi : ∀ j z, E.image j z ≠ 0 → z ∈ upperHalf ∧ ‖z‖ ≤ ρ)
    (hq : ∀ j, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ upperHalf ∧ ‖z‖ ≤ ρ) ∧
      ∀ ξ, E.form j ξ = f.sum fun z ℓ => ℓ (ξ z)) : E.HasClosedSign σ := by
  obtain ⟨Ξ, hΞ, hΞb, hΞΘ⟩ := hΘ.exists_extension
  have hR (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h0 : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hv {z : ℂ} (hz : z ∈ upperHalf) := isInvertible_of_bijective (hΘ.bijective z hz)
  obtain ⟨⟨Φ, hΦ, hb, ⟨Ψ, hΨ, hΨb, hΨΦ⟩, hF⟩, h⟩ := h
  refine ⟨⟨fun z => (Θ z).comp (Φ z), contDiffOn_comp hΘ.contDiffOn hΦ,
    fun z hz => (hΘ.bijective z hz).comp (hb z hz), ⟨fun z => (Ξ z).comp (Ψ z),
      contDiffOn_comp hΞ hΨ, (hΞb 0 h0).comp hΨb, fun z hz hz0 => by
        simp only [hΞΘ z hz hz0, hΨΦ z hz hz0]⟩,
    fun s v => ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ← hF]
    exact ((hv (hR s)).self_apply_inverse _).symm
  clear! Φ Ψ
  rintro Φ ⟨hΦ, hb, ⟨Ψ, hΨ, hΨb, hΨΦ⟩, hF⟩
  have hi' := contDiffOn_frame_inverse hΘ.contDiffOn hΘ.bijective
  have key := h (fun z => (Θ z).inverse.comp (Φ z)) ⟨contDiffOn_comp hi' hΦ,
    fun z hz => (hv hz).inverse.bijective.comp (hb z hz), ⟨fun z => (Ξ z).inverse.comp (Ψ z),
      contDiffOn_comp (contDiffOn_frame_inverse hΞ hΞb) hΨ,
      (isInvertible_of_bijective (hΞb 0 h0)).inverse.bijective.comp hΨb,
      fun z hz hz0 => by simp only [hΞΘ z hz hz0, hΨΦ z hz hz0]⟩, fun s v => congrArg _ (hF s v)⟩
  have e1 (z : ℂ) (hz : z ∈ upperHalf) : gaugePotential (fun z => (Θ z).inverse.comp (Φ z))
      (E.reframed Θ).potential z = gaugePotential Φ E.potential z := by
    refine (gaugePotential_comp _ hΘ.contDiffOn (contDiffOn_comp hi' hΦ) hz
      (hΘ.bijective z hz)).symm.trans (gaugePotential_congr _ (fun w hw => ?_) hz)
    ext v : 1
    simp [(hv hw).self_apply_inverse]
  have e2 : (fun j z => ((Θ z).inverse.comp (Φ z)).inverse (E.image j z)) =
      fun j z => (Φ z).inverse (E.image j z) := funext₂ fun j z => by
    by_cases hz : E.image j z = 0
    · simp only [hz, map_zero]
    · obtain ⟨h1, h2⟩ := hi j z hz
      rw [hΘ.eq_id z h1 h2, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp]
  have e3 : (fun (ξ : ℂ → Vec) i => E.form i fun z => (Θ z).inverse.comp (Φ z) (ξ z)) =
      fun ξ i => E.form i fun z => Φ z (ξ z) := funext₂ fun ξ i => by
    obtain ⟨f, hf, hq⟩ := hq i
    rw [hq, hq]
    refine Finsupp.sum_congr fun z hz => ?_
    rw [hΘ.eq_id z (hf z hz).1 (hf z hz).2, ContinuousLinearMap.inverse_id,
      ContinuousLinearMap.id_comp]
  have e4 : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
      (1 - t) • gaugePotential (fun z => (Θ z).inverse.comp (Φ z)) (E.reframed Θ).potential z) =
      fun t => dbarOperator Fin.elim0 fun z => (1 - t) • gaugePotential Φ E.potential z :=
    funext fun t => dbarOperator_eq_of_forall fun z hz => congrArg ((1 - t) • ·) (e1 z hz)
  change TransportSign _ _ _ _ ⟨E.unknowns, E.equations,
    fun j z => ((Θ z).inverse.comp (Φ z)).inverse (E.image j z),
    fun (ξ : ℂ → Vec) i => E.form i fun z => (Θ z).inverse.comp (Φ z) (ξ z), 0⟩ _ _ at key
  rw [e2, e3, e4] at key
  exact key

end KnotContact

end
