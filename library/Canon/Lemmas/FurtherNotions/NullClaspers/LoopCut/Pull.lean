/-
An isotopy which pulls the slices of a linear function to a curve.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry

/-!
# Pulling slices to a curve

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_pull`
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pulling slices to a curve.**  Let the curve `c` meet each slice of a linear function `ℓ` in
one point.  An isotopy pulls a compact set towards the curve, by the factor `θ * μ a` in the slice
`ℓ x = a`.  It is supported in any open set which contains the segments to the curve. -/
theorem exists_pull {ℓ : E →L[ℝ] ℝ} {c : ℝ → E} (hc : ContDiff ℝ ∞ c) (hℓ : ∀ a, ℓ (c a) = a)
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ01 : ∀ a, μ a ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) {A V : Set E} (hA : IsCompact A) (hV : IsOpen V)
    (hAV : ∀ x ∈ A, segment ℝ x (c (ℓ x)) ⊆ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ V ∧ (∀ t x, μ (ℓ x) = 0 → ψ.toFun t x = x) ∧
      ∀ x ∈ A, ψ.toFun 1 x = x + (θ * μ (ℓ x)) • (c (ℓ x) - x) := by
  let w : ℝ → ℝ → ℝ := fun v a => θ * Real.smoothTransition v * μ a
  have hw : ∀ v a, 0 ≤ w v a ∧ w v a < 1 := fun v a => by
    have h1 := Real.smoothTransition.nonneg v
    have h2 := Real.smoothTransition.le_one v
    have h3 := mul_nonneg hθ.1 h1
    exact ⟨mul_nonneg h3 (hμ01 a).1, (mul_le_of_le_one_right h3 (hμ01 a).2).trans_lt
      ((mul_le_of_le_one_right hθ.1 h2).trans_lt hθ.2)⟩
  have hws : ContDiff ℝ ∞ fun p : ℝ × E => w p.1 (ℓ p.2) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hμ.comp (ℓ.contDiff.comp contDiff_snd))
  have hcs : ContDiff ℝ ∞ fun p : ℝ × E => c (ℓ p.2) := hc.comp (ℓ.contDiff.comp contDiff_snd)
  have hκℓ : ∀ v x, ℓ (x + w v (ℓ x) • (c (ℓ x) - x)) = ℓ x := fun v x => by simp [hℓ]
  have hκℓ' : ∀ v x, ℓ (c (ℓ x) + (1 - w v (ℓ x))⁻¹ • (x - c (ℓ x))) = ℓ x := fun v x => by
    simp [hℓ]
  have hseg : ∀ v x, x + w v (ℓ x) • (c (ℓ x) - x) ∈ segment ℝ x (c (ℓ x)) := fun v x =>
    ⟨1 - w v (ℓ x), w v (ℓ x), sub_nonneg.2 (hw _ _).2.le, (hw _ _).1, by ring, by module⟩
  obtain ⟨ψ, h1, -, h2, h3⟩ := SupportedIsotopy.exists_carry (a := 0) (b := 1)
    (κ := fun v x => x + w v (ℓ x) • (c (ℓ x) - x))
    (κ' := fun v x => c (ℓ x) + (1 - w v (ℓ x))⁻¹ • (x - c (ℓ x)))
    (contDiff_snd.add (hws.smul (hcs.sub contDiff_snd)))
    (hcs.add (((contDiff_const.sub hws).inv fun p => (sub_pos.2 (hw _ _).2).ne').smul
      (contDiff_snd.sub hcs))) (fun v x => by
        have h := (sub_pos.2 (hw v (ℓ x)).2).ne'
        simp only [hκℓ]
        rw [show x + w v (ℓ x) • (c (ℓ x) - x) - c (ℓ x) = (1 - w v (ℓ x)) • (x - c (ℓ x)) by
          module, smul_smul, inv_mul_cancel₀ h, one_smul, add_sub_cancel]) (fun v x => by
        have h := (sub_pos.2 (hw v (ℓ x)).2).ne'
        simp only [hκℓ']
        rw [show c (ℓ x) + (1 - w v (ℓ x))⁻¹ • (x - c (ℓ x)) + w v (ℓ x) • (c (ℓ x) -
          (c (ℓ x) + (1 - w v (ℓ x))⁻¹ • (x - c (ℓ x)))) =
          c (ℓ x) + ((1 - w v (ℓ x)) * (1 - w v (ℓ x))⁻¹) • (x - c (ℓ x)) by module,
          mul_inv_cancel₀ h, one_smul, add_sub_cancel]) zero_le_one hA isClosed_empty hV
    (fun _ _ _ _ => notMem_empty _) fun v _ x hx => hAV x hx (hseg v x)
  exact ⟨ψ, h1, fun t x hx => h2 t x fun v _ => by simp [w, hx], fun x hx => by
    simpa [w] using h3 x hx⟩

end FurtherNotions.NullClaspers.LoopCut

end
