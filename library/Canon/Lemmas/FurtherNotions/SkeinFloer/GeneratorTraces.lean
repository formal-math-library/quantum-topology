/-
Twisted representations that have the same traces at the generators.
-/
import Canon.Lemmas.FurtherNotions.SkeinFloer.LastPair

/-!
# The traces at the generators do not determine a twisted representation

## Main results

* `FurtherNotions.exists_twistedRep_traces`
-/

open FurtherTheory.LagrangianFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions

/-- **The traces at the generators do not determine a twisted representation.** In genus two there
are two twisted representations whose matrices at each generator are conjugate, with different
traces at the product of the first two generators. -/
theorem exists_twistedRep_traces :
    ∃ ρ ρ' : TwistedRep (MulEquiv.refl (FreeGroup (Fin 2 ⊕ Fin 2))),
      (∀ s, ∃ A : SL(2, ℂ), ρ'.1 (.of s) = A * ρ.1 (.of s) * A⁻¹) ∧
      (ρ.1 (.of (.inl 0) * .of (.inr 0))).1.trace ≠
        (ρ'.1 (.of (.inl 0) * .of (.inr 0))).1.trace := by
  obtain ⟨D, hD⟩ : ∃ D : SL(2, ℂ), D.1 = !![2, 0; 0, 1 / 2] :=
    ⟨⟨_, by norm_num [Matrix.det_fin_two]⟩, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : SL(2, ℂ), J.1 = !![0, 1; -1, 0] :=
    ⟨⟨_, by norm_num [Matrix.det_fin_two]⟩, rfl⟩
  have hJD : J * D * J⁻¹ = D⁻¹ := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, hD, hJ,
      Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    norm_num
  have hx : ∀ A : SL(2, ℂ), A * D = D * A → FreeGroup.lift (Sum.elim (fun _ : Fin 1 => D)
      fun _ : Fin 1 => A) (Surface.surfaceRelator 1) = 1 := fun A h => by
    simp [Surface.surfaceRelator, ← h]
  obtain ⟨ρ, h1, h2, h3⟩ := exists_twistedRep (.refl (FreeGroup (Fin 2 ⊕ Fin 2))) (hx D rfl)
  obtain ⟨ρ', h1', h2', h3'⟩ := exists_twistedRep (.refl (FreeGroup (Fin 2 ⊕ Fin 2)))
    (hx D⁻¹ (by simp))
  have ha : ρ.1 (.of (.inl 0)) = D := h1 (.inl 0)
  have hb : ρ.1 (.of (.inr 0)) = D := h1 (.inr 0)
  have ha' : ρ'.1 (.of (.inl 0)) = D := h1' (.inl 0)
  have hb' : ρ'.1 (.of (.inr 0)) = D⁻¹ := h1' (.inr 0)
  refine ⟨ρ, ρ', ?_, ?_⟩
  · rintro (s | s) <;> fin_cases s
    · exact ⟨1, by simpa using ha'.trans ha.symm⟩
    · exact ⟨1, (show ρ'.1 (.of (.inl 1)) = ρ.1 (.of (.inl 1)) from
        Subtype.ext (h2'.trans h2.symm)).trans (by simp)⟩
    · exact ⟨J, hb'.trans (by simp [hb, hJD])⟩
    · exact ⟨1, (show ρ'.1 (.of (.inr 1)) = ρ.1 (.of (.inr 1)) from
        Subtype.ext (h3'.trans h3.symm)).trans (by simp)⟩
  · rw [map_mul, map_mul, ha, hb, ha', hb', mul_inv_cancel]
    rw [Matrix.SpecialLinearGroup.coe_mul, hD, Matrix.mul_fin_two]
    norm_num [Matrix.trace_fin_two]

end FurtherNotions

end
