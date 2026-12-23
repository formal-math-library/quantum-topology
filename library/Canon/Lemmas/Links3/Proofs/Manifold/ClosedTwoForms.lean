import Canon.Lemmas.Links3.Proofs.Complex.GluedKahler
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Classes
import Canon.Published3.Manifold.ClosedForms

/-!
# Closed global two-forms

In the proof of the Hodge–Riemann relations a closed two-form on a compact complex manifold is a
family of fields of forms, one in each chart.  These families are the closed two-forms on the
manifold glued from the charts.

## Main results

* `Published3.Links.GluedAtlas.bijOn_closedTwoForms`
-/

open scoped Manifold ContDiff

namespace Published3.Links.GluedAtlas

open HodgeRiemann Set

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- **Closed two-forms.** The closed global families of degree two are the closed two-forms on the
glued manifold: each of them is the form of exactly one such family. -/
theorem bijOn_closedTwoForms : BijOn (fun f => form (X := X) f 2) X.closedTwoForms
    (closedForms 𝓘(ℝ, Fin d → ℂ) (Space X) 2) := by
  have h0 : form (X := X) (0 : ι → (Fin d → ℂ) → Form d) 3 = 0 := funext fun _ => map_zero _
  refine ⟨fun f hf => ⟨⟨form f 2, isSmoothForm_form hf.isGlobal 2⟩, ?_, rfl⟩,
    fun f hf g hg h => eq_of_form_eq hf.isGlobal hf.mem_gr hg.isGlobal hg.mem_gr h, ?_⟩
  · exact (extDeriv_form hf.isGlobal 2).trans (hf.closed ▸ h0)
  · rintro _ ⟨η, hη, rfl⟩
    obtain ⟨f, ⟨⟨hf, hk⟩, h⟩, -⟩ := existsUnique_global η.2
    refine ⟨f, ⟨hf, hk, ?_⟩, h⟩
    refine eq_of_form_eq (X := X) (k := 3) (X.isGlobal_extD hf) (ChartAtlas.extD_mem_gr hk)
      X.globalForms.zero_mem (zero_mem _) ?_
    rw [← extDeriv_form hf, h, h0]
    exact hη

end Published3.Links.GluedAtlas
