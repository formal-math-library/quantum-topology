/-
Every contact form has a nondegenerate positive multiple.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Manifold

/-!
# Nondegenerate contact forms

On a closed three-manifold every contact form becomes nondegenerate after multiplication with a
suitable positive function.

## Main results

* `GaugeAnalysis.exists_smul_isNondegenerateReeb`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace GaugeAnalysis

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Some positive multiple of a contact form on a closed three-manifold has nondegenerate Reeb
dynamics. -/
theorem exists_smul_isNondegenerateReeb [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
      Manifold3.IsContactForm o (fun x => f x • α x) ∧
      Manifold3.IsNondegenerateReeb fun x => f x • α x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 1, contMDiff_const, fun _ => one_pos,
      ReebGeneric.isContactForm_smul hα contMDiff_const fun _ => one_pos,
      fun _ x => x, ⟨contMDiff_snd, fun _ => rfl, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  · obtain ⟨N, ι, r, U, C, hι, hU, hr, hmem, hri, hS, htan, hform⟩ :=
      ReebGeneric.exists_contactModel hα
    obtain ⟨G, hG⟩ := C.exists_nondegenerate
    have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => Real.exp (G (ι x)) :=
      (Real.contDiff_exp.comp G.smooth).contMDiff.comp hι
    exact ⟨_, hf, fun x => Real.exp_pos _,
      ReebGeneric.isContactForm_smul hα hf fun x => Real.exp_pos _,
      ReebGeneric.isNondegenerateReeb_of_model hι hU hr hmem hri hS htan hform G hG⟩

end GaugeAnalysis
