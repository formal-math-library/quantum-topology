import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module
import Canon.Lemmas.SSet.ArrowVertex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The ∞-category of right modules

For an inner fibration `ρ : M → N(Δᵒᵖ)`, in particular for a generalized non-symmetric
∞-operad, the right modules in `ρ` form an ∞-category: they span a full subcomplex of a fibre
of the inner fibration `Fun(RM, M) → Fun(RM, N(Δᵒᵖ))`.

## Main results

* `FoundationalLemmas.PlanarModules.quasicategory_planarRightModules`
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite SSet

noncomputable section

namespace FoundationalLemmas.PlanarModules

/-- Right modules in an inner fibration over `N(Δᵒᵖ)` form an ∞-category. -/
theorem quasicategory_planarRightModules {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    [InnerFibration ρ] : Quasicategory (planarRightModules ρ : SSet.{u}) := by
  have : Quasicategory (relativeFunctorSpace planarRMProj.{u} ρ) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.pullback_snd ((ihom _).map ρ) _ (mem_innerFibrations _)⟩
  refine ⟨fun n i σ₀ h0 hn => ?_⟩
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ (planarRightModules ρ).ι)
  have hrange : Subcomplex.range σ ≤ planarRightModules ρ := by
    refine le_sSup fun s hs => ?_
    obtain ⟨y, rfl⟩ := hs
    have hy : y ∈ (SSet.horn (n + 2) i).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]; trivial
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hσ
    have h' : σ.app (op ⦋0⦌) y = (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).1 := h.symm
    exact ArrowVertex.mem_largestWith_zero.1 (h' ▸ (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).2)
  exact ⟨Subcomplex.lift σ hrange, (cancel_mono (planarRightModules ρ).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, hσ])⟩

end FoundationalLemmas.PlanarModules
