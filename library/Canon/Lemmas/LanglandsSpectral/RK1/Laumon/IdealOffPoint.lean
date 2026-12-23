import Canon.Lemmas.ClassicalLanglands.Mukai.IdealModule
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.IdealModule

/-!
# The ideal sheaf of a morphism off its image

The inclusion of the ideal sheaf of `i : Z ⟶ Y` in the structure sheaf becomes an isomorphism on
an open part of `Y` that the image of `i` does not meet.

## Main results

* `LanglandsSpectral.isIso_pullback_idealModuleι`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules (idealModule idealModuleι)

namespace LanglandsSpectral

/-- **Off the image of a morphism its ideal is the whole structure sheaf.** -/
theorem isIso_pullback_idealModuleι {Z Y U : Scheme.{u}} {i : Z ⟶ Y} {g : U ⟶ Y}
    [IsOpenImmersion g] (h : ∀ z, i z ∉ Set.range g) :
    IsIso ((Scheme.Modules.pullback g).map (idealModuleι i)) := by
  refine (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback g) _).1
    (Scheme.Modules.isIso_of_bijective_app _ fun W =>
      ⟨Scheme.Modules.idealModuleι_app_injective i (g ''ᵁ W), fun a =>
        (Scheme.Modules.mem_range_idealModuleι_app i a).2 ?_⟩)
  have hW : i ⁻¹ᵁ (g ''ᵁ W) = ⊥ := eq_bot_iff.2 fun z hz =>
    h z (Set.image_subset_range _ _ hz)
  have : Subsingleton Γ(Z, i ⁻¹ᵁ (g ''ᵁ W)) := by rw [hW]; infer_instance
  exact Subsingleton.elim _ _

end LanglandsSpectral
