import Canon.DerivedGeometry.SupportConditions.Proofs
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.FromPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocusPresentation

/-!
# Ind-coherent sheaves on zero loci

On a prestack presented as a zero locus the theorem on support conditions holds: coCartesian
sections over smooth affines exhibit Ind-completions of coherent sheaves with conical support.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 9 and 11.1.

## Main results

* `LanglandsSpectral.IsZeroLocusStack.exists_isIndCompletion`: the sections clause.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry.Prestack

namespace LanglandsSpectral

/-- **The sections clause for conical supports on zero loci.** -/
theorem IsZeroLocusStack.exists_isIndCompletion {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (hY : IsZeroLocusStack Y) (N : SupportCondition Y)
    (hN : IsConicalSupportCondition Y N) (Z : SSet.{u + 1})
    (q : Z ⟶ (smoothPoints Y : SSet.{u + 1})) (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z)
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) :
    ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
          MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
        IsIndCompletion.{u} Θ := by
  obtain ⟨X, U, V, f, s, g, hstacks, hX, hU, hf, hfsep, hs, G, hG⟩ := hY
  refine (exists_isQuasiSmoothStack_presentation
    ⟨X, U, V, f, s, g, hstacks, hX, hU, hf, hfsep, hs, fun N hN Z q i hi => ?_, G, hG⟩).2
      N hN Z q i hi
  obtain ⟨Θ, h₁, h₂, -⟩ := (indCoh_support_conditions_proved X U V hstacks hX hU f hf hfsep s hs
    g (fibreProduct s g) rfl N hN).2 Z q i hi
  exact ⟨Θ, h₁, h₂⟩

end LanglandsSpectral

end
