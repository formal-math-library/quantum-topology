import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.IndCompletion
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.FromPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocusPresentation

/-!
# The sections clause on zero loci, kernel-light

For a prestack presented as a zero locus, coCartesian sections over smooth affines realise the
Ind-completion of supported coherent sheaves.
These are kernel-light forms of the lemmas of
`Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocus`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 9 and 11.1.

## Main results

* `LanglandsTheory.KoszulCharts.exists_isIndCompletion_of_zeroLocus`: the sections clause.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry.Prestack

namespace LanglandsTheory.KoszulCharts

open LanglandsSpectral

/-- **The sections clause for conical supports on zero loci.** -/
theorem exists_isIndCompletion_of_zeroLocus {k : Type u} [Field k] [CharZero k]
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
  obtain ⟨Θ, h₁, h₂, -⟩ := (exists_isIndCompletion_of_section X U V hstacks hX hU f hf hfsep s hs
    g (fibreProduct s g) rfl N hN).2 Z q i hi
  exact ⟨Θ, h₁, h₂⟩

end LanglandsTheory.KoszulCharts

end
