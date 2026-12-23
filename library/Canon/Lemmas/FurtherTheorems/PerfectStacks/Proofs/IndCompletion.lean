import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactSheaves
import Canon.Models.FurtherTheorems.PerfectStacks.PerfectModule
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.Perfect

/-!
# Sheaves as the Ind-completion of perfect complexes

On a perfect stack the quasi-coherent sheaves are compactly generated and the compact objects are
the dualisable ones, so the infinity-category of sheaves is the Ind-completion of that of perfect
complexes.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.9.

## Main results

* `FurtherTheorems.PerfectStacks.isIndCompletion_perfInclusion`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

open scoped Cardinal

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **Sheaves on a perfect stack are the Ind-completion of the perfect complexes.** -/
theorem isIndCompletion_perfInclusion (hY : IsPerfectQC Y) :
    IsIndCompletion.{u} (fibreMap (perfInclusion Y) (perfInclusion_proj Y)
      (NDelta.corolla 1)) := by
  obtain ⟨θ, _, hθ⟩ := exists_isIso_compactObjects hY
  have := (qcMonoidal Y).isSymmetricMonoidal
  have := isIso_associativeUnderlying (qcProj Y)
  have h : InfinityCat.fibreMap (perfInclusion Y) (perfInclusion_proj Y) (NDelta.corolla 1) ≫
      associativeUnderlying (qcProj Y) =
        θ ≫ (InfinityCat.fullSubcomplex (QC Y) {x | SSet.IsCardinalCompact.{u} ℵ₀ x}).ι := by
    have h₁ : associativeUnderlying (qcProj Y) ≫ (QC Y).ι =
        (deltaUnderlying 1 (associativeMonoidal (qcProj Y))).ι ≫ Limits.pullback.fst _ _ :=
      Subcomplex.lift_ι _ _
    have h₂ : InfinityCat.fibreMap (perfInclusion Y) (perfInclusion_proj Y) (NDelta.corolla 1) ≫
        (deltaUnderlying 1 (associativeMonoidal (qcProj Y))).ι =
          (deltaUnderlying 1 (associativeMonoidal (perfProj Y))).ι ≫ perfInclusion Y :=
      Subcomplex.lift_ι _ _
    rw [← cancel_mono (QC Y).ι, Category.assoc, Category.assoc, hθ, h₁, reassoc_of% h₂,
      perfInclusion_fst]
  refine (hY.compact.1.isIndCompletion (P := {x | SSet.IsCardinalCompact.{u} ℵ₀ x})
    fun x => Iff.rfl).of_iso (asIso θ).symm (asIso (associativeUnderlying (qcProj Y))).symm ?_
  rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

end FurtherTheorems.PerfectStacks
