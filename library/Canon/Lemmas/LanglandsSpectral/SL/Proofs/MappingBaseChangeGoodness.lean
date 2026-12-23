import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RestrictionBaseChange

/-!
# Colimits of points of mapping objects along left fibrations of bases

A mapping object of left fibrations pulls back along a left fibration of bases to the mapping
object of the pullbacks, up to equivalence.  So it takes a cocone from the new base to a colimit
when the latter does.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_mappingFibration_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

/-- **Colimits along a left fibration of bases.**  The mapping object takes the image of a cocone
to a colimit when the mapping object of the pullbacks takes the cocone to one. -/
theorem isWeakEquivalence_start_mappingFibration_comp {S S' F : SSet.{u}} [Quasicategory S]
    [Quasicategory S'] {s : S' ⟶ S} (hs : leftFibrations s) {N W : Over S}
    (hN : leftFibrations N.hom) (hW : leftFibrations W.hom) (h : F ⊗ Δ[1] ⟶ S')
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (mappingFibration ((Over.pullback s).obj N) ((Over.pullback s).obj W)).hom
      (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (mappingFibration N W).hom
      (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h ≫ s)) ι₀) := by
  let g : (Over.map s).obj ((Over.pullback s).obj N) ⟶ N :=
    Over.homMk (pullback.fst N.hom s) pullback.condition
  have he := isEquivalenceOver_comap_of_leftFibrations (g := g) hs hN hW
    (IsPullback.of_hasPullback N.hom s)
  refine (isWeakEquivalence_start_comp_iff (isPullback_left s (mappingFibration N W)) h).1 ?_
  exact isWeakEquivalence_start_of_fibrewise
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_left s (mappingFibration N W)) (leftFibrations_hom hW))
    (leftFibrations_hom (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_left s W) hW)) _ he.1 (fun b => he.isWeakEquivalence_onFibre _) hw

end LanglandsSpectral

end
