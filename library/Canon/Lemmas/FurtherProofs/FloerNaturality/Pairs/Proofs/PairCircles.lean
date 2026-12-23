/-
The generators of a pair of handlebodies depend on the circles only.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.SameCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.StabilisedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices

/-!
# Circles of a pair of handlebodies in any order

The order and the parameters of the circles do not matter for the generators of a pair.

## Main result

* `FurtherProofs.FloerNaturality.dependsOnCircles_pairTuples`.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k}

/-- **The generators of a pair** depend on the circles only. -/
theorem dependsOnCircles_pairTuples (hk : E.k = 1) (P : BodyPair F) :
    DependsOnCircles (pairTuples d m P) := by
  rintro a b a' b' ha hb ha' hb' hx hl hu x ⟨κ, hκ, h⟩
  have := E.isOfType.compactSpace
  obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective x
  obtain ⟨σ, hσ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq (fun _ _ h => ha.disjoint h)
    (fun _ _ h => ha'.disjoint h) (fun _ => range_nonempty _) (fun _ => range_nonempty _) hl.symm
  obtain ⟨ρ, hρ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq (fun _ _ h => hb.disjoint h)
    (fun _ _ h => hb'.disjoint h) (fun _ => range_nonempty _) (fun _ => range_nonempty _) hu.symm
  exact ⟨κ, hκ, HasLabel.of_equiv (isAttachingFamily_of_isDiagramFamily hk ha m)
    (isAttachingFamily_of_isDiagramFamily hk hb m) (isAttachingFamily_of_isDiagramFamily hk ha' m)
    (isAttachingFamily_of_isDiagramFamily hk hb' m) hx hσ hρ (τ := .refl _) (fun _ => rfl) h⟩

end FurtherProofs.FloerNaturality
