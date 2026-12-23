/-
The circles of a conjugate diagram and their tori.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateDiagrams

/-!
# The circles of a conjugate diagram

The circles of the conjugate diagram are the conjugates of those of the diagram, the two families
being exchanged.  So the classes and the moduli spaces of its discs are the conjugate ones.

## Main results

* `FurtherProofs.FloerNaturality.isConjugateCurves_conjDiagram`: the circles are conjugate.
* `FurtherProofs.FloerNaturality.mem_torus_lower_iff`,
  `FurtherProofs.FloerNaturality.mem_torus_upper_iff`: their tori.
-/

open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open Set Function

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The circles of the conjugate diagram are the conjugates of those of the diagram. -/
theorem isConjugateCurves_conjDiagram (D : PointedDiagram) :
    IsConjugateCurves (toConj D.Surface) (range ∘ D.lower) (range ∘ D.upper)
      (range ∘ (conjDiagram D).lower) (range ∘ (conjDiagram D).upper) where
  anti := isAntiBiholomorphic_toConj
  lower := ⟨Equiv.refl _, fun i => range_comp (toConj D.Surface) (D.upper i)⟩
  upper := ⟨Equiv.refl _, fun i => range_comp (toConj D.Surface) (D.lower i)⟩
  isClosed_lower i := (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
  isClosed_upper i := (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed
  disjoint_lower _ _ h := D.lower_disjoint h
  disjoint_upper _ _ h := D.upper_disjoint h

variable (D : PointedDiagram) (x : SymmetricProductSpace D.Surface D.d)

/-- The torus of the lower circles of the conjugate diagram. -/
theorem mem_torus_lower_iff : symHomeomorph (toConj D.Surface) D.d x ∈
    torus (range ∘ (conjDiagram D).lower) ↔ x ∈ torus (range ∘ D.upper) := by
  rw [← (isConjugateCurves_conjDiagram D).image_upper,
    (symHomeomorph _ _).injective.mem_set_image]

/-- The torus of the upper circles of the conjugate diagram. -/
theorem mem_torus_upper_iff : symHomeomorph (toConj D.Surface) D.d x ∈
    torus (range ∘ (conjDiagram D).upper) ↔ x ∈ torus (range ∘ D.lower) := by
  rw [← (isConjugateCurves_conjDiagram D).image_lower,
    (symHomeomorph _ _).injective.mem_set_image]

end FurtherProofs.FloerNaturality
