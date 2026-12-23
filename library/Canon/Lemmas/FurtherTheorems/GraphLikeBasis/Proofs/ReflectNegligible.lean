/-
Reflections of negligible elements of the Temperley-Lieb algebras.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarDiagrams

/-!
# Reflections of negligible elements

## Main results

* `FurtherTheorems.GraphLikeBasis.isNegligible_sum_reflect`
-/

open CategoryTheory
open Canon (PlanarMatching)
open Canon.PlanarMatching (closureCount loopCount)
open Canon.TL (IsNegligible diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- In the closure of two matchings one of them may be reflected instead of the other. -/
theorem loopCount_add_closureCount_reflect (D E : PlanarMatching n n) :
    loopCount E D.reflect + closureCount (E.comp D.reflect) =
      loopCount E.reflect D + closureCount (E.reflect.comp D) := by
  rw [loopCount_add_closureCount_comm, ← loopCount_reflect E.reflect D, ← closureCount_reflect,
    reflect_comp, reflect_reflect, reflect_reflect]

/-- The reflection of a negligible combination is negligible. -/
theorem isNegligible_sum_reflect {ι : Type*} {s : Finset ι} {a : ι → R}
    {D : ι → PlanarMatching n n} (h : IsNegligible (∑ j ∈ s, a j • diagram δ (D j))) :
    IsNegligible (∑ j ∈ s, a j • diagram δ (D j).reflect) := fun g => by
  induction g using hom_induction with
  | zero => simp
  | add f g hf hg => rw [Preadditive.add_comp, map_add, hf, hg, add_zero]
  | smul r E =>
    rw [Linear.smul_comp, map_smul, ← smul_zero r, ← h (diagram δ E.reflect)]
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, closureTrace_diagram_comp,
      loopCount_add_closureCount_reflect]

end FurtherTheorems.GraphLikeBasis

end
