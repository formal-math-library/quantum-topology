import Canon.Lemmas.FurtherTheory.TangleClosure.FixedEnds
import Canon.Lemmas.FurtherTheorems.BraidDetection.Deformation

/-!
# Isotopy relative to the boundary and families of tangles

An isotopy of the cylinder that fixes the boundary moves a balanced tangle through balanced tangles
with the same ends. Conversely, every smooth family of balanced tangles whose ends are at rest comes
from such an isotopy.

## Main results

* `FurtherTheory.TangleClosure.isotopicRelBoundary_iff_exists_family`
-/

open Knot

open scoped ContDiff

namespace FurtherTheory.TangleClosure

/-- **Isotopy relative to the boundary is isotopy through tangles with fixed ends.** -/
theorem isotopicRelBoundary_iff_exists_family {n c : ℕ} {T T' : BalancedTangle n c} :
    T.IsotopicRelBoundary T' ↔ ∃ F : ℝ → BalancedTangle n c,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
      (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧
      (∀ u i, (F u).arc i 0 = (F 0).arc i 0 ∧ (F u).arc i 1 = (F 0).arc i 1) ∧
      (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier := by
  constructor
  · intro h
    obtain ⟨F, h1, h2, h3, h4, h5⟩ :=
      FurtherTheorems.BraidDetection.exists_family_of_isotopicRelBoundary h
    exact ⟨F, h1, h2, fun u i => ⟨(h5 u i).1.trans (h5 0 i).1.symm,
      (h5 u i).2.trans (h5 0 i).2.symm⟩, h3, h4⟩
  · rintro ⟨F, h1, h2, h3, h4, h5⟩
    obtain ⟨H, hH, hF⟩ := exists_isotopy_of_levelled F (Sum.rec h1 h2) (Λ := fun _ x => x)
      (Λ' := fun _ x => x) contDiff_snd (fun _ => contDiff_id) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => Iff.rfl) (by
        rintro i t (rfl | rfl) s s'
        exacts [(h3 s i).1.trans (h3 s' i).1.symm, (h3 s i).2.trans (h3 s' i).2.symm])
    refine isotopicRelBoundary_of_isAmbientIsotopyRel hH ?_
    rw [← h4, ← h5, carrier_eq_iUnion_curve, carrier_eq_iUnion_curve, Set.image_iUnion]
    exact Set.iUnion_congr fun i => (Set.image_image _ _ _).trans (Set.image_congr (hF i))

end FurtherTheory.TangleClosure
