/-
Stated tangles with all states plus: tangles given by framed curves and by bands.
-/
import Canon.Export.Skein.PlusStated
import Canon.Lemmas.Links2.Proofs.StatedTangle.IncreasingState
import Canon.Lemmas.Skein.EndHeightOrder
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Spanning

/-!
# Stated tangles with all states plus

A stated tangle given by framed curves has all states `+` exactly when the tangle of bands that it
represents has.

## Main result

* `Published2.Links.StatedTangle.Represents.isPlus_iff`
-/

open Set Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

/-- Every end of a tangle of bands along framed curves comes from an end of a curve. -/
theorem IsBandsOf.nonempty_ends_iff (h : IsBandsOf α T) (l : ℤˣ) :
    (T.1.2 l).Nonempty ↔ ∃ p, α.state p = l := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨p, hp⟩ => ⟨_, hp ▸ h.endPoint_mem p⟩⟩
  obtain ⟨c, a, -, hT, -⟩ := h
  rw [hT] at hz
  obtain ⟨j, s, -, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := hz
  exacts [⟨(j, false), hl⟩, ⟨(j, true), hl⟩]

/-- **All states are plus** in a tangle of framed curves exactly when they are in the tangle of
bands that it represents. -/
theorem Represents.isPlus_iff (h : Represents α T) : α.IsPlus ↔ Export.IsPlusStated T := by
  obtain ⟨β, T', hα, hb, hT⟩ := h
  have e : (Quot.mk _ T' : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) = Quot.mk _ T :=
    Quot.sound hT
  have hm : (T.1.2 (-1)).Nonempty ↔ ∃ p, β.state p = -1 := by
    rw [← hb.nonempty_ends_iff]
    exact ⟨StatedTangle.nonempty_ends_of_class_eq e.symm, StatedTangle.nonempty_ends_of_class_eq e⟩
  rw [hα.isPlus, Export.IsPlusStated, ← not_nonempty_iff_eq_empty, hm, not_exists]
  exact forall_congr' fun p => (Int.units_eq_one_or (β.state p)).elim
    (fun h => by simp [h]) fun h => by simp [h]

end Published2.Links.StatedTangle
