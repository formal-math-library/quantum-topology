import Canon.Lemmas.Braid.Magnus.Universal
import Canon.Published3.Braid.MagnusPart

/-!
# The degree-`n` part of the Magnus expansion, twice

The proofs about pure braids take the degree-`n` part of the Magnus expansion on the `n`-th power of
the augmentation ideal by `Braid.magnusGraded`. It is the official map.

## Main result

* `Published3.Links.MagnusGraded.magnusPart_eq`
-/

namespace Published3.Links.MagnusGraded

/-- **The two maps to the chord diagrams with `n` chords agree.** -/
theorem magnusPart_eq (R : Type*) [CommRing R] (m n : ℕ) :
    magnusPart R m n = Braid.magnusGraded R m n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [Braid.coe_magnusGraded, Braid.magnusLin_apply]
  simp only [magnusPart, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul]
  exact Submodule.coe_sum _ _ _

end Published3.Links.MagnusGraded
