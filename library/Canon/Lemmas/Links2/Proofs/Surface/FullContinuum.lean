/-
Continua that do not separate the two-sphere.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.SphereTree
import Canon.Published2.FullContinuum

/-!
# Full continua of the two-sphere

`Canon.Sphere2.IsFullContinuum` counts the whole sphere as a full continuum, the official
`Published2.IsFullContinuum` does not.  There is no other difference.

## Main results

* `Published2.Links.FullContinuum.isFullContinuum_iff`: a subset of the sphere is a full continuum
  in the first sense exactly when it is one in the official sense or the whole sphere.
* `Published2.Links.FullContinuum.isFullContinuum_iff_of_ne_univ`: for subsets other than the whole
  sphere the notions agree.
-/

open Set

namespace Published2.Links.FullContinuum

/-- For a subset of the sphere that is not the whole sphere, to be a full continuum is the same in
both senses. -/
theorem isFullContinuum_iff_of_ne_univ {K : Set Canon.Sphere2} (hK : K ≠ univ) :
    Canon.Sphere2.IsFullContinuum K ↔ Published2.IsFullContinuum K :=
  ⟨fun h => ⟨h.isClosed.isCompact, h.isConnected, nonempty_compl.2 hK, h.isPreconnected_compl⟩,
    fun h => ⟨h.isCompact.isClosed, h.isConnected, h.isConnected_compl.isPreconnected⟩⟩

/-- A subset of the sphere is a full continuum in the first sense exactly when it is one in the
official sense or the whole sphere. -/
theorem isFullContinuum_iff (K : Set Canon.Sphere2) :
    Canon.Sphere2.IsFullContinuum K ↔ Published2.IsFullContinuum K ∨ K = univ := by
  by_cases hK : K = univ
  · subst hK
    exact iff_of_true ⟨isClosed_univ, isConnected_univ, by simp [isPreconnected_empty]⟩ (.inr rfl)
  · rw [isFullContinuum_iff_of_ne_univ hK, or_iff_left hK]

end Published2.Links.FullContinuum
