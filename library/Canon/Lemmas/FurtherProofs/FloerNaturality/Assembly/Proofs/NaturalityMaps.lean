/-
Existence and uniqueness of naturality maps from their uniqueness off a handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.AllLinked
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.NaturalitySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.ConjugateSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SurfaceUniqueness
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.SphereUniqueness

/-!
# The naturality maps of a based three-manifold

Any two vertices of one flavour and structure are joined by a naturality map, unique up to homotopy.
This follows from the triviality of the loops of steps that keep a parallel copy of the lower part
of a splitting.

## Main results

* `FurtherProofs.FloerNaturality.hasNaturalityMaps_of_system`: existence and uniqueness.
-/

open HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour}

/-- **Naturality maps exist and are unique** if this holds for the steps off the lower part of a
splitting. -/
theorem hasNaturalityMaps_of_system
    (hlow : ∀ {s : X.SpinClass} (H : HasSurfaceSystem f s), IsSimpleOffLower (complexSteps H))
    (s : X.SpinClass) : HasNaturalityMaps f s where
  exists_map := exists_isNaturalityMap
  areHomotopic n n' φ φ' hφ hφ' := by
    by_cases h : ∃ m : FloerVertex X f s, m.diagram.genus = 0
    · obtain ⟨m, hm⟩ := h
      exact areHomotopic_of_exists_genus_eq_zero hm hφ hφ'
    · have hpos : ∀ m : FloerVertex X f s, 0 < m.diagram.genus := fun m =>
        Nat.pos_of_ne_zero fun hm => h ⟨m, hm⟩
      let H : HasSurfaceSystem f s := ⟨hpos, fun {n _ _ _} => IsSurfaceMap.areHomotopic (hpos n)⟩
      exact homotopic_of_isNaturalityMap H (isSimpleOffParallels_complexSteps hlow H) hφ hφ'

end FurtherProofs.FloerNaturality

end
