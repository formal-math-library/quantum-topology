/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Movie
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Unique
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Boundary
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.ClosedSurface

/-!
# Projective invariance for tangle cobordisms

The map of a tangle cobordism does not depend on its movie, up to nonzero factors: all movies induce
one class on the homology of the closed diagrams, and this class determines the map.

## Main result

* `FurtherTheorems.TangleCobordism.exists_isMap_and_smul_eq_smul_of_stepsHaveMaps`.
-/

open AlgebraicTopology FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G : Frame ε} {hn : 0 < n}

/-- If the maps assigned to steps are maps of the closed parts, then every movie of a tangle
cobordism has a map, and the maps of any two movies are proportional. -/
theorem exists_isMap_and_smul_eq_smul_of_stepsHaveMaps (step : StepsHaveMaps hn F)
    (S : TangleMovie.TangleCobordism F.tangle G.tangle) (z : Movie F G) (hz : z.Presents S) :
    (∃ φ, z.IsMap n S φ) ∧ ∀ (z' : Movie F G) φ φ', z.IsMap n S φ → z'.IsMap n S φ' →
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ s • φ = t • φ' := by
  obtain ⟨c, d, he, X, hX, h⟩ := exists_areMapsOf step S
  have e : (S.parityShift, S.degreeShift n) = eulerShift n (eulerCharacteristic X.surface) :=
    Prod.ext (parityShift_eq (h₀ := hasRays_tangle F) (h₁ := hasRays_tangle G) (he₀ := .refl _)
      (he₁ := he) S X) (degreeShift_eq S n hX)
  have hm : ∀ z : Movie F G, z.Presents S → ∀ f ∈ composites n z, IsMorphism (chainParity F.diagram
      G.diagram (S.parityShift, S.degreeShift n)) (-S.degreeShift n) f := fun z hz f hf => by
    have := (h z hz).1.isMorphism_eulerShift hf
    rwa [← e] at this
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := e ▸ (h z hz).2
    exact ⟨φ, hz, hφ⟩
  · rintro z' φ φ' ⟨-, hφ⟩ ⟨hz', hφ'⟩
    obtain ⟨f, hf, hφ⟩ := exists_isClass_of_isComposite z hφ
    obtain ⟨f', hf', hφ'⟩ := exists_isClass_of_isComposite z' hφ'
    obtain ⟨g, hg, hc⟩ := (h z hz).1.hasClass f hf
    obtain ⟨g', hg', hc'⟩ := (h z' hz').1.hasClass f' hf'
    exact exists_smul_eq_smul_of_hasClass (isClosedMarks_closedDatum _).loopMarks_pos
      (isClosedMarks_closedDatum _).loopMarks_pos (hm z hz f hf) (hm z' hz' f' hf') hg hg' hc hc'
      hφ hφ'

end FurtherTheorems.TangleCobordism
