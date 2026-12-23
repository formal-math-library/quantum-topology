/-
Isotopies to the identity of the proofs and ambient isotopies of the library.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Port.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Maps isotopic to the identity with compact support

In the proofs a map is isotopic to the identity inside a set `U` when it ends a smooth family of
diffeomorphisms that starts at the identity and moves points of one compact subset of `U` only.
These are the maps of `Published2.AmbientIsotopy.IsIsotopicToIdIn`, on every manifold and for every
set `U`; with no condition on the place of the support they are those for the whole manifold.

## Main statements

* `Published2.Links.Manifold.canonIsIsotopicToIdIn_iff`,
  `Published2.Links.Manifold.portIsIsotopicToIdIn_iff`
* `Published2.Links.Manifold.canonIsCompactlyIsotopicToId_iff`,
  `Published2.Links.Manifold.portIsCompactlyIsotopicToId_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map of a manifold is isotopic to the identity inside `U` in the sense of the proofs exactly
when it is in the official sense. -/
theorem canonIsIsotopicToIdIn_iff {U : Set M} {h : M → M} :
    Canon.IsIsotopicToIdIn I U h ↔ AmbientIsotopy.IsIsotopicToIdIn I U h := by
  constructor
  · rintro ⟨Φ, hΦ, hΦ', h0, rfl, K, hK, hKU, hfix⟩
    obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq_of_symm Φ hΦ hΦ' h0
    exact ⟨F, ⟨K, hKU, hK, fun t x hx => by rw [hF, hfix t x hx]⟩, congrArg _ (hF 1)⟩
  · rintro ⟨F, ⟨K, hKU, hK, hfix⟩, rfl⟩
    exact ⟨F.stage, F.contMDiff_stage, F.contMDiff_stage_symm, fun x => by rw [F.stage_zero]; rfl,
      rfl, K, hK, hKU, hfix⟩

/-- The same for the other copy of the notion of the proofs. -/
theorem portIsIsotopicToIdIn_iff {U : Set M} {h : M → M} :
    Port.IsIsotopicToIdIn I U h ↔ AmbientIsotopy.IsIsotopicToIdIn I U h :=
  canonIsIsotopicToIdIn_iff

/-- A map of a manifold is isotopic to the identity with compact support in the sense of the proofs
exactly when it is in the official sense inside the whole manifold. -/
theorem canonIsCompactlyIsotopicToId_iff {h : M → M} :
    Canon.IsCompactlyIsotopicToId I h ↔ AmbientIsotopy.IsIsotopicToIdIn I univ h :=
  ⟨fun hh => canonIsIsotopicToIdIn_iff.1 hh.isIsotopicToIdIn_univ,
    fun hh => (canonIsIsotopicToIdIn_iff.2 hh).isCompactlyIsotopicToId⟩

/-- The same for the other copy of the notion of the proofs. -/
theorem portIsCompactlyIsotopicToId_iff {h : M → M} :
    Port.IsCompactlyIsotopicToId I h ↔ AmbientIsotopy.IsIsotopicToIdIn I univ h :=
  canonIsCompactlyIsotopicToId_iff

end Published2.Links.Manifold
