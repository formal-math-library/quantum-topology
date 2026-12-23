/-
Compact orientable surfaces by genus and number of boundary circles: a second copy of the notion.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.Orientable
import Canon.Lemmas.Links2.Proofs.Surface.SurfaceType
import Canon.Lemmas.Port.Notions.Manifold.Surface

/-!
# The types of compact orientable surfaces in the second copy

`Port.IsSurfaceOfType g b S` asks for a compact connected orientable topological surface with `b`
boundary components and the first homology of genus `g`.  For every space `S` this is the official
`Surface.IsOfType S g b 0`, a standard closed surface of genus `g` without `b` open discs.
-/

namespace Published2.Links.Surface

/-- A topological space is a surface of type `(g, b)` in the sense of `Port.IsSurfaceOfType`, a
compact connected orientable surface with `b` boundary components and the first homology of genus
`g`, if and only if it is one officially, homeomorphic to the standard closed surface of genus `g`
with `b` open discs removed. -/
theorem portIsSurfaceOfType_iff {S : Type*} [TopologicalSpace S] {g b : ℕ} :
    Port.IsSurfaceOfType g b S ↔ Surface.IsOfType S g b 0 := by
  rw [← isSurfaceOfType_iff_isOfType]
  exact ⟨fun h => ⟨Manifold.portIsOrientableManifold_iff.1 h.1, h.2, h.3, h.4, h.5⟩,
    fun h => ⟨Manifold.portIsOrientableManifold_iff.2 h.1, h.2, h.3, h.4, h.5⟩⟩

end Published2.Links.Surface
