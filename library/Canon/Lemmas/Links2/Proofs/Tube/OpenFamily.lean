/-
Families of disjoint open solid tori: the version of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeValues
import Canon.Published2.SolidTori.Core
import Canon.Published2.SolidTori.OpenFamily

/-!
# Families of disjoint open solid tori

The embedded tube families of the proofs are the official families of disjoint open solid tori, and
the exterior of their cores is the official complement of the cores of the closed solid tori inside
them.

## Main results

* `Published2.Links.Tube.isEmbeddedTubeFamily_iff_isOpenFamily`
* `Published2.Links.Tube.coresExterior_eq_coresComplement`
-/

namespace Published2.Links.Tube

variable {Z : Type} {ι : Type*}

/-- A family of maps is an embedded tube family in the sense of the proofs exactly if it is an
official family of disjoint open solid tori, for all maps of the open solid torus into a space. -/
theorem isEmbeddedTubeFamily_iff_isOpenFamily [TopologicalSpace Z] (τ : ι → Circle × ℂ → Z) :
    Canon.IsEmbeddedTubeFamily τ ↔ SolidTori.IsOpenFamily τ :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The exterior of the cores of open solid tori in the sense of the proofs is the official
complement of the cores of the closed solid tori of radius one inside them, for all families of
maps. -/
theorem coresExterior_eq_coresComplement (τ : ι → Circle × ℂ → Z) :
    Canon.coresExterior τ = SolidTori.coresComplement fun i p => τ i (p.1, p.2) :=
  rfl

end Published2.Links.Tube
