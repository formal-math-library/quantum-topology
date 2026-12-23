/-
The graph isomorphism of cut systems of a homeomorphism and the action of mapping classes.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Surface.CutSystem.Action

/-!
# The action of homeomorphisms on cut systems

The proofs let a homeomorphism of surfaces act on the graphs of cut systems. For the homeomorphisms
of one compact surface this is the official action of their mapping classes.

## Main results

* `Published2.Links.Surface.mapIso_eq_mk_smul`: the two actions agree.
-/

open Surface
open scoped Manifold

namespace Published2.Links.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
  {o : Manifold.Orientation I S} {P : Set S} {g : ℕ}

/-- The graph isomorphism of a homeomorphism of a compact surface to itself sends a cut system to
its image under the mapping class of the homeomorphism. -/
theorem mapIso_eq_mk_smul (f : homeoGroup o P) (s : CutSystem S g) :
    CutSystem.mapIso (f : S ≃ₜ S) g s = (QuotientGroup.mk f : HomeoMod o P) • s :=
  rfl

end Published2.Links.Surface
