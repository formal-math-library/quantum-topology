/-
Triples of families of circles placed at one side of a surgered manifold.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.Basic

/-!
# Triples placed at a side of a surgered manifold

A based manifold `X₀` comes from another one `X` by surgery on a knot, and both are identified off
the knot and its dual knot.  A set `U` of `X₀` away from the dual knot is then a set of both
manifolds.  Three families of circles on its frontier can make a Heegaard diagram of each of them,
with the first family on the side of `U`: the second family is for `X₀` and the third one for `X`.
Such triples, for the manifolds with the opposite orientations, are what the turned around
two-handle counts triangles in.

## Main definitions

* `FurtherProofs.ContactClass.IsTurnedTriple E D U e`: triples placed at the side `U` by `e`.
* `FurtherProofs.ContactClass.placedGenerators U e s`: the generators of one structure.
-/

open Set Function HeegaardFloer FloerAnalysis
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- The triple `D` is *placed at the side* `U` of the surgered manifold by `e`: off the tube of the
dual knot the first two families make a diagram of the surgered manifold placed at `U`, and the
first and the third one a diagram of the manifold of the knot placed at the same set, both manifolds
with the opposite orientations.  There is one basepoint and the triple is admissible. -/
structure IsTurnedTriple (E : DualTube X X₀ T) (D : MultiDiagram 3) (U : Set X₀.carrier)
    (e : D.Surface → X₀.carrier) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The triple is admissible. -/
  isAdmissible : D.IsAdmissible
  /-- The tube of the dual knot is on the other side. -/
  disjoint : Disjoint E.tube.closedTube (closure U)
  /-- The first two families are a diagram of the surgered manifold. -/
  placed : MOV.IsPlaced (M := (reversed X₀).toClosed) (D.pair 0 1 (by decide)) ∅ U e
  /-- The first and the third family are a diagram of the manifold of the knot. -/
  placed_base : MOV.IsPlaced (M := (reversed X).toClosed) (D.pair 0 2 (by decide)) ∅
    (E.toBase '' U) (E.toBase ∘ e)

/-- The generators of the first two families, placed at the side `U` by `e`, whose points have the
class `s`. -/
def placedGenerators {D : MultiDiagram 3} (U : Set X₀.carrier) (e : D.Surface → X₀.carrier)
    (s : X₀.SpinClass) : Set (D.Generator 0 1) :=
  {x | ∃ (m : Fin D.k) (p : Fin D.d → D.Surface), SymmetricProductSpace.mk p = x.1 ∧
    IsGeneratorSpinClass (closure U) Uᶜ (fun i => e ∘ D.curve 0 i) (fun i => e ∘ D.curve 1 i)
      (e (D.w m)) (e ∘ p) s}

end FurtherProofs.ContactClass

end
