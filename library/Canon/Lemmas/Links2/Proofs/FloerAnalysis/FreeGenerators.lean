/-
The generators of a pointed diagram with a small pair of circles.
-/
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.NewPair

/-!
# The generators of a free stabilisation

The proofs add to a pointed Heegaard diagram two small circles in a holomorphic coordinate which
meets no circle and no basepoint of the diagram.  This is a free pair in the official sense, and the
generators of the new diagram, an old one with one of the two common points of the new circles, are
the official ones.

## Main results

* `Published2.Links.FreeStabilisation.generatorEquiv_pairDataEquiv`: the generators with a free
  pair.
* `Published2.Links.FreeStabilisation.isFree_freePairData`: the small pair is free.
* `Published2.Links.FreeStabilisation.generatorEquiv_freeCommon`: the generators with the small
  pair.
-/

open FloerAnalysis FloerAnalysis.Link Metric Set Published2.FreeStabilisation

namespace Published2.Links.FreeStabilisation

variable {D : PointedDiagram}

/-- **The generators with a free pair**: if a pair of circles and a basepoint that the proofs add to
a diagram is free, their generators of the new diagram are the official ones. -/
theorem generatorEquiv_pairDataEquiv (P : BP.PairData D) (hP : (pairDataEquiv D P).1.IsFree) :
    NewPair.generatorEquiv hP = P.generatorEquiv := by
  refine Equiv.ext fun ⟨⟨x, hx⟩, θ⟩ => ?_
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact Subtype.ext (appendPoint_mk p θ.1).symm

variable {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ} (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l)

/-- **The small pair is free**: the two small circles that the proofs add in a holomorphic
coordinate off the circles and the basepoints of a diagram form a free pair in the official
sense. -/
theorem isFree_freePairData : (pairDataEquiv D (freePairData hc hdis h)).1.IsFree :=
  isFree_smallPair hc hdis h

/-- **The generators with the small pair**: in the proofs a generator of the diagram with the small
pair is given by a generator of the old diagram and a truth value, which stands for one of the two
common points of the new circles.  It is the official generator given by the old one and this
point. -/
theorem generatorEquiv_freeCommon (x : D.Generator) (b : Bool) :
    NewPair.generatorEquiv (isFree_freePairData hc hdis h) (x, freeCommon hc hdis h b) =
      freeGenerators hc hdis h (x, b) :=
  tensor_freeCommon hc hdis h x b

end Published2.Links.FreeStabilisation
