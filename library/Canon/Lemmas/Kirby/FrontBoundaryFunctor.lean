/-
The front boundary functor on relative 2-handlebodies with smooth attaching maps.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Equivalence

/-!
# The front boundary functor on smooth relative 2-handlebodies

The front boundary functor is defined on classes of Kirby tangles.  The relative 2-handlebodies with
smooth attaching maps form an equivalent category.  The front boundary of one of them is the
cobordism that a Kirby tangle of it presents.

## Main result

* `Kirby.boundaryFunctor_map_handlebody_eq_iff`: front boundaries of relative 2-handlebodies.
-/

open CategoryTheory FiniteTypeFoundations StatementNotions FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbyHandles (NormalForm)

namespace Kirby

/-- **The front boundary functor takes a relative 2-handlebody to its front boundary.**  Let `W` be
a relative 2-handlebody with smooth attaching maps, from which isotopies, cancelling pairs and
slides lead to one that is built from the framed tangle of the Kirby tangle `x`, and let `D` be a
diagram of `x`, closed off by the identity diagrams.  The functor takes `W` to the class `M` of
relative cobordisms exactly if `D` presents `M`: if `M` is the front boundary of the 4-dimensional
handlebody that arises from the collar of `M_{s,t}` by 2-handles along the tangle, its dots
erased. -/
theorem boundaryFunctor_map_handlebody_eq_iff {s t : Genus}
    {W W' : Handlebody s.handles t.handles} (hW : W.TwoEquivalent W')
    {x : NormalForm (2 * s.handles) (2 * t.handles)} (hx : x.Realises W')
    {D : KirbyDiagram (2 * s.handles) (2 * t.handles)}
    (hD : KirbyTangleCat.homMk D = idClass s.handles ≫ x.toHom ≫ idClass t.handles)
    {M : CobordismClass t.handles s.handles} :
    boundaryFunctor.map (handlebodyEquivalence.functor.map (Genus.homMk W)) = M ↔
      PresentsCobordism D M := by
  have h : PresentsCobordism D
      (boundaryFunctor.map (handlebodyEquivalence.functor.map (Genus.homMk W))) := by
    have hf := isFrontBoundary_choose (handlebodyEquivalence.functor.map (Genus.homMk W))
    refine hf D (IsFrontBoundary.mem_representatives ?_)
    rw [Genus.homMk_eq_homMk_iff.2 hW, tangle_handlebodyEquivalence_map,
      kirbyTangle_eq_of_realises hx]
    exact hD
  exact ⟨fun e => e ▸ h, h.unique⟩

end Kirby
