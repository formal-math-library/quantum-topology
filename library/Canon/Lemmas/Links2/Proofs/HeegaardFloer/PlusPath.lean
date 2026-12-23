import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain
import Canon.Published2.AlmostComplexPath.Space

/-!
# Paths of almost complex structures on the symmetric product

In the proof of the invariance of the plus homology of a pointed diagram, a path of almost complex
structures is any family of endomorphisms of the tangent spaces of the symmetric product of the
surface of the diagram. The official space of paths consists of those families that are almost
complex structures and smooth. The paths of the analytic data, at which the proof takes the plus
homology, are all of this kind.

## Main results

* `Published2.Links.HeegaardFloer.plusPath_eq`: the type of the families.
* `Published2.Links.HeegaardFloer.mem_pathSpace`: the paths of the data are official.
-/

open scoped Manifold

namespace Published2.Links.HeegaardFloer

open Published2.AlmostComplexPath

/-- For every pointed diagram `D` with `d` curves of each kind on the surface `S` the type
`FloerAnalysis.FlavourLevels.PlusPath D` is the official type of the families `J_s` of endomorphisms
of the tangent spaces of `Sym^d S`. -/
theorem plusPath_eq (D : FloerAnalysis.PointedDiagram) :
    FloerAnalysis.FlavourLevels.PlusPath D =
      _root_.HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) :=
  rfl

/-- For every pointed diagram `D` and all analytic data, the paths of the data, among them the
regular paths that compute the plus homology, lie in the official space of paths of almost complex
structures on `Sym^d S`. -/
theorem mem_pathSpace {D : FloerAnalysis.PointedDiagram} (A : FloerAnalysis.AnalyticData D)
    {J : FloerAnalysis.FlavourLevels.PlusPath D} (hJ : A.IsPath J) :
    J ∈ pathSpace 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
  hJ.1

end Published2.Links.HeegaardFloer
