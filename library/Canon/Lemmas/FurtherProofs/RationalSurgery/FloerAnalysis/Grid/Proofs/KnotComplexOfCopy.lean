/-
A normalised copy of the hat complex makes up the knot-filtered complex of the diagram.
-/
import Canon.GridConcordance.HatComplex
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.GridConcordance.Algebra.Equivalence

/-!
# The knot-filtered complex from a normalised copy of the hat complex

Let a diagram with one pair of basepoints of a knot have, for a path with finite and transversal
moduli spaces, a copy of its hat complex which is a hat complex of the knot as read on grid
diagrams.  Then the gradings of the copy, with the minus differential, make up the knot-filtered
complex of the diagram, and the copy is its hat complex.

## Main results

* `FloerAnalysis.Grid.isHatKnotComplex_of_equivalent`: hat complexes of a knot up to equivalence.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A complex equivalent to a hat complex of a knot is one. -/
theorem isHatKnotComplex_of_equivalent {C C' : GridConcordance.FilteredComplex}
    (h : IsHatKnotComplex K C) (e : C.Equivalent C') : IsHatKnotComplex K C' :=
  ⟨h.1, fun n G hG i => (h.2 n G hG i).trans e⟩

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

omit [Subsingleton (Fin D.k)] in
/-- The hat differential of the knot-filtered complex counts as that of the hat complex: for a
class between generators the index and the multiplicity are unique. -/
theorem knotHatDifferential_eq :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (D.w i₀) J =
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => D.w i₀) J := by
  unfold IsKnotFilteredComplex.hatDifferential hatFloerDifferential
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
  refine HatDifferential.diskCount_congr fun φ h1 => ?_
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (D.w_notMem i₀)
  refine ⟨fun h0 => ⟨fun μ hμ => ?_, fun _ => ⟨fun n => ?_, fun n => ?_⟩⟩,
    fun h => ((h.2 0).1 0).2 rfl⟩
  · exact (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ).unique hμ h1
  all_goals exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hwa hwb hn h0,
    fun hn => hn ▸ h0⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
