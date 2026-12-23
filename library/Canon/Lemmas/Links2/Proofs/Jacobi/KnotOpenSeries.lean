/-
The series of a knot among the open diagrams with a leg on every component.
-/
import Canon.Aarhus.Proofs.RationalSurgery.KnotSeries
import Canon.Lemmas.Links2.WheeledKontsevich.LeggedPart

/-!
# The series `σ Z(K⁰)` of a knot

`Aarhus.symmetricKnotSeries K` is the series `σ Z(K⁰)` in the space of open diagrams in which every
component has a leg.  The official `Aarhus.knotOpenIntegral K` is the same series in the space of
all open diagrams.

## Main results

* `Published2.Links.KnotSeries.eq_symmetricKnotSeries_iff`: `symmetricKnotSeries K` is the one
  series of diagrams with a leg on every component that is read as `knotOpenIntegral K`.
-/

open scoped Manifold
open Jacobi Jacobi.Diagram

noncomputable section

namespace Published2.Links.KnotSeries

/-- **The series of a knot among open diagrams agree**: for every knot `K`,
`Aarhus.symmetricKnotSeries K` is the one series of diagrams with a leg on every component that,
read among all open diagrams, is the official `Aarhus.knotOpenIntegral K`. -/
theorem eq_symmetricKnotSeries_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (s : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))) :
    GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
        (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h) s = Aarhus.knotOpenIntegral K ↔
      s = Aarhus.symmetricKnotSeries K := by
  rw [← Aarhus.map_symmetricKnotSeries]
  refine ⟨fun h => GradedCompletion.ext fun d => ofOpen_injective ℂ ?_, fun h => h ▸ rfl⟩
  exact congrArg (GradedCompletion.component (FullOpenSpace.degreePart ℂ) d) h

end Published2.Links.KnotSeries
