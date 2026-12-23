/-
The chord between two strands as a series of Jacobi diagrams is the element `Ω_ij`.
-/
import Canon.Lemmas.Links2.Proofs.StrandTerm.Omega

/-!
# The chord between two strands as a series

`Aarhus.chordSeries i j` is the chord between two of `m` strands as an element of the completed
algebra of Jacobi diagrams, so that it has an exponential.  It is concentrated in degree one, where
it is the official element `Ω_ij`, `StrandChord.LinesAlgebra.omega`.

## Main results

* `Published2.Links.StrandTerm.component_chordSeries`: the parts of the series.
-/

open StrandChord Jacobi Jacobi.StrandResolution

namespace Published2.Links.StrandTerm

/-- **The chord between two strands as a series** is `Ω_ij` in degree one and zero in all other
degrees; the algebra of chord diagrams on `m` lines is identified with that of Jacobi diagrams. -/
theorem component_chordSeries {m : ℕ} (i j : Fin m) (d : ℕ) :
    GradedCompletion.component _ d (Aarhus.chordSeries i j) =
      if d = 1 then downAlgEquiv ℂ (Fin m) (LinesAlgebra.omega ℂ i j) else 0 := by
  rw [downAlgEquiv_omega]
  exact GradedCompletion.component_ofHomogeneous _ _ _

end Published2.Links.StrandTerm
