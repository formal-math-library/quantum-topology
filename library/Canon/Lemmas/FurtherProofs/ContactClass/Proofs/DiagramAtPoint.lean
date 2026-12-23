/-
Every contact structure has a contact diagram with a given basepoint.
-/
import Canon.Lemmas.HeegaardFloer.IsotopicCarried
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.DistinguishedClass
import Canon.Manifold3.ContactSpinClass

/-!
# Contact diagrams with a given basepoint

A contact diagram is moved by an isotopy that carries its basepoint to a given point.  The isotopy
fixes every `Spin^c` structure, so the distinguished generator stays in the canonical structure.

## Main results

* `FurtherProofs.ContactClass.exists_moved_isContactDiagram`: the moved diagram.
* `FurtherProofs.ContactClass.exists_isContactDiagram_basepoint`: diagrams with a given basepoint.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

variable {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A contact diagram can be moved** so that its basepoint is `w`, with the same genus and the
same `Spin^c` structures of the generator. -/
theorem exists_moved_isContactDiagram {D : AnalyticDiagram (-o)} {x : D.Generator}
    (hx : IsContactDiagram o α D x) (w : M) :
    ∃ (D' : AnalyticDiagram (-o)) (x' : D'.Generator), D'.genus = D.genus ∧
      D'.inclusion D'.basepoint = w ∧ IsContactDiagram o α D' x' ∧
      ∀ s, x ∈ D.spinGenerators s → x' ∈ D'.spinGenerators s := by
  obtain ⟨φ, hφ, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ (D.inclusion D.basepoint))
    (mem_univ w)
  obtain ⟨ψ, hψ, h0, h1⟩ := hφi.exists_family
  have hi : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ :=
    ⟨hψ, Diffeomorph.ext h0, univ, isCompact_univ, fun _ _ h => (h (mem_univ _)).elim⟩
  obtain rfl : ψ 1 = φ := Diffeomorph.ext h1
  refine ⟨pushforwardDiagram D (ψ 1) (hφo (-o)), x, rfl, hφ,
    isContactDiagram_pushforwardDiagram hi (hφo (-o)) hx, fun s hs => ?_⟩
  rwa [spinGenerators_pushforwardDiagram D (ψ 1) (hφo (-o)) (isCarriedBy_self_of_isotopic hφi s)]

/-- **Contact diagrams with a given basepoint.**  Every positive contact structure has an admissible
contact diagram with the basepoint `w`, and its generator is one of the canonical `Spin^c`
structure. -/
theorem exists_isContactDiagram_basepoint (hα : IsContactForm o α) (w : M) :
    ∃ (D : AnalyticDiagram (-o)) (x : D.Generator), D.inclusion D.basepoint = w ∧ D.IsAdmissible ∧
      IsContactDiagram o α D x ∧ ∀ s, IsContactSpinClass o α s → x ∈ D.spinGenerators s := by
  obtain ⟨D, x, -, hx, hs⟩ := exists_isContactDiagram_mem_spinGenerators hα
  obtain ⟨D', x', -, hw, hx', hs'⟩ := exists_moved_isContactDiagram hx w
  refine ⟨D', x', hw, isAdmissible_of_isContactDiagram hx', hx', fun s h => hs' s ?_⟩
  obtain ⟨-, u, hu, hαu, rfl⟩ := h
  exact hs u hu hαu

end FurtherProofs.ContactClass
