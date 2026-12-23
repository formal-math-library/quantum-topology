import Canon.Lemmas.Jacobi.ChordInclusion
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.Unfuse

/-!
# Chord diagrams span the space of closed diagrams

A closed diagram without trivalent vertices has the class of the closed diagram of a chord
diagram (`Jacobi.exists_ofChordDiagram_eq_of_isEmpty`), and by the STU relations every closed
diagram is a combination of such diagrams. Hence the classes of the closed diagrams of the chord
diagrams span the space of closed diagrams (`Jacobi.span_range_ofChordDiagram`), and a linear map
on this space is determined by its values on chord diagrams
(`Jacobi.ClosedSpace.hom_ext_ofChordDiagram`).
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable (k : Type*) [CommRing k]

/-- A closed diagram without trivalent vertices has the class of the closed diagram of a chord
diagram: the legs are the ends of the chords and the edges are the chords. -/
theorem exists_ofChordDiagram_eq_of_isEmpty (E : TangleDiagram Unit) (hE : IsEmpty E.V) :
    ∃ D : OnCircles 1,
      TangleSpace.of k (fun _ : Unit => SiteKind.circle) (ofChordDiagram D) =
        TangleSpace.of k _ E :=
  let ⟨D, h, _⟩ := existsUnique_iso_ofChordDiagram E
  ⟨D, TangleSpace.of_iso h⟩

/-- The classes of the closed diagrams of the chord diagrams span the space of closed
diagrams. -/
theorem span_range_ofChordDiagram :
    Submodule.span k (Set.range fun D => (TangleSpace.of k _ (ofChordDiagram D) : ClosedSpace k))
      = ⊤ := by
  rw [eq_top_iff, ← TangleSpace.span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  refine Submodule.span_le.mpr ?_ (TangleSpace.of_mem_span_isEmpty (fun _ => Or.inr rfl) D)
  rintro _ ⟨E, hE, rfl⟩
  obtain ⟨C, hC⟩ := exists_ofChordDiagram_eq_of_isEmpty k E hE
  exact Submodule.subset_span ⟨C, hC⟩

variable {k}

/-- Two linear maps on the space of closed diagrams that agree on the chord diagrams are
equal. -/
theorem ClosedSpace.hom_ext_ofChordDiagram {M : Type*} [AddCommGroup M] [Module k M]
    {f g : ClosedSpace k →ₗ[k] M}
    (h : ∀ D,
      f (TangleSpace.of k _ (ofChordDiagram D)) = g (TangleSpace.of k _ (ofChordDiagram D))) :
    f = g :=
  LinearMap.ext_on_range (span_range_ofChordDiagram k) h

end Jacobi
