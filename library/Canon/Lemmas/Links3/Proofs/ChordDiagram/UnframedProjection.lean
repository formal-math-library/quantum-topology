import Canon.Lemmas.Checks.Jacobi.CompletedChordSpace
import Canon.Lemmas.Jacobi.ChordSubstitution.Descent
import Canon.Lemmas.Jacobi.OneTermPart
import Canon.Published2.ChordSeries.Unframe

/-!
# The projection onto unframed diagrams for chord and for Jacobi diagrams

The official projection `Published2.ChordSeries.unframeSeries` takes every term of a series of chord
diagrams to its class modulo the diagrams with an isolated chord.  A proof in the library works with
series of Jacobi diagrams on a circle, and has for them the map `Jacobi.oneTermParts` to the classes
modulo the one-term relation.  Over a field of characteristic zero the isomorphisms between chord
diagrams and Jacobi diagrams carry the one map to the other.
-/

namespace Published3.Links.UnframedProjection

open ChordDiagram Jacobi

variable (k : Type*) [Field k] [CharZero k]

/-- The isomorphism from the series of chord diagrams on a circle, modulo the four-term relations,
to the series of Jacobi diagrams on a circle. -/
noncomputable def seriesEquiv : ChordDiagram.Space.Completed k 1 ≃ₗ[k]
    GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) :=
  LinearEquiv.ofBijective (ofCompletedChordSpace k)
    (Checks.ChordSeries.ofCompletedChordSpace_bijective k)

/-- **The two projections agree.**  The isomorphism of series `seriesEquiv k`, and in each degree
the isomorphism from the unframed chord diagrams to the Jacobi diagrams modulo the one-term relation
that takes each chord diagram to its class, carry the official projection to `oneTermParts`. -/
theorem exists_linearEquiv_oneTermParts :
    ∃ e : ∀ n, ReducedSpace.degree k 1 n ≃ₗ[k] ClosedSpace.FIQuotient k n,
      (∀ n D, e n (unframedClass k n D) = oneTermChordClass k n D) ∧
        ∀ x, oneTermParts k (seriesEquiv k x) =
          fun n => e n (Published2.ChordSeries.unframeSeries k 1 x n) := by
  choose e he using exists_linearEquiv_oneTermChordClass k
  refine ⟨e, he, fun x => funext fun n => ?_⟩
  let f : ChordDiagram.Space.degree k 1 n →ₗ[k] ClosedSpace.FIQuotient k n :=
    ClosedSpace.FIQuotient.mk k n ∘ₗ
      (ofChordSpace k).restrict fun x hx => ofChordSpace_mem_degreePart k n x hx
  let g : ChordDiagram.Space.degree k 1 n →ₗ[k] ClosedSpace.FIQuotient k n :=
    (e n).toLinearMap ∘ₗ
      (ChordDiagram.Space.toReduced k 1).restrict fun x hx =>
        (ReducedSpace.degree_eq_map 1 n).ge ⟨x, hx, rfl⟩
  have hfg : f = g := LinearMap.ext_on Submodule.span_span_coe_preimage fun a ha => by
    obtain ⟨a, _⟩ := a
    obtain ⟨D, rfl, rfl⟩ := ha
    exact (he _ ⟨D, rfl⟩).symm
  refine Eq.trans ?_ (LinearMap.congr_fun hfg (x n))
  exact congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext
    (PowerSeries.coeff_mk (R := ClosedSpace k) n fun d => ofChordSpace k (x.term d)))

end Published3.Links.UnframedProjection
