import Canon.Lemmas.Jacobi.OneTermPart
import Canon.Lemmas.Vassiliev.GradedSymbol

/-!
# The section of the projection onto unframed chord diagrams

Over a field of characteristic zero the chord diagrams with `n` chords modulo the four-term and the
one-term relations are the Jacobi diagrams of degree `n` on a circle modulo the one-term relation.
Along this isomorphism the section given by deframing for the Jacobi diagrams is the one for the
chord diagrams.
-/

namespace Published3.Links

open ChordDiagram Jacobi

/-- The isomorphism from the unframed chord diagrams with `n` chords to the Jacobi diagrams of
degree `n` on the circle modulo the one-term relation, which carries the class of each chord diagram
to its class, carries the one section of the projection to the other. -/
theorem exists_linearEquiv_oneTermLift (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    ∃ e : ReducedSpace.degree k 1 n ≃ₗ[k] ClosedSpace.FIQuotient k n,
      (∀ D, e (unframedClass k n D) = oneTermChordClass k n D) ∧
        ∀ x, (oneTermLift k n (e x) : ClosedSpace k) = ofChordSpace k (unframedSection k 1 x) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_oneTermChordClass k n
  refine ⟨e, he, fun x => ?_⟩
  have hx : x ∈ Submodule.span k (Set.range (unframedClass k n)) := by
    rw [Vassiliev.span_range_unframedClass]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [he]
    refine (oneTermLift_mk k _ rfl).trans (congrArg (ofChordSpace k) ?_)
    exact (unframedSection_toReduced k _).symm
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

end Published3.Links
