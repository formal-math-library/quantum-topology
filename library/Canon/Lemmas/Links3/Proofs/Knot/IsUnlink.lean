import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Knot.AffineFamily
import Canon.Published3.Knot.IsUnlink

/-!
# Trivial links of period one

The trivial links `Canon.Link.IsUnlink` of period one are the official ones
(`Published3.IsUnlink`), whose isotopies keep the numbers and directions of the components: a
trivial link stays trivial when its components are renumbered or reversed.
-/

open scoped Manifold

namespace Published3.Links

variable {n : ℕ}

/-- The standard trivial link stays trivial when its components are renumbered and reversed. -/
private theorem reorient_reindex_unlink_isotopic (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (((Knot.unlink n).reindex σ).reorient ε).IsotopicB (Knot.unlink n) := by
  have h : ∀ i t, Knot.unlink n i t = Knot.xyCircle (3 * (i : ℝ)) t := fun i =>
    congrFun (Knot.unlinkCurve_eq_xyCircle i)
  exact (Knot.Link.reorient_isotopic_of_xyCircle _ _ (fun i => h (σ i)) ε).trans
    (Knot.Link.isotopic_of_xyCircle _ _ _ _ (fun i => h (σ i)) h)

/-- **Trivial links.** A link is trivial exactly when its form of period one is. -/
theorem isUnlink_toPeriodOne_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsUnlink ↔ IsUnlink L := by
  refine Knot.Link.isUnlink_toPeriodOne_iff.trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨σ, ε, h⟩ := (Knot.Link.unorientedEquivalent_trivialLink_iff_unlink.1 h).symm
    exact Knot.Link.isotopic_trivialLink_iff.2
      (h.symm.trans (reorient_reindex_unlink_isotopic σ ε))
  · exact (Knot.Link.IsotopicB.equivalent h).unorientedEquivalent

end Published3.Links
