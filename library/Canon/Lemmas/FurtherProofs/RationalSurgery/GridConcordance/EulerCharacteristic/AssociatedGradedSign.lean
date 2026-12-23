/-
The Euler characteristic of the associated graded object of the hat complex of a grid diagram.
-/
import Canon.Lemmas.GridConcordance.EulerCharacteristic.AssociatedGraded
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.Sign

/-!
# The Euler characteristic of `Ĉ(G)`

## Main results

* `GridConcordance.gradedEulerChar_hatPieceHomology_eq_normalizedAlexander`: the graded Euler
  characteristic of the associated graded homology is the normalised Alexander polynomial of the
  knot.
-/

open Module Grid
open scoped Manifold LaurentPolynomial

namespace FurtherProofs.RationalSurgery.GridConcordance

open _root_.GridConcordance

variable {n : ℕ} {G : Diagram n} (i : Fin n)
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The Euler characteristic of `Ĉ(G)`.**  For a grid diagram of a knot `K` the graded Euler
characteristic of the associated graded homology of `Ĉ(G)` is the normalised Alexander polynomial
of the complement of `K`, and the sign is plus. -/
theorem gradedEulerChar_hatPieceHomology_eq_normalizedAlexander (hG : G.Presents K)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    Module.gradedEulerChar (ZMod 2) (fun m a : ℤ => GradedPieceHomology (hatGrading G i)
      (hatFiltration G i)
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) m a) = Δ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (Module.gradedEulerChar_congr (k := ZMod 2) _
    (fun m a : ℤ => G.gridHomology (ZMod 2) (fun _ => 1) {i} m fun _ => (a : ℚ))
    fun m a => ?_).trans
    (gradedEulerChar_gridHomology_eq_normalizedAlexander hG i hΔ (ZMod 2) (Or.inl (by decide)))
  obtain ⟨e⟩ := nonempty_hatPieceHomology_equiv_gridHomology i hG.comp_eq m a
  exact e.finrank_eq

end FurtherProofs.RationalSurgery.GridConcordance
