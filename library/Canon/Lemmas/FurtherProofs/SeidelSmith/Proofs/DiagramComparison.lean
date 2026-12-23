import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.FurtherProofs.SeidelSmith.Proofs.SignedInvariance

/-!
# Symplectic and combinatorial Khovanov homology

When symplectic Khovanov cohomology is isomorphic to Khovanov homology for the closure of one word,
then it is for all braids with this closure and all diagrams of the link.

## Main results

* `SeidelSmith.nonempty_cohomologyOver_equiv_homology`
-/

open SymplecticKhovanov Braid FurtherProofs.SeidelSmith FurtherTheory.SymplecticKhovanov
open scoped Manifold DirectSum
open HeegaardFloer (CoherentOrientation)

namespace SeidelSmith

variable {n m c : ℕ} {β : BraidGroup n}

/-- **One word is enough** for the comparison with Khovanov homology. -/
theorem nonempty_cohomologyOver_equiv_homology (hn : 1 ≤ n) (hm : 1 ≤ m)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c}
    (hK : IsClosure β K) {P : Diagram.PD} {oP : P.Orientation} (hP : P.IsDiagramOf oP K)
    (R : Type) [CommRing R] {w : List (Fin (m - 1) × Bool)}
    (hw : MarkovEquiv ⟨n, β⟩ ⟨m, BraidGroup.mk m (FreeGroup.mk w)⟩)
    {D₀ : InvariantData m (BraidGroup.mk m (FreeGroup.mk w))}
    {o₀ : CoherentOrientation {D₀.floer.J} D₀.floer.firstSet D₀.floer.secondSet}
    (h : ∀ k : ℤ, Nonempty (D₀.cohomologyOver R o₀ k ≃ₗ[R]
      ⨁ i : ℤ, KhovanovB.homology R (closureDiagram w) (closureOrientation w) i (i - k)))
    (D : InvariantData n β) (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] ⨁ i : ℤ, KhovanovB.homology R P oP i (i - k)) := by
  obtain ⟨K₀, hK₀⟩ := ClosedBraid.exists_isClosedBraid w
  have hK₀' : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K₀ :=
    ⟨w, K₀, rfl, hK₀, Knot.Link.IsotopicB.refl _⟩
  obtain ⟨rfl, hiso⟩ := (equivalent_closures_iff_markovEquiv_proved hn hm _ _ K K₀ hK hK₀').2 hw
  have hiso' : K.Equivalent K₀ := hiso
  obtain ⟨σ, hσ⟩ := hiso'.symm
  have e (i : ℤ) := (KhovanovB.nonempty_homologyEquiv_of_planarChain R
    (((hK₀.reindex σ).isDiagramOf.of_isotopic hσ).planarChain hP) i (i - k)).some
  exact ⟨((nonempty_cohomologyOver_equiv hn hm hK hK₀' hiso' R D D₀ o o₀ k).some.trans
    (h k).some).trans (DFinsupp.mapRange.linearEquiv e)⟩

end SeidelSmith
