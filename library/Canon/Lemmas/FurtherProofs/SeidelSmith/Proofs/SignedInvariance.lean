import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedMarkovMoves
import Canon.Lemmas.FurtherProofs.SeidelSmith.Proofs.MarkovReduction

/-!
# Symplectic Khovanov cohomology with signs is a link invariant

## Main results

* `SeidelSmith.nonempty_cohomologyOver_equiv`
-/

open SymplecticKhovanov Braid FurtherProofs.SeidelSmith FurtherTheory.SymplecticKhovanov
open scoped Manifold
open HeegaardFloer (CoherentOrientation)

namespace SeidelSmith

/-- **The cohomology with signs** does not depend on the braid whose closure is the link, nor on the
data. -/
theorem nonempty_cohomologyOver_equiv {n n' c : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    (hn : 1 ≤ n) (hn' : 1 ≤ n')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c}
    (hK : IsClosure β K) (hK' : IsClosure β' K') (h : K.Equivalent K') (R : Type) [CommRing R]
    (D : InvariantData n β) (D' : InvariantData n' β')
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) := by
  refine nonempty_equiv_of_markovMoves (R := R)
    (A := fun n β => Σ D : InvariantData n β, CoherentOrientation {D.floer.J} D.floer.firstSet
      D.floer.secondSet)
    (V := fun x k => x.1.cohomologyOver R x.2 k) (fun n hn β => ?_)
    (fun n hn β x y => x.1.nonempty_cohomologyOver_equiv hn R y.1 x.2 y.2)
    (fun n hn i β x y => x.1.nonempty_cohomologyOver_equiv_conj hn R i y.1 x.2 y.2)
    (fun b n i hi β x y => x.1.nonempty_cohomologyOver_equiv_stabilise R b i hi y.1 x.2 y.2)
    hn hn' β β' c K K' hK hK' h ⟨D, o⟩ ⟨D', o'⟩ k
  obtain ⟨D, -⟩ := exists_invariantData hn (strictMono_symmetricPoints n) (sum_symmetricPoints n) β
  exact (nonempty_orientations hn D).map fun o => ⟨D, o⟩

end SeidelSmith
