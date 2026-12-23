import Canon.Lemmas.KLR.OneStrand

/-!
# One red strand and one black strand: diagrams that are not zero in `T̃^λ`

For one red strand and one black strand, over a nontrivial ring, the straight diagrams and the
crossing of the black strand with the red strand are not zero in the algebra `T̃^λ` of Stendhal
diagrams modulo local relations: Webster's representation by matrices over the polynomial ring
sends them to matrix units.
-/

universe u v

open Polynomial

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) (i : I)

/-- For one black strand, the homomorphism `R(i) → k[x]` sends the idempotent to `1`. -/
theorem toPolynomial_idem (s : KLRAlgebra.Seq ({i} : Multiset I)) :
    KLRAlgebra.toPolynomial Q i (KLRAlgebra.idem Q s) = 1 := by
  simp [KLRAlgebra.toPolynomial]

/-- For one red strand and one black strand, over a nontrivial ring, the straight diagrams are
not zero in `T̃^λ`. -/
theorem idem_ne_zero_of_one [Nontrivial k] (s : StendhalTriple lam ({i} : Multiset I)) :
    idem Q lam s ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => matrixRep Q lam (KLRAlgebra.toPolynomial Q i) x
    (s.kappa 0) (s.kappa 0)) h
  simp only [matrixRep_idem, toPolynomial_idem, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h1
  exact one_ne_zero h1

/-- For one red strand and one black strand, over a nontrivial ring, the crossing in which the
black strand passes to the left of the red strand is not zero in `T̃^λ`. -/
theorem up_ne_zero_of_one [Nontrivial k] {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step 0 t) : up Q lam h ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => matrixRep Q lam (KLRAlgebra.toPolynomial Q i) x
    (t.kappa 0) (s.kappa 0)) h0
  simp only [matrixRep_up, toPolynomial_idem, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h1
  exact one_ne_zero h1

end StendhalAlgebra

end KLR
