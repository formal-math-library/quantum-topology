import Canon.Lemmas.KLR.StendhalBlock

/-!
# One red strand and pairwise different labels: idempotents that are not zero in `T̃^λ`

For one red strand, black strands with pairwise different labels and `Q i j = 1` for `i ≠ j`,
over a nontrivial ring, the idempotents `e(s)` of the algebra `T̃^λ` of Stendhal diagrams modulo
local relations are not zero: Webster's representation by matrices over `R(ν)` sends `e(s)` to a
matrix with the entry `1_i`, which is not zero. Hence the idempotents of different triples
differ, and a sum of idempotents of triples is not the idempotent of a triple outside the sum.
-/

universe u v

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) {N : Multiset I}

/-- For one red strand and pairwise different labels with `Q i j = 1`, over a nontrivial ring,
no idempotent `e(s)` vanishes in `T̃^λ`. -/
theorem idem_ne_zero_of_nodup [Nontrivial k] (hN : N.Nodup) (hQ : ∀ i j, i ≠ j → Q i j = 1)
    (s : StendhalTriple lam N) : idem Q lam s ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => matrixRep Q lam (AlgHom.id k (KLRAlgebra Q N)) x
    (s.kappa 0) (s.kappa 0)) h
  simp only [matrixRep_idem, AlgHom.id_apply, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h1
  exact KLRAlgebra.idem_ne_zero_of_nodup Q hN hQ s.seq h1

/-- For one red strand and pairwise different labels with `Q i j = 1`, over a nontrivial ring,
a sum of idempotents of triples is not the idempotent of a triple that does not occur in
it. -/
theorem sum_idem_ne_idem_of_notMem [Nontrivial k] (hN : N.Nodup)
    (hQ : ∀ i j, i ≠ j → Q i j = 1) {A : Finset (StendhalTriple lam N)}
    {s : StendhalTriple lam N} (hs : s ∉ A) : ∑ t ∈ A, idem Q lam t ≠ idem Q lam s := by
  intro h
  have h1 : (∑ t ∈ A, idem Q lam t) * idem Q lam s = 0 := by
    rw [finsetSum_mul]
    exact Finset.sum_eq_zero fun t ht => idem_mul_idem_of_ne Q lam fun e => hs (e ▸ ht)
  rw [h, idem_mul_idem] at h1
  exact idem_ne_zero_of_nodup Q lam hN hQ s h1

end StendhalAlgebra

end KLR
