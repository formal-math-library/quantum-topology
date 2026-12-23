import Canon.Lemmas.BMW.TangleHom
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# The diagram with one cap and one cup

The proofs use the planar matching with a cap at the bottom points `i`, `i + 1`, a cup at the top
points above them and vertical strands elsewhere. As an element of the Temperley–Lieb algebra it is
the official generator, and the map from this algebra to the official Kauffman tangle algebra that
reads a diagram without crossings as a tangle sends it to the official element `E i`.

## Main results

* `gen_eq_basis_capCup`: the official generators are the basis vectors of these matchings.
* `existsUnique_algHom_capCup`: exactly one homomorphism from the Temperley–Lieb algebra to the
  Kauffman tangle algebra sends these matchings to the elements `E i`.
-/

namespace Published2.Links.TemperleyLieb

open Canon

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The official generator of the Temperley–Lieb algebra with index `i` is the basis vector of the
planar matching with a cap and a cup at the points `i` and `i + 1`. -/
theorem gen_eq_basis_capCup (δ : R) (i : Fin (n - 1)) :
    TemperleyLiebB.TL.gen R δ i (by omega) =
      TemperleyLiebB.TL.basis R δ n (matchingEquiv n n (PlanarMatching.capCup i)) := by
  rw [matchingEquiv_capCup]
  rfl

/-- For all parameters there is exactly one homomorphism from the Temperley–Lieb algebra to the
official Kauffman tangle algebra that sends the planar matching with a cap and a cup at the points
`i` and `i + 1` to the tangle class `E i`, for every `i`. -/
theorem existsUnique_algHom_capCup (lam : Rˣ) (δ z : R) (n : ℕ) :
    ∃! f : TemperleyLiebB.TL R δ n →ₐ[R] KauffmanTangleAlgebra R lam δ z n, ∀ i : Fin (n - 1),
      f (TemperleyLiebB.TL.basis R δ n (matchingEquiv n n (PlanarMatching.capCup i))) =
        KauffmanTangleAlgebra.E lam δ z i := by
  have h := BWMAlgebra.relations_tangle lam δ z n
  let a : ℕ → KauffmanTangleAlgebra R lam δ z n := fun i =>
    if hi : i < n - 1 then KauffmanTangleAlgebra.E lam δ z ⟨i, hi⟩ else 0
  have ha : ∀ i (hi : i < n - 1), a i = KauffmanTangleAlgebra.E lam δ z ⟨i, hi⟩ := fun i hi =>
    dif_pos hi
  obtain ⟨f, hf⟩ := TemperleyLiebB.TL.exists_algHom_of_relations (k := R) (δ := δ) (n := n) a
    (fun i hi => by
      rw [ha i (by omega)]
      exact h.e_mul_e _)
    (fun i j hi hj hij => by
      rw [ha i (by omega), ha j (by omega)]
      exact h.e_e_e _ _ (by rcases hij with rfl | rfl <;> simp [Nat.dist]))
    (fun i j hi hj hij => by
      rw [ha i (by omega), ha j (by omega)]
      exact h.e_comm _ _ (Nat.succ_le_of_lt hij))
  refine ⟨f, fun i => ?_, fun g hg => ?_⟩
  · rw [← gen_eq_basis_capCup, hf, ha i i.isLt]
  · refine AlgHom.ext_of_adjoin_eq_top TemperleyLiebB.TL.adjoin_gen_eq_top ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [hf, ha i (by omega), ← hg, ← gen_eq_basis_capCup]

end Published2.Links.TemperleyLieb
