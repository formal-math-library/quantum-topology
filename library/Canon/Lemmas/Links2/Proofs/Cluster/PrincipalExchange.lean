import Canon.Cluster.FieldSeedMutationAt
import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence

/-!
# Exchanges of real values and exchangeable indices with principal coefficients

The proof of sign coherence exchanges one entry of a family of real numbers,
`GarsideBaxter.DonaldsonThomas.exchangeValues`, and labels the columns of extended matrices by
`GarsideBaxter.DonaldsonThomas.principalIndices`.

## Main results

* `exchangeValues_eq`, `exchangeValues_comp`: the exchange is the first part of the official seed
  mutation `Cluster.SkewSymmetrizableSeed.mutationAt` over the field of real numbers.
* `principalIndices_eq`, `principalCoefficientMatrix_inlIndex`: the labels are the exchangeable ones
  of the official fixed data with principal coefficients, when all indices of the data are
  exchangeable.
-/

namespace Published2.Links.PrincipalExchange

open GarsideBaxter.DonaldsonThomas

/-- The exchange of real values is the new family of the official seed mutation over the real
numbers, for every family, matrix and exchangeable label. -/
theorem exchangeValues_eq {m : ℕ} {ex : Finset (Fin m)} (B : Matrix (Fin m) ex ℤ) (k : ex)
    (x : Fin m → ℝ) :
    exchangeValues B k x = (Cluster.SkewSymmetrizableSeed.mutationAt k x B).1 :=
  rfl

/-- The same for any finite set of labels, numbered by `e`: the exchange is the new family of the
official seed mutation of the numbered family and matrix. -/
theorem exchangeValues_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {m : ℕ}
    (e : ι ≃ Fin m) (B : Matrix ι ex ℤ) (k : ex) (x : ι → ℝ) :
    exchangeValues B k x =
      (Cluster.SkewSymmetrizableSeed.mutationAt (ex := ex.map e.toEmbedding)
        ⟨e k, Finset.mem_map_of_mem _ k.2⟩ (x ∘ e.symm)
        (Matrix.of fun i j => B (e.symm i) ⟨e.symm j, by
          obtain ⟨a, ha, h⟩ := Finset.mem_map.1 j.2
          rw [← h]
          simpa using ha⟩)).1 ∘ e := by
  have hp : ∀ f : ι → ℝ, ∏ i, f i = ∏ i, f (e.symm i) := fun f => (e.symm.prod_comp f).symm
  funext a
  by_cases h : a = k
  · subst h
    simp [exchangeValues, Cluster.SkewSymmetrizableSeed.mutationAt, hp]
  · simp [exchangeValues, Cluster.SkewSymmetrizableSeed.mutationAt, h]

variable {I : Type*} [Fintype I]

/-- The labels are the exchangeable labels of the official fixed data with principal coefficients,
those of the first copy, when all labels of the data are exchangeable. -/
theorem principalIndices_eq :
    principalIndices I = (Finset.univ : Finset I).map Function.Embedding.inl :=
  rfl

/-- The column of the label of `j` in the official matrix with principal coefficients is the column
`j` of the matrix `B` of the data, above a multiple of the `j`-th unit vector. -/
theorem principalCoefficientMatrix_inlIndex [DecidableEq I] (B : Matrix I (Finset.univ : Finset I) ℤ)
    (d : I → ℕ+) (a j : I) :
    Cluster.principalCoefficientMatrix B d (.inl a) (inlIndex j) = B a ⟨j, Finset.mem_univ j⟩ ∧
      Cluster.principalCoefficientMatrix B d (.inr a) (inlIndex j) =
        if a = j then ((Cluster.multiplierLcm d / d a : ℕ) : ℤ) else 0 :=
  ⟨rfl, rfl⟩

end Published2.Links.PrincipalExchange
