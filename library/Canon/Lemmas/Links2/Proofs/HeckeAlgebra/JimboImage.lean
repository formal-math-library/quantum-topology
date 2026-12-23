/-
The image of the Hecke algebra on words and on tensor powers.
-/
import Canon.Lemmas.QuantumMatrix.FRTComodule
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published.Hecke.TensorSpace

/-!
# The image of the Hecke algebra on words

The proofs let the Hecke algebra act on the free module on words of length `n` in `N` letters and
take the algebra of all its operators.  Officially it acts on the tensor power of `K^N` by Jimbo's
R-matrix.

## Main results

* `Published2.Links.HeckeAlgebra.map_toWords_exchangeAlgebra`: the two algebras of operators
  correspond.
-/

namespace Published2.Links.HeckeAlgebra

open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumSchurWeyl

/-- **The images of the Hecke algebra agree**: over every field and for every unit `q`, the official
algebra of operators on the tensor power is, in the basis of words, the algebra of the proofs. -/
theorem map_toWords_exchangeAlgebra {K : Type*} [Field K] (q : Kˣ) (N n : ℕ) :
    (Published.Hecke.exchangeAlgebra q N n).map (toWords K N n).toAlgHom =
      QuantumGroup.FRT.heckeRange q N n := by
  have hT (i : Fin (n - 1)) : toWords K N n (Published.Hecke.tensorRep q N n (T _ _ i)) =
      (q : K)⁻¹ • op ((q : K) ^ 2) (q : K) (fun _ : Fin N => (q : K) ^ 2) (posL i) (posR i) := by
    rw [Published.Hecke.tensorRep, lift_T]
    exact (conj_adjacentOperator q i).trans (by rw [exchange, sq])
  rw [Published.Hecke.exchangeAlgebra, ← Algebra.map_top, ← adjoin_range_T, AlgHom.map_adjoin,
    AlgHom.map_adjoin,
    QuantumGroup.FRT.heckeRange_eq_adjoin]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (hT i)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _)
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_of_eq_of_mem ((eq_inv_smul_iff₀ q.ne_zero).1 (hT i)).symm
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Set.mem_range_self i)))) _)

end Published2.Links.HeckeAlgebra
