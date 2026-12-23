/-
Splitting off the first letter of the words in the comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.DetLineRoot

/-!
# Splitting off the first letter of a word

* `QuantumGroup.OqSL.wordConsIso`: the comodule of the words of length `m + 1` is the tensor product
  of the vector comodule with the comodule of the words of length `m`.
* `QuantumGroup.OqSL.signVec_eq_sum`: the sign vector in terms of the words.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped TensorProduct

namespace QuantumGroup.OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The linear isomorphism between the free module on the words of length `m + 1` and the tensor
product of `kⁿ` with the free module on the words of length `m`: a word goes to the tensor
product of the basis vector of its first letter and its last `m` letters. -/
noncomputable def wordConsEquiv (m : ℕ) :
    ((Fin (m + 1) → Fin n) →₀ k) ≃ₗ[k] (Fin n → k) ⊗[k] ((Fin m → Fin n) →₀ k) :=
  (Finsupp.domLCongr (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).symm).trans
    ((finsuppTensorFinsupp' k (Fin n) (Fin m → Fin n)).symm.trans
      (TensorProduct.congr (Finsupp.linearEquivFunOnFinite k k (Fin n))
        (LinearEquiv.refl k ((Fin m → Fin n) →₀ k))))

/-- Splitting off the first letter carries the word `I` with the letter `i` put in front to
`e_i ⊗ₜ e_I`. -/
theorem wordConsEquiv_single_cons (m : ℕ) (i : Fin n) (I : Fin m → Fin n) :
    wordConsEquiv n m (Finsupp.single (Fin.cons i I : Fin (m + 1) → Fin n) (1 : k)) =
      Pi.single i 1 ⊗ₜ[k] Finsupp.single I 1 := by
  classical
  simp [wordConsEquiv, Fin.consEquiv, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- The comodule of words of length `m + 1` is the tensor product of the vector comodule with
the comodule of words of length `m`: a word goes to the tensor product of the basis vector of
its first letter and its last `m` letters. -/
noncomputable def wordConsIso (m : ℕ) :
    wordComodule q n (m + 1) ≅ vectorComodule q n ⊗ wordComodule q n m :=
  FDComod.isoOfLinearEquiv (M := wordComodule q n (m + 1))
    (N := FDComod.tensorObj (vectorComodule q n) (wordComodule q n m)) (wordConsEquiv n m) (by
    refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
    obtain ⟨⟨l, L⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).surjective L
    have hL : (Fin.consEquiv fun _ : Fin (m + 1) => Fin n) (l, L) = Fin.cons l L := rfl
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      wordCoact_single, map_sum, LinearMap.rTensor_tmul, hL, wordConsEquiv_single_cons]
    have h := FDComod.tensorCoact_tmul (vectorComodule q n) (wordComodule q n m)
      (Pi.single l 1) (Finsupp.single L 1)
    rw [h, wordComodule_coact, vectorComodule_coact, wordCoact_single, vectorCoact_single,
      TensorProduct.sum_tmul, map_sum]
    simp only [TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp
      (fun x => wordConsEquiv n m (Finsupp.single x 1) ⊗ₜ[k] mono q n x (Fin.cons l L)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K _ => ?_
    have hK : (Fin.consEquiv fun _ : Fin (m + 1) => Fin n) (i, K) = Fin.cons i K := rfl
    rw [hK, wordConsEquiv_single_cons, mono_cons])

/-- The sign vector is the combination of the words with their sign coefficients. -/
theorem signVec_eq_sum :
    FRT.signVec q n = ∑ w : Fin n → Fin n, FRT.signCoeff q w • Finsupp.single w (1 : k) :=
  FRT.signVec_eq_sum q

end QuantumGroup.OqSL
