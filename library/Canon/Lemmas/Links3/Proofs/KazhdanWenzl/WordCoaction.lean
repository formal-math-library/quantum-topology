/-
The coaction of the quantum special linear group on words as a tensor power.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# Words as a tensor power

The coaction of `O_q(SL_n)` on the words of length `m` is the one of the `m`-th tensor power of the
vector comodule, as this power is defined in every monoidal category.

## Main result

* `Published3.Links.WordCoaction.exists_iso_tensorPow`: the isomorphism of comodules.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup OqSL

universe u

namespace Published3.Links.WordCoaction

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- A word of length `m + 1` as its first letter and the word of the other letters. -/
noncomputable def wordConsEquiv (m : ℕ) :
    ((Fin (m + 1) → Fin n) →₀ k) ≃ₗ[k] (Fin n → k) ⊗[k] ((Fin m → Fin n) →₀ k) :=
  (Finsupp.domLCongr (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).symm).trans
    ((finsuppTensorFinsupp' k (Fin n) (Fin m → Fin n)).symm.trans
      (TensorProduct.congr (Finsupp.linearEquivFunOnFinite k k (Fin n))
        (LinearEquiv.refl k ((Fin m → Fin n) →₀ k))))

/-- The first letter goes to its basis vector. -/
theorem wordConsEquiv_single_cons (m : ℕ) (i : Fin n) (J : Fin m → Fin n) :
    wordConsEquiv n m (Finsupp.single (Fin.cons i J : Fin (m + 1) → Fin n) (1 : k)) =
      Pi.single i 1 ⊗ₜ[k] Finsupp.single J 1 := by
  classical
  simp [wordConsEquiv, Fin.consEquiv, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- The words of length `m + 1` are the tensor product of the vector comodule with the words of
length `m`. -/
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

/-- The words of length `m` are the `m`-th tensor power of the vector comodule. -/
noncomputable def wordIso : ∀ m : ℕ,
    wordComodule q n m ≅ BraidRep.tensorPow (vectorComodule q n) m
  | 0 => wordZeroIso q n
  | m + 1 => wordConsIso q n m ≪≫ whiskerLeftIso (vectorComodule q n) (wordIso m)

/-- **The coaction on words of length `m` is that of the `m`-th tensor power of the vector
comodule.**  A word goes to the tensor product of the basis vectors of its letters. -/
theorem exists_iso_tensorPow :
    ∃ e : ∀ m : ℕ, wordComodule q n m ≅ BraidRep.tensorPow (vectorComodule q n) m,
      (∀ m, (wordComodule q n m).coact = wordCoact q n m) ∧
        ∀ (m : ℕ) (i : Fin n) (J : Fin m → Fin n),
          FDComod.Hom.toLinearMap (e (m + 1)).hom
              (Finsupp.single (Fin.cons i J : Fin (m + 1) → Fin n) (1 : k)) =
            (Pi.single i 1 : Fin n → k) ⊗ₜ[k]
              FDComod.Hom.toLinearMap (e m).hom (Finsupp.single J 1) := by
  refine ⟨wordIso q n, fun _ => rfl, fun m i J => ?_⟩
  change TensorProduct.map LinearMap.id (FDComod.Hom.toLinearMap (wordIso q n m).hom)
    (wordConsEquiv n m (Finsupp.single (Fin.cons i J) 1)) = _
  rw [wordConsEquiv_single_cons, TensorProduct.map_tmul, LinearMap.id_apply]

end Published3.Links.WordCoaction
