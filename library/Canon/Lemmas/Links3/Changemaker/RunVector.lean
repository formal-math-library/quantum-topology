import Canon.Published3.Changemaker.Expansion

/-!
# The vectors of just right standard bases

* `Published3.Changemaker.runVector_apply`: the entries of `-eⱼ + eⱼ₋₁ + ⋯ + e_k`.
* `Published3.Changemaker.runVector_dotProduct_self`: its norm is `j - k + 1`.
* `Published3.Changemaker.runVector_inj`: the vector determines `k`.
-/

open Finset Matrix

namespace Published3.Changemaker

variable {n : ℕ} {j k k' : Fin (n + 1)}

theorem runVector_apply (k j i : Fin (n + 1)) :
    runVector k j i = (if i ∈ Ico k j then 1 else 0) - if i = j then 1 else 0 := by
  rw [runVector, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.single_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq]
  ring

theorem runVector_dotProduct_self (h : k < j) :
    runVector k j ⬝ᵥ runVector k j = (j : ℤ) - k + 1 := by
  have h1 : ∀ i, runVector k j i * runVector k j i = if i ∈ Icc k j then 1 else 0 := fun i => by
    rw [runVector_apply]
    by_cases hij : i = j
    · subst hij
      simp [h.le]
    · have : i ∈ Ico k j ↔ i ∈ Icc k j := by
        rw [mem_Ico, mem_Icc, lt_iff_le_and_ne]
        tauto
      simp only [this, hij, if_false, sub_zero]
      split_ifs <;> rfl
  rw [dotProduct, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole]
  rw [Finset.filter_univ_mem, Fin.card_Icc]
  have : (k : ℕ) < j := h
  omega

theorem runVector_inj (h : k < j) (h' : k' < j) : runVector k j = runVector k' j ↔ k = k' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have h1 := (runVector_dotProduct_self h).symm.trans
    ((congrArg (fun v => v ⬝ᵥ v) e).trans (runVector_dotProduct_self h'))
  exact Fin.ext (by omega)

end Published3.Changemaker
