import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring

/-!
# Values of block sums and block shuffles of permutations

The block sum `γ × τ` and the shuffle `χ_{m,n}` read on natural numbers, and the identities
between them that the laws of bimorphisms of symmetric spectra need.
-/

universe u

open Equiv Equiv.Perm

namespace FoundationalLemmas.SymmetricRing

/-- The block sum `γ × τ` acts by `γ` on the first `n` places and by `τ` on the others. -/
theorem blockSum_val (n m : ℕ) (γ : Perm (Fin n)) (τ : Perm (Fin m)) (i : Fin (n + m)) :
    (blockSum n m (γ, τ) i : ℕ) =
      if h : (i : ℕ) < n then (γ ⟨i, h⟩ : ℕ) else n + (τ ⟨i - n, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
      Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, a.isLt, dif_pos]
  · simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
      Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 3
    ext
    simp only [Nat.add_sub_cancel_left]

/-- The shuffle `χ_{m,n}` moves the first `m` places past the last `n`. -/
theorem blockShuffle_val (m n : ℕ) (i : Fin (m + n)) :
    (blockShuffle m n i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  obtain ⟨i, hi⟩ := i
  simp only [blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]

/-- The shuffle `χ_{m,n}` read in `Σ_k`, `k = m + n`. -/
theorem blockShuffleTo_val (m n k : ℕ) (h : m + n = k) (i : Fin k) :
    (blockShuffleTo m n k h i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  subst h
  simp only [blockShuffleTo, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
    blockShuffle_val]

/-- Transporting a permutation along a proof of `n = n` changes nothing. -/
theorem permCongr_finCongr_rfl {n : ℕ} (e : n = n) (γ : Perm (Fin n)) :
    (finCongr e).permCongr γ = γ :=
  Equiv.ext fun _ => rfl

/-- `χ_{m,0}` is the identity. -/
theorem blockShuffleTo_zero_right (m k : ℕ) (h : m + 0 = k) : blockShuffleTo m 0 k h = 1 := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [blockShuffleTo_val, Perm.one_apply]
  split_ifs <;> omega

/-- `χ_{q,p} χ_{p,q} = 1`. -/
theorem blockShuffleTo_mul_blockShuffleTo (p q k : ℕ) (h : p + q = k) :
    blockShuffleTo q p k ((Nat.add_comm q p).trans h) * blockShuffleTo p q k h = 1 := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [Perm.mul_apply, Perm.one_apply, blockShuffleTo_val, blockShuffleTo_val]
  split_ifs <;> omega

/-- `(τ × γ) χ_{p,q} = χ_{p,q} (γ × τ)`. -/
theorem blockSum_swap_mul (p q : ℕ) (γ : Perm (Fin p)) (τ : Perm (Fin q)) :
    (finCongr (Nat.add_comm q p)).permCongr (blockSum q p (τ, γ)) *
        blockShuffleTo p q (p + q) rfl =
      blockShuffleTo p q (p + q) rfl * blockSum p q (γ, τ) := by
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
    blockShuffleTo_val, blockSum_val]
  have e := blockShuffleTo_val p q (p + q) rfl i
  by_cases hi : (i : ℕ) < p
  · simp only [hi, if_true, dif_pos, Fin.is_lt] at e ⊢
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel, Nat.add_comm q]
  · simp only [hi, if_false, dif_neg, not_false_eq_true] at e ⊢
    have h1 : ¬ p + (τ ⟨(i : ℕ) - p, by omega⟩ : ℕ) < p := by omega
    simp only [h1, if_false, Nat.add_sub_cancel_left]
    exact dif_pos (by omega)

/-- `1 × 1 = 1`. -/
theorem blockSum_one_one (p q : ℕ) : blockSum p q (1, 1) = 1 := by
  rw [Prod.mk_one_one, map_one]

end FoundationalLemmas.SymmetricRing
