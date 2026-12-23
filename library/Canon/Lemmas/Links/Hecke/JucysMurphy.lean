import Canon.Lemmas.Braid.SortBraid
import Canon.Published.Hecke.JucysMurphy

/-!
# The recursion of the Jucys–Murphy elements

The transposition of the strands `i < j + 1` is the transposition of `i` and `j` between two copies
of the transposition of the neighbours `j` and `j + 1`. So the Jucys–Murphy elements of a Hecke
algebra of type `A` satisfy `L_0 = 0` and `L_(j+1) = b⁻¹ (T_j L_j T_j + T_j)`.

## Main results

* `Published.Hecke.jucysMurphy_zero`, `Published.Hecke.jucysMurphy_succ`: the recursion.
-/

open Garside.Perm HeckeAlgebraB

namespace Published.Hecke

variable {n : ℕ}

/-- The positive braid of the transposition of two neighbouring strands is a generator. -/
theorem positivePermBraid_swap_neighbours (k : Fin n) :
    _root_.Hecke.positivePermBraid (Equiv.swap k.castSucc k.succ) =
      Braid.BraidGroup.σ (n := n + 1) k :=
  permBraid_adjSwap (Braid.braidRel_σ n) k

/-- The positive braid of the transposition of `i` and `k + 1`, for `i < k`, is the one of `i` and
`k` between two copies of a generator. -/
theorem positivePermBraid_swap_of_lt {i : Fin (n + 1)} (k : Fin n) (h : i < k.castSucc) :
    _root_.Hecke.positivePermBraid (Equiv.swap i k.succ) = Braid.BraidGroup.σ (n := n + 1) k *
      (_root_.Hecke.positivePermBraid (Equiv.swap i k.castSucc) *
        Braid.BraidGroup.σ (n := n + 1) k) := by
  have h' : i < k.succ := h.trans Fin.castSucc_lt_succ
  have hi : adjSwap k i = i := Equiv.swap_apply_of_ne_of_ne h.ne h'.ne
  have hk : Equiv.swap i k.castSucc k.succ = k.succ :=
    Equiv.swap_apply_of_ne_of_ne h'.ne' Fin.castSucc_lt_succ.ne'
  have e : Equiv.swap i k.succ = adjSwap k * (Equiv.swap i k.castSucc * adjSwap k) := by
    rw [← mul_assoc, adjSwap, Equiv.swap_mul_swap_mul_swap h.ne h'.ne, Equiv.swap_comm]
  have h₁ : invCount (Equiv.swap i k.castSucc * adjSwap k) =
      invCount (Equiv.swap i k.castSucc) + 1 :=
    invCount_mul_adjSwap_of_lt (by rwa [Equiv.swap_apply_right, hk])
  have h₂ : invCount (adjSwap k * (Equiv.swap i k.castSucc * adjSwap k)) =
      invCount (Equiv.swap i k.castSucc * adjSwap k) + 1 := by
    refine invCount_adjSwap_mul_of_lt ?_
    rwa [mul_inv_rev, adjSwap_inv, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, hk, hi, adjSwap_succ]
  have hσ := Braid.braidRel_σ n
  rw [e, _root_.Hecke.positivePermBraid, permBraid_mul hσ (by rw [h₂, invCount_adjSwap, add_comm]),
    permBraid_mul hσ (by rw [h₁, invCount_adjSwap]), permBraid_adjSwap hσ]
  rfl

variable {R : Type*} [CommRing R] (a b : R) [Invertible b]

/-- The Jucys–Murphy element of the first strand is zero. -/
theorem jucysMurphy_zero : jucysMurphy a b (0 : Fin (n + 1)) = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.1 hi) (Fin.not_lt_zero i)

/-- The recursion of the Jucys–Murphy elements: `L_(j+1) = b⁻¹ (T_j L_j T_j + T_j)`. -/
theorem jucysMurphy_succ (j : Fin n) :
    jucysMurphy a b j.succ = ⅟b • (T a b (n := n + 1) j * jucysMurphy a b j.castSucc *
      T a b (n := n + 1) j + T a b (n := n + 1) j) := by
  have hσ : braidHom a b (n + 1) (Braid.BraidGroup.σ (n := n + 1) j) = T a b (n := n + 1) j := by
    simp [braidHom, braidUnitHom, unitT]
  have hI : Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
    ext i
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [jucysMurphy, hI, Finset.sum_insert (by simp), positivePermBraid_swap_neighbours, hσ,
    smul_add, jucysMurphy, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine (add_comm _ _).trans (congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp))
  have hi' : i < j.castSucc := Finset.mem_Iio.1 hi
  rw [positivePermBraid_swap_of_lt j hi', map_mul, map_mul, hσ, mul_smul_comm, smul_mul_assoc,
    smul_smul, ← pow_succ', Fin.val_succ, Fin.val_castSucc, mul_assoc,
    Nat.sub_add_comm (show i.1 ≤ j.1 from hi'.le)]

end Published.Hecke
