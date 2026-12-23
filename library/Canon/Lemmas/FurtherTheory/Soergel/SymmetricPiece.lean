/-
The symmetric bigrading of reduced HOMFLY-PT homology.
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Perm.CycleSign
import Canon.Lemmas.Soergel.Yified.Lefschetz.Symmetry
import Canon.Soergel.ReducedHomology

/-!
# The symmetric bigrading of reduced homology

In the grading of Dunfield, Gukov and Rasmussen the part of degree `q ^ i t ^ j a ^ m`, for the
variables `q = Q²`, `t = T²Q⁻²` and `a = AQ⁻²`, of the reduced homology of a word whose permutation
is one cycle has `a`-degree `2 m`, quantum degree `2 (i - j)` and homological degree `m - 2 j`.
The parts with half-integral exponents decompose the homology, and so do the sums of the parts at
`(i, j)` and `(i - 1/2, j - 1/2)` for integers `i` and `j`. An operator of the degree of `F 2`
raises `i` and lowers `j` by one.

## Main results

* `FurtherTheory.isInternal_reducedPiece_half`, `FurtherTheory.isInternal_reducedPiece_pair`.
* `FurtherTheory.mem_reducedPiece_pair_succ`.
-/

noncomputable section

namespace FurtherTheory

open Soergel

variable {k : Type} [CommRing k] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {r : Fin n}

/-- A permutation whose points all lie in one cycle has one cycle. -/
theorem natCard_quotient_sameCycle_eq_one {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, σ⁻¹.SameCycle r i) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨Quotient.mk _ r, fun c => Quotient.inductionOn c fun i =>
    Quotient.sound (Equiv.Perm.sameCycle_inv.mp (hσ i)).symm⟩

/-- The exponent sum of a braid on `n` strands with `c` cycles has the parity of `n - c`. -/
theorem even_exponentSum_add_card (β : Braid.BraidGroup n) :
    Even (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) +
      (n + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β))))) := by
  have hsign : Equiv.Perm.sign.comp (Braid.BraidGroup.toPerm n) =
      (zpowersHom ℤˣ (-1)).comp (Braid.BraidGroup.exponentSum n) := by
    ext1 i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Braid.BraidGroup.toPerm_σ_eq_swap,
      Braid.BraidGroup.exponentSum_σ,
      Equiv.Perm.sign_swap (by rw [Ne, Fin.ext_iff]; simp)]
    simp
  have h := congrArg (fun f : Braid.BraidGroup n →* ℤˣ => f β) hsign
  let E := Finite.equivFin (Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)))
  have h' := Equiv.Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle
    (Braid.BraidGroup.toPerm n β) (fun c => (E.symm c).out) fun i =>
      ⟨E (Quotient.mk _ i), by
        beta_reduce
        rw [E.symm_apply_apply]
        exact Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid _) i, fun c hc => by
        rw [← E.symm_apply_eq, ← Quotient.out_eq (E.symm c)]
        exact Quotient.sound hc⟩
  have h'' : (-1 : ℤˣ) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) =
      (-1 : ℤˣ) ^ ((n + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (Braid.BraidGroup.toPerm n β))) : ℕ) : ℤ) := by
    rw [zpow_natCast, ← h']
    exact h.symm
  rw [← Int.negOnePow_def, ← Int.negOnePow_def, Int.negOnePow_eq_iff] at h''
  rw [Int.even_iff] at h'' ⊢
  push_cast at h''
  omega

/-- For `c` of the parity of `n` plus the exponent sum, the parts of these degrees decompose the
reduced homology: `a`-degrees of the other parity do not occur. -/
theorem isInternal_reducedPiece_half {c : ℤ} (hc : Even (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) + (n + c))) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      reducedPiece k n w r (2 * d.1 - c + 1) (d.2.1 - d.2.2 + c - 1) (d.1 - d.2.2) := by
  have h := Internal.isInternal_iSup_fiber _ (isInternal_reducedPiece k n w r)
    (fun d => ((d.1 + c - 1) / 2, d.2.1 - c + 1 + ((d.1 + c - 1) / 2 - d.2.2),
      (d.1 + c - 1) / 2 - d.2.2))
  convert h using 1
  funext d
  obtain ⟨m, I, J⟩ := d
  refine le_antisymm (le_iSup₂_of_le (2 * m - c + 1, I - J + c - 1, m - J)
    (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    le_rfl) (iSup₂_le ?_)
  rintro ⟨a, q, t⟩ he
  simp only [Prod.mk.injEq] at he
  rcases Int.even_or_odd (a + c - 1) with ⟨A, hA⟩ | ha
  · dsimp only
    rw [show a = 2 * m - c + 1 by omega, show q = I - J + c - 1 by omega,
      show t = m - J by omega]
  · rw [reducedPiece_eq_bot_of_parity r rfl fun j hj => ?_]
    · exact bot_le
    · rw [Int.even_iff] at hc
      rw [Int.odd_iff] at ha
      omega

/-- The parity for a word whose permutation is one cycle. -/
theorem even_exponentSum_add_one (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) :
    Even (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) + (n + 1)) := by
  have h := even_exponentSum_add_card (Braid.BraidGroup.mk n (FreeGroup.mk w))
  rwa [natCard_quotient_sameCycle_eq_one hσ] at h

/-- The sums of two parts of the homological degrees `m - 2 j` and `m - 2 j + 1`, for integral
exponents `i` and `j`, decompose the reduced homology of a word whose permutation is one cycle. -/
theorem isInternal_reducedPiece_pair (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      reducedPiece k n w r (2 * d.1) (2 * (d.2.1 - d.2.2)) (d.1 - 2 * d.2.2) ⊔
        reducedPiece k n w r (2 * d.1) (2 * (d.2.1 - d.2.2)) (d.1 - 2 * d.2.2 + 1) := by
  have h := Internal.isInternal_iSup_fiber _ (isInternal_reducedPiece k n w r)
    (fun d => (d.1 / 2, (d.1 / 2 - d.2.2 + 1) / 2 + d.2.1 / 2, (d.1 / 2 - d.2.2 + 1) / 2))
  convert h using 1
  funext d
  obtain ⟨m, i, j⟩ := d
  dsimp only
  refine le_antisymm (sup_le ?_ ?_) (iSup₂_le ?_)
  · exact le_iSup₂_of_le (2 * m, 2 * (i - j), m - 2 * j)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
      le_rfl
  · exact le_iSup₂_of_le (2 * m, 2 * (i - j), m - 2 * j + 1)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
      le_rfl
  · rintro ⟨a, q, t⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hm, hi, hj⟩ := he
    rcases Int.even_or_odd a with ⟨A, rfl⟩ | ha
    · rcases Int.even_or_odd q with ⟨s, rfl⟩ | hq
      · rw [show A + A = 2 * m by omega]
        rcases show t = m - 2 * j ∨ t = m - 2 * j + 1 by omega with rfl | rfl
        · refine le_sup_of_le_left ?_
          rw [show s + s = 2 * (i - j) by omega]
        · refine le_sup_of_le_right ?_
          rw [show s + s = 2 * (i - j) by omega]
      · rw [reducedPiece_eq_bot_of_odd n w r hσ _ _ _ hq]
        exact bot_le
    · rw [reducedPiece_eq_bot_of_parity r rfl fun y hy => ?_]
      · exact bot_le
      · have he := even_exponentSum_add_one hσ
        rw [Int.even_iff] at he
        rw [Int.odd_iff] at ha
        omega

/-- An operator of degree `(0, 4, 2)` takes the sum for the exponents `(i, j)` to that for
`(i + 1, j - 1)`. -/
theorem mem_reducedPiece_pair_succ {F : Module.End k (ReducedHomology k n w r)}
    (hF : ∀ a q t : ℤ, ∀ z ∈ reducedPiece k n w r a q t,
      F z ∈ reducedPiece k n w r a (q + 4) (t + 2))
    {m i j : ℤ} {z : ReducedHomology k n w r}
    (hz : z ∈ reducedPiece k n w r (2 * m) (2 * (i - j)) (m - 2 * j) ⊔
      reducedPiece k n w r (2 * m) (2 * (i - j)) (m - 2 * j + 1)) :
    F z ∈ reducedPiece k n w r (2 * m) (2 * (i + 1 - (j - 1))) (m - 2 * (j - 1)) ⊔
      reducedPiece k n w r (2 * m) (2 * (i + 1 - (j - 1))) (m - 2 * (j - 1) + 1) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, show 2 * (i + 1 - (j - 1)) = 2 * (i - j) + 4 by ring,
    show m - 2 * (j - 1) = m - 2 * j + 2 by ring, add_right_comm (m - 2 * j) 2 1]
  exact Submodule.add_mem_sup (hF _ _ _ u hu) (hF _ _ _ v hv)

end FurtherTheory
