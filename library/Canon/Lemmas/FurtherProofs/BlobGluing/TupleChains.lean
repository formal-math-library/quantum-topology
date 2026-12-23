/-
Signed tuples as chains on finite sets.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.SetChains
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Signed tuples as chains on finite sets

Adding the entries of a tuple one after the other to a chain is alternating in the tuple.

## Main definitions

* `FurtherProofs.BlobGluing.addTuple`: adding the entries of a tuple.
-/

noncomputable section

namespace FurtherProofs.BlobGluing

variable {R : Type*} [CommRing R] {γ : Type*} [LinearOrder γ] {L : Type*} [AddCommGroup L]
  [Module R L]

variable (R L) in
/-- Adding the entries of a tuple, the last one first. -/
def addTuple : ∀ {m : ℕ}, (Fin m → γ) → (Finset γ →₀ L) →ₗ[R] (Finset γ →₀ L)
  | 0, _ => LinearMap.id
  | _ + 1, B => addPoint R L (B 0) ∘ₗ addTuple fun i => B i.succ

theorem addTuple_succ {m : ℕ} (B : Fin (m + 1) → γ) (z : Finset γ →₀ L) :
    addTuple R L B z = addPoint R L (B 0) (addTuple R L (fun i => B i.succ) z) := rfl

/-- Exchanging neighbours changes the sign. -/
theorem addTuple_swap (z : Finset γ →₀ L) : ∀ {m : ℕ} (B : Fin (m + 1) → γ) (i : Fin m),
    addTuple R L (fun j => B (Equiv.swap i.castSucc i.succ j)) z = -addTuple R L B z
  | m + 1, B, i => by
    induction i using Fin.cases with
    | zero =>
      have h : ∀ j : Fin m, Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ = j.succ.succ := fun j =>
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h =>
          Fin.succ_ne_zero j (Fin.succ_injective _ h)
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      simp only [addTuple_succ, h, Equiv.swap_apply_left, Fin.succ_zero_eq_one,
        Equiv.swap_apply_right]
      exact addPoint_addPoint _ _ _
    | succ i =>
      have h : ∀ j : Fin (m + 1), Equiv.swap i.succ.castSucc i.succ.succ j.succ =
          (Equiv.swap i.castSucc i.succ j).succ := fun j => by
        rw [← Fin.succ_castSucc]
        exact (Fin.succ_injective _).swap_apply i.castSucc i.succ j
      have h0 : Equiv.swap i.succ.castSucc i.succ.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero _).symm
      rw [addTuple_succ, addTuple_succ B, h0]
      simp only [h]
      rw [addTuple_swap z (fun j => B j.succ) i, map_neg]

/-- The entries can be permuted, up to the sign of the permutation. -/
theorem addTuple_perm {m : ℕ} (B : Fin m → γ) (σ : Equiv.Perm (Fin m)) (z : Finset γ →₀ L) :
    addTuple R L (fun j => B (σ j)) z = (Equiv.Perm.sign σ : ℤ) • addTuple R L B z := by
  rcases m with _ | m
  · rw [Subsingleton.elim σ 1]
    simp
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hσ using Submonoid.closure_induction generalizing B with
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    rw [addTuple_swap, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    simp
  | one => simp
  | mul σ τ _ _ hσ hτ =>
    simp only [Equiv.Perm.mul_apply]
    rw [hτ fun j => B (σ j), hσ, smul_smul, Equiv.Perm.sign_mul, Units.val_mul, mul_comm]

/-- The differential of a tuple added to a cycle forgets the entries one by one. -/
theorem setDiff_addTuple {z : Finset γ →₀ L} (hz : setDiff R L z = 0) :
    ∀ {m : ℕ} (B : Fin (m + 1) → γ), setDiff R L (addTuple R L B z) =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • addTuple R L (fun j => B (i.succAbove j)) z
  | 0, B => by
    rw [addTuple_succ, setDiff_addPoint]
    simp [addTuple, hz]
  | m + 1, B => by
    rw [addTuple_succ, setDiff_addPoint, setDiff_addTuple hz, map_sum]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    simp only [Fin.succAbove_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, addTuple_succ]
    simp

/-- The entries of a tuple without repetitions give their set, up to a sign. -/
theorem exists_addTuple_single : ∀ {m : ℕ} (B : Fin m ↪ γ), ∃ ε : ℤˣ, ∀ x : L,
    addTuple R L B (Finsupp.single ∅ x) = (ε : ℤ) • Finsupp.single (Finset.univ.map B) x
  | 0, B => ⟨1, by simp [addTuple]⟩
  | m + 1, B => by
    obtain ⟨ε, hε⟩ := exists_addTuple_single ((Fin.succEmb m).trans B)
    have hB : B 0 ∉ Finset.univ.map ((Fin.succEmb m).trans B) := fun h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
      exact Fin.succ_ne_zero i (B.injective hi)
    have huniv : Finset.univ.map B = insert (B 0) (Finset.univ.map ((Fin.succEmb m).trans B)) := by
      rw [Fin.univ_succ, Finset.map_cons, ← Finset.map_map, Finset.cons_eq_insert]
      rfl
    refine ⟨ε * (-1) ^ ((Finset.univ.map ((Fin.succEmb m).trans B)).filter (· < B 0)).card,
      fun x => ?_⟩
    rw [addTuple_succ]
    refine (congrArg (addPoint R L (B 0)) (hε x)).trans ?_
    rw [map_zsmul, addPoint_single_of_notMem hB, smul_smul, huniv, placeSign]
    simp

end FurtherProofs.BlobGluing

end
