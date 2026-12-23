/-
Deleting one strand of a braid, in two forms.
-/
import Canon.Lemmas.Braid.DeleteStrand
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Links3.Braid.KeepStrandsMul

/-!
# Deleting one strand of a braid, in two forms

`Published3.Braid.keepStrands S h β` is the braid of the strands of `β` that start at the places in
`S`. A strand of a braid on `n + 1` strands is deleted when all others are kept, which leaves a
braid on `n` strands. `Braid.deleteHom n` is an action of the braids on pairs of a place, from which
a strand is followed through the braid, and a braid on `n` strands, which collects what is left of
the letters when this strand is deleted.

## Main results

* `Published.Links.DeleteStrand.deleteHom_apply`: the action of a braid, through
  `Published3.Braid.keepStrands`.
-/

open Braid (BraidGroup deleteHom)
open Braid.BraidGroup (toPerm)
open Finset
open Published3.Braid (keepStrands keptCrossing)

namespace Published.Links.DeleteStrand

variable {n : ℕ}

/-- All places but one. -/
theorem card_compl_singleton (k : Fin (n + 1)) : #({k}ᶜ : Finset (Fin (n + 1))) = n := by
  rw [card_compl, card_singleton, Fintype.card_fin, Nat.add_sub_cancel]

/-- What is left of a generator when a strand is deleted, in the two forms. -/
theorem deletedGen_eq (i : Fin n) (k : Fin (n + 1)) :
    Braid.deletedGen n i k = keptCrossing n {k}ᶜ (i : Fin (n + 1 - 1)) := by
  have hc : #{a ∈ ({k}ᶜ : Finset (Fin (n + 1))) | a.val < i.val} =
      if k.val < i.val then i.val - 1 else i.val := by
    have h : {a ∈ ({k}ᶜ : Finset (Fin (n + 1))) | a.val < i.val} =
        ({a | a.val < i.val} : Finset (Fin (n + 1))).erase k := by
      ext a
      simp only [mem_filter, mem_compl, mem_singleton, mem_erase, mem_univ, true_and]
    rw [h, card_erase_eq_ite, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
    simp
  rw [keptCrossing, hc, Braid.deletedGen]
  simp only [mem_compl, mem_singleton, Fin.ext_iff]
  by_cases h : k.val = i.val ∨ k.val = i.val + 1
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h]
    exact (if_pos (by omega)).symm

/-- The action of a braid in `Braid.deleteHom` on a place and a braid: the strand that starts at the
place is followed to the place where it ends, and the braid of the other strands is appended. -/
theorem deleteHom_apply (β : BraidGroup (n + 1)) (k : Fin (n + 1)) (x : BraidGroup n) :
    (deleteHom n β).unop (k, x) =
      ((toPerm (n + 1) β)⁻¹ k, x * keepStrands {k}ᶜ (card_compl_singleton k) β) := by
  have hmul (β γ : BraidGroup (n + 1)) (k : Fin (n + 1)) :
      keepStrands {k}ᶜ (card_compl_singleton k) (β * γ) =
        keepStrands {k}ᶜ (card_compl_singleton k) β *
          keepStrands {(toPerm (n + 1) β)⁻¹ k}ᶜ (card_compl_singleton _) γ :=
    Published3.Braid.keepStrands_mul _ _ β γ fun a => by
      rw [mem_compl, mem_compl, mem_singleton, mem_singleton, Equiv.Perm.eq_inv_iff_eq]
  induction β using Braid.BraidGroup.induction_σ generalizing k x with
  | one => simp [Published3.Braid.keepStrands_one]
  | gen i =>
    rw [deleteHom, BraidGroup.lift_σ, toPerm, BraidGroup.lift_σ, Published3.Braid.keepStrands_σ,
      ← deletedGen_eq]
    refine Prod.ext ?_ rfl
    exact DFunLike.congr_fun (Equiv.swap_inv _ _).symm k
  | mul β γ hβ hγ =>
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hβ, hγ, hmul, map_mul, mul_inv_rev,
      Equiv.Perm.mul_apply, mul_assoc]
  | inv β hβ =>
    rw [map_inv, MulOpposite.unop_inv, Equiv.Perm.inv_eq_iff_eq, hβ]
    have h := hmul β⁻¹ β k
    rw [inv_mul_cancel, Published3.Braid.keepStrands_one, map_inv, inv_inv] at h
    rw [map_inv, inv_inv, mul_assoc, ← h, mul_one, ← Equiv.Perm.mul_apply, inv_mul_cancel,
      Equiv.Perm.one_apply]

end Published.Links.DeleteStrand
