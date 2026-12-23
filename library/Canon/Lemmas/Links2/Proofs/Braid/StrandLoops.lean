import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.StrandLoop
import Canon.Published2.Braid.StrandLoops

/-!
# The loops of one strand round the others in two versions

In both versions a free group maps to the pure braids in which a single strand moves. Officially a
letter gives the full twist of this strand with another one. In the proofs the strand is carried to
the last position, makes its loop there and goes back.

## Main results

* `Published2.Links.StrandLoops.groupEquiv_strandLoops`: the two homomorphisms agree.
-/

namespace Published2.Links.StrandLoops

open _root_.Braid (PureBraidGroup.A)
open _root_.Braid.BraidGroup (σ)
open _root_.Braid.Combing
open Bridge.Braid (groupEquiv)
open Canon.BraidGroup (strandLoop strandLoop_apply lastLoop toLast toLast_succ natGen
  natGen_of_lt)
open Published2.Braid (strandLoops)

variable {n : ℕ}

/-- Conjugation by a generator carries the twists of one strand to those of the next one. -/
theorem conj_A (k : Fin n) {i : ℕ} (hi : i < n) :
    σ (n := n + 1) ⟨i, hi⟩ *
        PureBraidGroup.A ⟨i, by omega⟩ ((⟨i, by omega⟩ : Fin (n + 1)).succAbove k) *
        (σ (n := n + 1) ⟨i, hi⟩)⁻¹ =
      PureBraidGroup.A ⟨i + 1, by omega⟩ ((⟨i + 1, by omega⟩ : Fin (n + 1)).succAbove k) := by
  have hv : ∀ j (hj : j < n + 1), ((⟨j, hj⟩ : Fin (n + 1)).succAbove k).val =
      if k.val < j then k.val else k.val + 1 := fun j hj => by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> rfl
  rw [← gen_of_lt hi]
  rcases lt_trichotomy k.val i with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, i = k.val + d + 1 := ⟨i - k - 1, by omega⟩
    rw [A_eq_pureGen' k.val d rfl (by rw [hv, if_pos h]),
      A_eq_pureGen' k.val (d + 1) rfl (by rw [hv, if_pos (by omega)]), pureGen_succ]
  · subst h
    have h₁ := hv k (by omega)
    have h₂ := hv (k + 1) (by omega)
    rw [if_neg (lt_irrefl _)] at h₁
    rw [if_pos (Nat.lt_succ_self _)] at h₂
    have e := A_eq_pureGen (s := (⟨k, by omega⟩ : Fin (n + 1))) k.val 0 rfl h₁
    rw [e, A_eq_pureGen' k.val 0 rfl h₂, pureGen_zero]
    group
  · obtain ⟨e, he⟩ : ∃ e, k.val = i + e + 1 := ⟨k - i - 1, by omega⟩
    rw [A_eq_pureGen i (e + 1) rfl (by rw [hv, if_neg (by omega)]; omega),
      A_eq_pureGen (i + 1) e rfl (by rw [hv, if_neg (by omega)]; omega)]
    exact conj_pureGen_self (gen_commute _) (gen_braid _) (by omega)

/-- The full twist of the strands `i` and `k` is the loop of the last strand round the strand `k`,
carried back to the position `i`. -/
theorem groupEquiv_A (i : Fin (n + 1)) (k : Fin n) :
    groupEquiv (n + 1) (PureBraidGroup.A i (i.succAbove k)) =
      (toLast n i)⁻¹ * lastLoop n k * toLast n i := by
  let P (i : ℕ) (hi : i < n + 1) : Prop :=
    groupEquiv (n + 1) (PureBraidGroup.A ⟨i, hi⟩ ((⟨i, hi⟩ : Fin (n + 1)).succAbove k)) =
      (toLast n i)⁻¹ * lastLoop n k * toLast n i
  have hs : ∀ i (hi : i < n), groupEquiv (n + 1) (σ (n := n + 1) ⟨i, hi⟩) = natGen (n + 1) i :=
    fun i hi => (Bridge.Braid.groupEquiv_σ _).trans (natGen_of_lt (n := n + 1) hi).symm
  have hP : ∀ i (hi : i < n + 1), P i hi ↔ P 0 n.succ_pos := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      simp only [P]
      rw [← conj_A k (show i < n by omega), map_mul, map_mul, map_inv, hs,
        toLast_succ n (show i < n by omega)]
      rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq]
      simp only [mul_inv_rev, mul_assoc]
  refine (hP i i.isLt).2 ((hP (k + 1) (by omega)).1 ?_)
  have hk : ((⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove k).val = k := by
    simp [Fin.succAbove, Fin.lt_def]
  simp only [P]
  rw [A_eq_pureGen' k.val 0 rfl hk, pureGen_zero, gen_of_lt (show k.val < n + 1 - 1 by omega),
    map_mul, hs, lastLoop, pow_two]
  group

/-- **The loops of a strand agree.** For every strand and every word, the isomorphism of the braid
groups that keeps the Artin generators sends the official loop of the strand to that of the
proofs. -/
theorem groupEquiv_strandLoops (i : Fin (n + 1)) (z : FreeGroup (Fin n)) :
    groupEquiv (n + 1) (strandLoops i z) = strandLoop i z := by
  refine DFunLike.congr_fun (f := ((groupEquiv (n + 1)).toMonoidHom.comp
    (Subgroup.subtype _)).comp (strandLoops i)) (FreeGroup.ext_hom _ _ fun k => ?_) z
  refine Eq.trans ?_ ((groupEquiv_A i k).trans ?_)
  · exact congrArg (fun b => groupEquiv (n + 1) (Subtype.val b)) FreeGroup.lift_apply_of
  · rw [strandLoop_apply, FreeGroup.lift_apply_of]

end Published2.Links.StrandLoops
