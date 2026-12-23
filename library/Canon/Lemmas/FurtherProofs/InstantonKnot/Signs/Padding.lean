/-
A space that absorbs finitely many further numbers.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Approximable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Padding

Operators with different numbers of further unknowns and equations are compared after adding a
sequence of unknowns and a sequence of equations, each of which says that one of the new unknowns is
zero.  The sequences are bounded; finitely many numbers may be put in front of them.

## Main definitions

* `FurtherProofs.InstantonKnot.Tail`: the space of bounded sequences.
* `FurtherProofs.InstantonKnot.Tail.cons n`: to put `n` numbers in front of a sequence.
* `FurtherProofs.InstantonKnot.Tail.shift m n`: to replace the first `m` numbers by `n` zeros.

## Main results

* `FurtherProofs.InstantonKnot.Tail.shift_sub_mem`: up to an operator of finite rank a shift only
  depends on the difference of the two numbers.
-/

open scoped BoundedContinuousFunction

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The space of bounded sequences of real numbers. -/
abbrev Tail : Type := ℕ →ᵇ ℝ

namespace Tail

private theorem norm_ite_le {n : ℕ} (p : (Fin n → ℝ) × Tail) (k : ℕ) :
    ‖if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n)‖ ≤ ‖p‖ := by
  split_ifs with h
  · exact (norm_le_pi_norm p.1 _).trans (norm_fst_le p)
  · exact (p.2.norm_coe_le_norm _).trans (norm_snd_le p)

/-- The sequence which begins with some numbers and continues with another sequence. -/
private noncomputable def consFun (n : ℕ) (p : (Fin n → ℝ) × Tail) : Tail :=
  .ofNormedAddCommGroupDiscrete _ ‖p‖ (norm_ite_le p)

/-- The sequence without its first `n` numbers. -/
private noncomputable def drop (n : ℕ) (y : Tail) : Tail :=
  y.compContinuous ⟨(· + n), continuous_of_discreteTopology⟩

private theorem consFun_apply {n : ℕ} (p : (Fin n → ℝ) × Tail) (k : ℕ) :
    consFun n p k = if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n) := rfl

/-- To put `n` numbers in front of a sequence. -/
noncomputable def cons (n : ℕ) : ((Fin n → ℝ) × Tail) ≃L[ℝ] Tail :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := consFun n
      map_add' := fun p q => by
        ext k
        rw [BoundedContinuousFunction.add_apply, consFun_apply, consFun_apply, consFun_apply]
        split_ifs <;> rfl
      map_smul' := fun c p => by
        ext k
        rw [RingHom.id_apply, BoundedContinuousFunction.smul_apply, consFun_apply, consFun_apply]
        split_ifs <;> rfl
      invFun := fun y => (fun i => y i, drop n y)
      left_inv := fun p => by
        refine Prod.ext (funext fun i => ?_) (BoundedContinuousFunction.ext fun k => ?_)
        · exact (consFun_apply p i).trans (dif_pos i.2)
        · exact (consFun_apply p (k + n)).trans ((dif_neg (by omega)).trans
            (congrArg p.2 (Nat.add_sub_cancel k n)))
      right_inv := fun y => by
        ext k
        rw [consFun_apply]
        split_ifs with h
        · rfl
        · exact congrArg y (Nat.sub_add_cancel (not_lt.1 h)) } 1 1
    (fun p => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg p)).2 (norm_ite_le p))
    fun y => by
      rw [one_mul]
      exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => y.norm_coe_le_norm i)
        ((BoundedContinuousFunction.norm_le (norm_nonneg y)).2 fun k => y.norm_coe_le_norm _)

theorem cons_apply {n : ℕ} (p : (Fin n → ℝ) × Tail) (k : ℕ) :
    cons n p k = if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n) := rfl

theorem cons_symm_fst (n : ℕ) (y : Tail) (i : Fin n) : ((cons n).symm y).1 i = y i := rfl

theorem cons_symm_snd (n : ℕ) (y : Tail) (k : ℕ) : ((cons n).symm y).2 k = y (k + n) := rfl

/-- To replace the first `m` numbers of a sequence by `n` zeros. -/
noncomputable def shift (m n : ℕ) : Tail →L[ℝ] Tail :=
  (cons n : _ →L[ℝ] Tail) ∘L .inr ℝ (Fin n → ℝ) Tail ∘L .snd ℝ (Fin m → ℝ) Tail ∘L
    ((cons m).symm : Tail →L[ℝ] _)

theorem shift_apply (m n : ℕ) (y : Tail) (k : ℕ) :
    shift m n y k = if k < n then 0 else y (k - n + m) := by
  change cons n (0, ((cons m).symm y).2) k = _
  rw [cons_apply]
  split_ifs <;> rfl

private theorem shift_sub_mem_of_add (m n k : ℕ) :
    shift m n - shift (m + k) (n + k) ∈ approximable Tail Tail := by
  have h := comp_mem_approximable ((cons n : _ →L[ℝ] Tail) ∘L .inr ℝ (Fin n → ℝ) Tail ∘L
    (cons k : _ →L[ℝ] Tail) ∘L .inl ℝ (Fin k → ℝ) Tail) (mem_approximable_of_finiteDimensional
      (.fst ℝ (Fin k → ℝ) Tail ∘L ((cons k).symm : Tail →L[ℝ] _) ∘L .snd ℝ (Fin m → ℝ) Tail ∘L
        ((cons m).symm : Tail →L[ℝ] _)) (.inr inferInstance))
  convert h using 1
  ext y j
  change shift m n y j - shift (m + k) (n + k) y j =
    cons n (0, cons k ((((cons k).symm ((cons m).symm y).2).1, 0))) j
  rw [cons_apply, shift_apply, shift_apply]
  dsimp only
  rw [cons_apply]
  split_ifs with h1 h2 h3 h3 h2 <;> try omega
  · simp
  · change _ = y (j - n + m)
    simp
  · rw [show j - (n + k) + (m + k) = j - n + m by omega]
    exact sub_self _

/-- Up to an operator of finite rank a shift only depends on the difference of the two numbers. -/
theorem shift_sub_mem {m n m' n' : ℕ} (h : n + m' = n' + m) :
    shift m n - shift m' n' ∈ approximable Tail Tail := by
  rcases le_total m m' with h1 | h1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain rfl : n' = n + k := by omega
    exact shift_sub_mem_of_add m n k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain rfl : n = n' + k := by omega
    exact neg_sub (shift m' n') _ ▸ neg_mem (shift_sub_mem_of_add m' n' k)

end Tail

end FurtherProofs.InstantonKnot
