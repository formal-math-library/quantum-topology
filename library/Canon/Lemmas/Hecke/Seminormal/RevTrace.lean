/-
Trace families are invariant under the reversal of words.
-/
import Canon.Lemmas.Hecke.Reverse
import Canon.Lemmas.Hecke.Seminormal.SchurTrace

/-!
# Reversal and traces

The Jucys–Murphy elements are palindromes, so the reversal of words fixes the algebra they
generate and with it every diagonal matrix unit.

* `HeckeAlgebraB.ContentRep.rev_matUnit_self`: reversal fixes the diagonal matrix units.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- Reversal fixes the Jucys–Murphy elements. -/
theorem rev_jm (t : Rˣ) (m j : ℕ) : rev ((t : R) - 1) (t : R) (jm t m j) = jm t m j := by
  induction j with
  | zero => rw [jm_zero, map_zero]
  | succ j ih =>
    have hg : rev ((t : R) - 1) (t : R) (genN ((t : R) - 1) t m j) = genN ((t : R) - 1) t m j := by
      unfold genN
      split
      · rw [rev_T]
      · rw [map_zero]
    rw [jm_succ, map_smul, map_add, rev_mul, rev_mul, ih, hg, mul_assoc]

/-- Reversal fixes the diagonal matrix units. -/
theorem rev_matUnit_self (ht : Admissible t) {m : ℕ} (U : Std m) :
    rev ((t : R) - 1) (t : R) (matUnit ht U U) = matUnit ht U U := by
  classical
  set A := Algebra.adjoin R (Set.range fun j : Fin m => jm t m j.val) with hA
  let L : Fin m → A := fun j => ⟨jm t m j.val, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  obtain ⟨y, hy⟩ := (AlgHom.mem_range _).1 (MatrixRep.single_self_mem_range
    ((seminormalRep ht m).comp A.val) L (fun j U => qnum t (U.content j))
    (fun j => seminormalRep_jm ht j) (fun U V hUV => by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (Std.content_injective.ne hUV)
      exact ⟨j, ht.isUnit_qnum_sub hj⟩) U)
  have hval : (y : HeckeAlgebraB R ((t : R) - 1) t m) = matUnit ht U U := by
    apply seminormalRep_injective ht
    rw [seminormalRep_matUnit ht rfl]
    exact hy
  have key : ∀ x ∈ A, rev ((t : R) - 1) (t : R) x = x ∧
      ∃ d, seminormalRep ht m x = Matrix.diagonal d := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨rev_jm t m j.val, _, seminormalRep_jm ht j⟩
    | algebraMap r =>
      exact ⟨rev_algebraMap _ _ r, fun _ => r, by
        rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
        rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx, d, hd⟩ := hx
      obtain ⟨hy, e, he⟩ := hy
      exact ⟨by rw [map_add, hx, hy], _, by rw [map_add, hd, he, Matrix.diagonal_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx, d, hd⟩ := hx
      obtain ⟨hy, e, he⟩ := hy
      refine ⟨?_, _, by rw [map_mul, hd, he, Matrix.diagonal_mul_diagonal]⟩
      rw [rev_mul, hx, hy]
      apply seminormalRep_injective ht
      rw [map_mul, map_mul, hd, he, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
  rw [← hval]
  exact (key _ y.2).1

end ContentRep

namespace ContentRep

variable {K : Type*} [Field K] [CharZero K] {S : Type*} [CommRing S] [Algebra K S] {t : Kˣ}
  {τ : ∀ n, HeckeAlgebraB K ((t : K) - 1) t n →ₗ[K] S}

end ContentRep

end HeckeAlgebraB
