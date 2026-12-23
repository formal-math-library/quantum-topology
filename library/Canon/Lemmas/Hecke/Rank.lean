import Canon.Lemmas.Hecke.OcneanuTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.FiniteType

/-!
# The Hecke algebra on `n` strands is free of rank `n!`

From the decomposition of `Canon.Lemmas.Hecke.Induced` (the algebra with `m + 1` generators is
`m + 2` copies of the algebra with `m` generators) it follows by induction that
`HeckeAlgebraB R a b n` is a finitely generated free module over the ground ring, of rank `n!`.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- Families supported on the first `m + 2` indices are the same as functions on `Fin (m + 2)`. -/
def M0EquivPi (m : ℕ) :
    M0 (R := R) (a := a) (b := b) m ≃ₗ[R] (Fin (m + 2) → HeckeAlgebraB R a b (m + 1)) where
  toFun v i := (v : ℕ → HeckeAlgebraB R a b (m + 1)) i
  map_add' v w := rfl
  map_smul' r v := rfl
  invFun f := ⟨fun q => if h : q < m + 2 then f ⟨q, h⟩ else 0, fun q hq => by
    have : ¬ q < m + 2 := by omega
    simp [this]⟩
  left_inv v := by
    apply Subtype.ext
    funext q
    by_cases h : q < m + 2
    · simp [h]
    · simp only [h, dite_false]
      exact (v.2 q (by omega)).symm
  right_inv f := by
    funext i
    simp

/-- The Hecke algebra on at most one strand is the ground ring. -/
def equivOfLeOne {n : ℕ} (hn : n ≤ 1) : HeckeAlgebraB R a b n ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (aug n hn).toLinearMap (Algebra.linearMap R (HeckeAlgebraB R a b n))
    (by
      ext
      simp)
    (by
      ext x
      obtain ⟨r, rfl⟩ := eq_algebraMap_of_le_one hn x
      simp)

end Induced

/-- The Hecke algebra on `n` strands is a free module over the ground ring. -/
theorem free (R : Type*) [CommRing R] (a b : R) (n : ℕ) : Module.Free R (HeckeAlgebraB R a b n) := by
  induction n with
  | zero => exact Module.Free.of_equiv (Induced.equivOfLeOne (Nat.zero_le 1)).symm
  | succ n ih =>
    cases n with
    | zero => exact Module.Free.of_equiv (Induced.equivOfLeOne (le_refl 1)).symm
    | succ m =>
      have := ih
      exact Module.Free.of_equiv ((Induced.M0EquivPi m).symm.trans (Induced.equiv m))

/-- The Hecke algebra on `n` strands is a finitely generated module over the ground ring. -/
theorem finite (R : Type*) [CommRing R] (a b : R) (n : ℕ) :
    Module.Finite R (HeckeAlgebraB R a b n) := by
  induction n with
  | zero => exact Module.Finite.equiv (Induced.equivOfLeOne (Nat.zero_le 1)).symm
  | succ n ih =>
    cases n with
    | zero => exact Module.Finite.equiv (Induced.equivOfLeOne (le_refl 1)).symm
    | succ m =>
      have := ih
      exact Module.Finite.equiv ((Induced.M0EquivPi m).symm.trans (Induced.equiv m))

/-- **Basis theorem.**  Over a nontrivial commutative ring, the Hecke algebra on `n` strands has
rank `n!`. -/
theorem finrank_eq_factorial (R : Type*) [CommRing R] [Nontrivial R] (a b : R) (n : ℕ) :
    Module.finrank R (HeckeAlgebraB R a b n) = n.factorial := by
  induction n with
  | zero =>
    rw [(Induced.equivOfLeOne (Nat.zero_le 1)).finrank_eq, Module.finrank_self, Nat.factorial_zero]
  | succ n ih =>
    cases n with
    | zero =>
      rw [(Induced.equivOfLeOne (le_refl 1)).finrank_eq, Module.finrank_self]
      rfl
    | succ m =>
      have := free R a b (m + 1)
      have := finite R a b (m + 1)
      rw [← ((Induced.M0EquivPi m).symm.trans (Induced.equiv m)).finrank_eq, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih,
        Nat.factorial_succ (m + 1)]

end HeckeAlgebraB
