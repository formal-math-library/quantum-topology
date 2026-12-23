/-
The Hecke algebra of single crossings for the congruences at roots of unity.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.Seminormal.BaseChange
import Canon.Lemmas.Hecke.Seminormal.Bundles
import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.Hecke.Seminormal.YoungIdempotent
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.LMOV.Expansion

/-!
# The Hecke algebra in the coordinates of the skein relation

For a unit `s` of a commutative ring, with `t = s²` and `z = s - s⁻¹`, the crossings `s⁻¹ T i` of
the Hecke algebra `(T - t) (T + 1) = 0` satisfy `X - X⁻¹ = z`.  This file fixes the notation of
the proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa: the crossing of two
bundles of strands, the trace that reads the coefficient of `1`, the Casimir sums over the
permutations of one bundle and of two bundles, and the hypotheses on `s` at a root of unity.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Braid

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The Hecke algebra on `N` strands with parameter `t = s²`. -/
abbrev Hk (N : ℕ) : Type _ :=
  HeckeAlgebraB R (((s ^ 2 : Rˣ) : R) - 1) ((s ^ 2 : Rˣ) : R) N

/-- The difference `z = s - s⁻¹`. -/
def skeinZ : R := (s : R) - ((s⁻¹ : Rˣ) : R)

/-- The difference `e = s ^ n - s ^ (-n)`. -/
def skeinE (n : ℕ) : R := ((s ^ n : Rˣ) : R) - (((s ^ n)⁻¹ : Rˣ) : R)

/-- The crossing `s⁻¹ T i`, as a unit. -/
def crossUnit (N : ℕ) (i : Fin (N - 1)) : (Hk s N)ˣ where
  val := ((s⁻¹ : Rˣ) : R) • T _ _ i
  inv := ((s * (s ^ 2)⁻¹ : Rˣ) : R) • (T _ _ i - (((s ^ 2 : Rˣ) : R) - 1) • (1 : Hk s N))
  val_inv := by
    rw [smul_mul_smul_comm, mul_sub, T_mul_self, mul_smul_comm, mul_one, add_sub_cancel_left,
      Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel_left, inv_mul_cancel, Units.val_one, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, sub_mul, T_mul_self, smul_mul_assoc, one_mul, add_sub_cancel_left,
      Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul, ← Units.val_mul,
      mul_right_comm s _ s⁻¹, mul_inv_cancel, one_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The braids in the Hecke algebra, an Artin generator going to a crossing. -/
def crossHom (N : ℕ) : BraidGroup N →* (Hk s N)ˣ :=
  BraidGroup.lift (crossUnit s N)
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, crossUnit, smul_mul_smul_comm]
      rw [T_comm _ _ i j h]))
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, crossUnit, smul_mul_smul_comm]
      rw [T_braid _ _ i j h.symm]))

/-- The crossing of the first `a` strands with the next `b` strands, all crossings positive. -/
def bundleCross (N a b : ℕ) : (Hk s N)ˣ :=
  crossHom s N (ArtinFamily.blockProd (BraidGroup.σNat N) a b)

/-- The full twist of `n` strands. -/
def bundleTwist (n : ℕ) : (Hk s n)ˣ :=
  crossHom s n (Garside.ascProd (BraidGroup.σNat n) (n - 1)) ^ n

/-- The trace that reads the coefficient of `1`. -/
def stdTrace (N : ℕ) : Hk s N →ₗ[R] R :=
  Induced.family (0 : R) N

/-- The crossings along a reduced word of a permutation. -/
def permCross {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) : Hk s (m + 1) :=
  ((s⁻¹ ^ Garside.Perm.invCount w : Rˣ) : R) • permT (s ^ 2) w

/-- The Casimir sum `∑ X_w g X_(w⁻¹)` over the permutations of the strands. -/
def casimir {m : ℕ} (g : Hk s (m + 1)) : Hk s (m + 1) :=
  ∑ w : Equiv.Perm (Fin (m + 1)), permCross s w * g * permCross s w⁻¹

/-- The elements `x` and `y` on two adjacent bundles of `n` strands. -/
def onBundles {n : ℕ} (x y : Hk s n) : Hk s (n + n) :=
  slot _ _ (n + n) 0 x * slot _ _ (n + n) n y

/-- The sum `∑ X_w ⊗ X_(w⁻¹)` on two bundles. -/
def swapCasimir (m : ℕ) : Hk s ((m + 1) + (m + 1)) :=
  ∑ w : Equiv.Perm (Fin (m + 1)), onBundles s (permCross s w) (permCross s w⁻¹)

/-- The twisted Casimir sum `∑ (X_u ⊗ X_v) g (X_(v⁻¹) ⊗ X_(u⁻¹))` over pairs of permutations. -/
def bundleCasimir {m : ℕ} (g : Hk s ((m + 1) + (m + 1))) : Hk s ((m + 1) + (m + 1)) :=
  ∑ p : Equiv.Perm (Fin (m + 1)) × Equiv.Perm (Fin (m + 1)),
    onBundles s (permCross s p.1) (permCross s p.2) * g *
      onBundles s (permCross s p.2⁻¹) (permCross s p.1⁻¹)

/-- The quantum integer `[n]` in the coordinates of the skein relation: `e = z [n]`. -/
def bundleNum (n : ℕ) : R :=
  ((s⁻¹ ^ (n - 1) : Rˣ) : R) * qnum (s ^ 2) n

/-- The value at the cycle of length `n` of the character of `ν`: the coefficient of the power sum
`p_n` in the Schur function, times `n`. -/
def cycleCharacter (n : ℕ) (ν : YoungDiagram) : ℚ :=
  n * LMOV.schurCoeff ν (Finsupp.single (n - 1) 1)

/-- The element `X` stands for `[n]` times the power sum `p_n`: in a field with admissible image
of `t` its block traces are `[n]` times the values of the characters at the cycle of length `n`. -/
structure IsPowerSumElt {K : Type*} [Field K] [CharZero K] (f : R →+* K)
    (ht : Admissible (Units.map (f : R →* K) (s ^ 2))) (n : ℕ) (X : Hk s n) : Prop where
  /-- The block trace at every shape. -/
  blockTrace_eq : ∀ [DecidableEq YoungDiagram] (ν : YoungDiagram), ν.card = n →
    Matrix.blockTrace (seminormalRep ht n (mapUnit f (s ^ 2) n X)) YoungDiagram.Std.shape ν =
      f (bundleNum s n) * (cycleCharacter n ν : K)

/-- The parameter `t = s²` is a root of unity of order `n` modulo the quantum integer `[n]`, and
`ε = ±1` is the value of `s ^ n` there. -/
structure IsRootParam (n : ℕ) (ε : R) : Prop where
  two_le : 2 ≤ n
  isUnit_qnum : ∀ k : ℕ, 0 < k → k < n → IsUnit (qnum (s ^ 2) k)
  isUnit_z : IsUnit (skeinZ s)
  dvd_pow_sub : qnum (s ^ 2) n ∣ (s : R) ^ n - ε
  mul_self : ε * ε = 1

end LMOV.Congruence
