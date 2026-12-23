/-
Square matrices over a field are similar to their transposes.
-/
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.RingTheory.AdjoinRoot

/-!
# Similarity to the transpose

An endomorphism of a finite-dimensional vector space makes it a module over the polynomials, a sum
of cyclic ones.  On a cyclic module the top coefficient of the remainder of a product is a
non-degenerate form for which the endomorphism is its own adjoint, so every square matrix over a
field is similar to its transpose.

## Main results

* `Matrix.exists_mul_eq_transpose_mul`: the similarity.
-/

open Polynomial

variable {K : Type*} [Field K]

/-- On the polynomials modulo a polynomial that is not zero some linear form vanishes on no ideal
but zero. -/
theorem Polynomial.exists_dual_quotient_forall_mul {q : K[X]} (hq : q ≠ 0) :
    ∃ l : (K[X] ⧸ Ideal.span {q}) →ₗ[K] K, ∀ a, (∀ b, l (a * b) = 0) → a = 0 := by
  classical
  suffices H : ∀ q : K[X], q.Monic →
      ∃ l : (K[X] ⧸ Ideal.span {q}) →ₗ[K] K, ∀ a, (∀ b, l (a * b) = 0) → a = 0 by
    have := H _ (monic_normalize hq)
    rwa [Ideal.span_singleton_eq_span_singleton.2 (normalize_associated q)] at this
  clear! q
  intro q hq
  refine ⟨lcoeff K (q.natDegree - 1) ∘ₗ AdjoinRoot.modByMonicHom hq, fun a h => ?_⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r : K[X], r.degree < q.degree ∧ Ideal.Quotient.mk _ r = a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨_, degree_modByMonic_lt p hq, AdjoinRoot.mk_leftInverse hq (AdjoinRoot.mk q p)⟩
  by_contra h0
  replace h0 : r ≠ 0 := fun e => h0 (by rw [e, map_zero])
  have hlt : r.natDegree < q.natDegree := natDegree_lt_natDegree h0 hr
  have h1 : ((r * X ^ (q.natDegree - 1 - r.natDegree)) %ₘ q).coeff (q.natDegree - 1) = 0 :=
    h (Ideal.Quotient.mk _ (X ^ (q.natDegree - 1 - r.natDegree)))
  rw [(modByMonic_eq_self_iff hq).2, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    show q.natDegree - 1 - (q.natDegree - 1 - r.natDegree) = r.natDegree by omega] at h1
  · exact h0 (leadingCoeff_eq_zero.1 h1)
  · refine degree_lt_degree ?_
    rw [natDegree_mul_X_pow _ h0]
    omega

/-- An endomorphism of a finite-dimensional vector space is its own adjoint for some non-degenerate
bilinear form. -/
theorem Module.End.exists_isAdjointPair_self {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    ∃ B : V →ₗ[K] V →ₗ[K] K, B.SeparatingLeft ∧ B.IsAdjointPair B f f := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion
    (Module.AEval.isTorsion_of_finiteDimensional K V f)
  choose l hl using fun i => exists_dual_quotient_forall_mul (pow_ne_zero (e i) (hp i).ne_zero)
  let g : ∀ i, V → K[X] ⧸ Ideal.span {p i ^ e i} := fun i v => φ (Module.AEval.of K V f v) i
  have hadd : ∀ i v w, g i (v + w) = g i v + g i w := fun i v w => by
    simp only [g, map_add, DirectSum.add_apply]
  have hpoly : ∀ i (c : K[X]) v, φ (c • Module.AEval.of K V f v) i = c • g i v := fun i c v => by
    rw [map_smul]
    rfl
  have hsmul : ∀ i (c : K) v, g i (c • v) = c • g i v := fun i c v => by
    have := hpoly i (C c) v
    rw [Module.AEval.C_smul, ← map_smul] at this
    refine this.trans ?_
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g i v)
    rw [← hr]
    exact congrArg (Ideal.Quotient.mk _) (smul_eq_C_mul c).symm
  have hX : ∀ i v, g i (f v) = (X : K[X]) • g i v := fun i v => by
    rw [← hpoly, Module.AEval.X_smul_of]
    rfl
  have hmul : ∀ i (c : K) v w, l i (c • g i v * g i w) = c * l i (g i v * g i w) := by
    intro i c v w
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g i v)
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (g i w)
    rw [← hr, ← hs]
    exact (congrArg (fun x => l i (Ideal.Quotient.mk _ x)) (smul_mul_assoc c r s)).trans
      ((l i).map_smul c (Ideal.Quotient.mk _ (r * s)))
  refine ⟨LinearMap.mk₂ K (fun v w => ∑ i, l i (g i v * g i w)) ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro v v' w
    simp only [hadd, add_mul, map_add, Finset.sum_add_distrib]
  · intro c v w
    simp only [hsmul, hmul, smul_eq_mul, Finset.mul_sum]
  · intro v w w'
    simp only [hadd, mul_add, map_add, Finset.sum_add_distrib]
  · intro c v w
    simp only [hsmul, mul_comm (g _ v), hmul, smul_eq_mul, Finset.mul_sum]
  · intro v hv
    have key : ∀ i, g i v = 0 := fun i => hl i _ fun b => by
      have := hv ((Module.AEval.of K V f).symm (φ.symm (DirectSum.of _ i b)))
      simp only [LinearMap.mk₂_apply, g, LinearEquiv.apply_symm_apply] at this
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), DirectSum.of_eq_same] at this
      · exact this
      · rw [DirectSum.of_eq_of_ne _ _ _ hj]
        exact (congrArg (l j) (mul_zero _)).trans (map_zero _)
    have : φ (Module.AEval.of K V f v) = 0 := DFunLike.ext _ _ key
    simpa using this
  · intro v w
    simp only [LinearMap.mk₂_apply, hX, smul_mul_assoc, mul_smul_comm]

namespace Matrix

/-- **Every square matrix over a field is similar to its transpose.** -/
theorem exists_mul_eq_transpose_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    ∃ P : GL n K, (P : Matrix n n K) * A = Aᵀ * P := by
  obtain ⟨B, hB, hA⟩ := Module.End.exists_isAdjointPair_self (toLin' A)
  set J := LinearMap.toMatrix₂' K B with hJ
  have hBJ : B = toLinearMap₂' K J := by rw [hJ, toLinearMap₂'_toMatrix']
  rw [hBJ] at hA hB
  exact ⟨GeneralLinearGroup.mkOfDetNeZero J
    (LinearMap.separatingLeft_toLinearMap₂'_iff_det_ne_zero.1 hB),
    ((isAdjointPair_toLinearMap₂' J J A A).1 hA).symm⟩

end Matrix
