/-
The plethysm with a prime power sum modulo the prime.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson
import Mathlib.FieldTheory.Finite.Polynomial

/-!
# The plethysm with a prime power sum is the power modulo the prime

In finitely many variables the plethysm with `p_l` raises the variables to the power `l`, which
modulo a prime `l` is the power `l`; enough variables separate the symmetric functions modulo
`l`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace LMOV.Assembly

/-- In variables the plethysm with `p_m` raises the variables to the power `m`. -/
theorem toVariables_plethysm {m : ℕ} (hm : 0 < m) {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (hψ : IsPowerSumPlethysm m ψ) (n : ℕ) (x : MvPolynomial ℕ ℤ) :
    TopologicalVertex.toVariables ℤ n (ψ x) = expand m (TopologicalVertex.toVariables ℤ n x) := by
  refine DFunLike.congr_fun (ringHom_ext (f := (TopologicalVertex.toVariables ℤ n).comp ψ)
    (g := (expand m : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).toRingHom.comp
      (TopologicalVertex.toVariables ℤ n)) (fun r => by simp) fun j => ?_) x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← complete_succ]
  rw [JacobiTrudi.map_adams_eq_completeHom hm (powerSum ℤ) (succ_mul_complete ℤ) ψ
    (fun k => hψ _ k.succ_pos) _ MvPolynomial.X (fun i => eval₂Hom_X' _ _ i),
    complete_succ, TopologicalVertex.toVariables, eval₂Hom_X', JacobiTrudi.map_completeHom]
  simp

/-- A symmetric function with coefficients modulo `l` is zero when it is zero in every number
of variables. -/
theorem eq_zero_of_forall_toVariables {R : Type*} [CommRing R] {y : MvPolynomial ℕ R}
    (h : ∀ n, TopologicalVertex.toVariables R n y = 0) : y = 0 := by
  classical
  have hy : ((schurBasis R).repr y).sum (fun μ r => r • schur R μ) = y := by
    conv_rhs => rw [← (schurBasis R).linearCombination_repr y]
    rw [Finsupp.linearCombination_apply]
    simp
  refine (schurBasis R).repr.injective (Finsupp.ext fun a => ?_)
  have e := TopologicalVertex.coeff_toVariables_sum_mul_alternantPoly ((schurBasis R).repr y) a
    (n := a.colLen 0) le_rfl
  rw [hy, h, zero_mul, coeff_zero] at e
  simpa using e.symm

/-- **The plethysm with `p_l` is the power `l` modulo the prime `l`.** -/
theorem C_dvd_plethysm_sub_pow {l : ℕ} [Fact l.Prime]
    {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (hψ : IsPowerSumPlethysm l ψ)
    (x : MvPolynomial ℕ ℤ) : C (l : ℤ) ∣ ψ x - x ^ l := by
  rw [C_dvd_iff_zmod]
  refine eq_zero_of_forall_toVariables fun n => ?_
  have hcomm : ∀ y : MvPolynomial ℕ ℤ,
      TopologicalVertex.toVariables (ZMod l) n (map (Int.castRingHom (ZMod l)) y) =
        map (Int.castRingHom (ZMod l)) (TopologicalVertex.toVariables ℤ n y) := fun y => by
    refine DFunLike.congr_fun (ringHom_ext
      (f := (TopologicalVertex.toVariables (ZMod l) n).comp (map (Int.castRingHom (ZMod l))))
      (g := (map (Int.castRingHom (ZMod l))).comp (TopologicalVertex.toVariables ℤ n))
      (fun r => by simp) fun j => ?_) y
    simp [TopologicalVertex.toVariables, JacobiTrudi.map_completeHom]
  rw [hcomm, map_sub, map_sub, map_pow, map_pow,
    toVariables_plethysm (Fact.out : l.Prime).pos hψ, map_expand, expand_zmod, sub_self]

end LMOV.Assembly
