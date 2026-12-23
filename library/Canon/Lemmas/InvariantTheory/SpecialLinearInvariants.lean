/-
Covariant tensors annihilated by the special linear Lie algebra.
-/
import Canon.Lemmas.InvariantTheory.MatrixInvariants
import Canon.Lemmas.InvariantTheory.PairingInvariants
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Covariant invariants of the special linear Lie algebra

A tensor in `(ℂ^N)^{⊗ ι}` annihilated by the derivations of the traceless matrices is an
eigenvector of all tensor powers, so by Schur–Weyl duality it is a combination of permutations of
a product of copies of the determinant.
-/

namespace InvariantTheory

open Matrix Function Polynomial
open scoped ComplexOrder

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product of the determinant tensors along a decomposition of the factors into blocks. -/
noncomputable def volumePower {k : ℕ} (e : Fin k × Fin N ≃ ι) : (ι → Fin N) → ℂ :=
  fun i => ∏ r, levi ℂ fun t => i (e (r, t))

omit [DecidableEq ι] in
/-- The transvections fix what their derivations annihilate. -/
theorem piPower_transvection_mulVec {a c : Fin N} (hac : a ≠ c) {T : (ι → Fin N) → ℂ}
    [DecidableEq ι] (hT : derivMatrix ι (single c a (1 : ℂ)) *ᵥ T = 0) (t : ℂ) :
    piPower ι (1 + t • single c a (1 : ℂ)) *ᵥ T = T := by
  funext i
  let M : Matrix (Fin N) (Fin N) ℂ[X] :=
    (1 : Matrix (Fin N) (Fin N) ℂ[X]) + (X : ℂ[X]) • single c a 1
  let q : (ι → Fin N) → ℂ[X] := piPower ι M *ᵥ fun j => C (T j)
  have heval : ∀ s i, (q i).eval s = (piPower ι (1 + s • single c a (1 : ℂ)) *ᵥ T) i := by
    intro s i
    simp only [q, mulVec, dotProduct, eval_finsetSum, eval_mul, eval_C, piPower, piProd, of_apply,
      eval_prod]
    refine Finset.sum_congr rfl fun j _ => congrArg (· * _) (Finset.prod_congr rfl fun x _ => ?_)
    by_cases h : c = i x ∧ a = j x <;>
      simp [M, single, one_apply, apply_ite (Polynomial.eval s), h]
  have hq0 : ∀ i, (derivative (q i)).eval 0 = 0 := fun i => by
    rw [← derivMatrix_mulVec_eq_derivative M (A := single c a 1) ?_ ?_ T i, hT]
    · rfl
    · intro u v
      simp [M, single, one_apply, apply_ite (Polynomial.eval (0 : ℂ))]
    · intro u v
      by_cases h : c = u ∧ a = v <;>
        simp [M, single, one_apply, apply_ite (derivative (R := ℂ)), h]
  have hadd : ∀ r s : ℂ, piPower ι (1 + (r + s) • single c a (1 : ℂ)) =
      piPower ι (1 + r • single c a (1 : ℂ)) * piPower ι (1 + s • single c a (1 : ℂ)) := by
    intro r s
    rw [← piPower_mul]
    congr 1
    simp [add_mul, mul_add, single_mul_single_of_ne _ _ _ _ hac, add_smul]
    abel
  have hder : derivative (q i) = 0 := Polynomial.funext fun r => by
    have e : (q i).comp (X + C r) =
        ∑ j, C (piPower ι (1 + r • single c a (1 : ℂ)) i j) * q j := by
      refine Polynomial.funext fun s => ?_
      simp only [eval_comp, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul, heval]
      rw [add_comm s r, hadd, ← mulVec_mulVec]
      rfl
    have := congrArg (fun p => (derivative p).eval 0) e
    simpa [derivative_comp, derivative_sum, eval_finsetSum, derivative_C_mul, hq0] using this
  have hconst := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 hder)
  have h0 : (q i).eval 0 = T i := by
    rw [heval, zero_smul, add_zero]
    simp [mulVec, dotProduct, piPower, piProd, one_apply, Fintype.prod_boole, ← funext_iff]
  rw [← heval, hconst, eval_C]
  rw [hconst, eval_C] at h0
  exact h0

/-- An invariant of the traceless matrices has every coordinate equally often, and is an
eigenvector of all tensor powers. -/
theorem piPower_mulVec_eq_det_pow {T : (ι → Fin N) → ℂ} (hoff : ∀ a c : Fin N, a ≠ c →
      derivMatrix ι (single c a (1 : ℂ)) *ᵥ T = 0)
    (hdiag : ∀ a c : Fin N,
      derivMatrix ι (single a a (1 : ℂ) - single c c (1 : ℂ)) *ᵥ T = 0)
    {k : ℕ} (hk : Fintype.card ι = k * N) {g : Matrix (Fin N) (Fin N) ℂ} (hg : g.det ≠ 0) :
    piPower ι g *ᵥ T = g.det ^ k • T := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun g => piPower ι g *ᵥ T = g.det ^ k • T) g hg (fun D _ => ?_) (fun t => ?_) ?_
  · funext i
    have hP : (piPower ι (diagonal D) *ᵥ T) i = (∏ x, D (i x)) * T i := by
      simp only [mulVec, dotProduct, piPower, piProd, of_apply]
      rw [Finset.sum_eq_single i]
      · exact congrArg (· * T i) (Finset.prod_congr rfl fun x _ => diagonal_apply_eq _ _)
      · intro j _ hj
        obtain ⟨x, hx⟩ := Function.ne_iff.1 hj
        refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ x) ?_) _
        exact diagonal_apply_ne _ hx.symm
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [hP, Pi.smul_apply, smul_eq_mul, det_diagonal]
    by_cases hi : T i = 0
    · simp [hi]
    congr 1
    set m : Fin N → ℕ := fun a => (Finset.univ.filter fun x => i x = a).card with hm
    have hd : ∀ a, (derivMatrix ι (single a a (1 : ℂ)) *ᵥ T) i = (m a : ℂ) * T i := fun a => by
      simp only [derivMatrix_mulVec, m, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : i x = a
      · subst hx; simp [single]
      · simp [single, hx, Ne.symm hx]
    have heq : ∀ a, m a = k := fun a => by
      have hac : ∀ c, m c = m a := fun c => by
        have e := congrFun (hdiag a c) i
        rw [derivMatrix_sub, sub_mulVec, Pi.sub_apply, hd, hd, Pi.zero_apply, sub_eq_zero] at e
        exact_mod_cast (mul_right_cancel₀ hi e).symm
      have hs : ∑ c, m c = k * N := by
        rw [← hk, hm, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := i)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp only [hac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
      exact mul_left_cancel₀ (a := N) (by rintro rfl; exact a.elim0) (by rw [hs, mul_comm])
    calc ∏ x, D (i x) = ∏ a, ∏ x ∈ Finset.univ.filter (fun x => i x = a), D (i x) :=
          (Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = (∏ a, D a) ^ k := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Finset.prod_congr rfl fun x hx => congrArg D (Finset.mem_filter.1 hx).2,
            Finset.prod_const]
          exact congrArg (D a ^ ·) (heq a)
  · obtain ⟨a, c, hac, s⟩ := t
    show piPower ι (transvection a c s) *ᵥ T = (transvection a c s).det ^ k • T
    rw [det_transvection_of_ne a c hac, one_pow, one_smul, transvection,
      show single a c s = s • single a c (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
    exact piPower_transvection_mulVec hac.symm (hoff c a hac.symm) s
  · intro A B _ _ hA hB
    rw [piPower_mul, ← mulVec_mulVec, hB, mulVec_smul, hA, smul_smul, det_mul, mul_pow]
    ring_nf

/-- The product of determinant tensors is an eigenvector of the transposed tensor powers. -/
theorem volumePower_vecMul {k : ℕ} (e : Fin k × Fin N ≃ ι) (g : Matrix (Fin N) (Fin N) ℂ) :
    volumePower e ᵥ* piPower ι g = g.det ^ k • volumePower e := by
  funext i
  let E : (Fin k → Fin N → Fin N) ≃ (ι → Fin N) :=
    (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl _))
  have hE : ∀ J r t, E J (e (r, t)) = J r t := fun J r t => by simp [E, Equiv.arrowCongr]
  rw [Pi.smul_apply, smul_eq_mul]
  simp only [vecMul, dotProduct, piPower, piProd, of_apply]
  rw [← E.sum_comp]
  calc ∑ J, volumePower e (E J) * ∏ x, g (E J x) (i x)
      = ∑ J : Fin k → Fin N → Fin N, ∏ r, levi ℂ (J r) * ∏ t, g (J r t) (i (e (r, t))) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← e.prod_comp, Fintype.prod_prod_type, volumePower, ← Finset.prod_mul_distrib]
        simp only [hE]
    _ = ∏ r, ∑ u : Fin N → Fin N, levi ℂ u * ∏ t, g (u t) (i (e (r, t))) :=
        (Fintype.prod_sum fun r u => levi ℂ u * ∏ t, g (u t) (i (e (r, t)))).symm
    _ = ∏ r, g.det * levi ℂ fun t => i (e (r, t)) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        have h := sum_prod_mul_levi (K := ℂ) ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix
          (fun t => i (e (r, t))) id * gᵀ)
        rw [det_mul, det_transpose, ← levi, mul_comm] at h
        rw [← h]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [Matrix.mul_apply, one_apply]
    _ = g.det ^ k * volumePower e i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl

/-- An invariant of the traceless matrices is a combination of permutations of a product of
determinant tensors. -/
theorem mem_span_volumePower {T : (ι → Fin N) → ℂ} (hoff : ∀ a c : Fin N, a ≠ c →
      derivMatrix ι (single c a (1 : ℂ)) *ᵥ T = 0)
    (hdiag : ∀ a c : Fin N,
      derivMatrix ι (single a a (1 : ℂ) - single c c (1 : ℂ)) *ᵥ T = 0) :
    T ∈ Submodule.span ℂ {U | ∃ (k : ℕ) (e : Fin k × Fin N ≃ ι), U = volumePower e} := by
  by_cases hT : T = 0
  · rw [hT]; exact zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hT
  set m : Fin N → ℕ := fun a => (Finset.univ.filter fun x => i x = a).card with hm
  have hd : ∀ a, (derivMatrix ι (single a a (1 : ℂ)) *ᵥ T) i = (m a : ℂ) * T i := fun a => by
    simp only [derivMatrix_mulVec, m, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : i x = a
    · subst hx; simp [single]
    · simp [single, hx, Ne.symm hx]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k * N := by
    have hs : ∑ c, m c = Fintype.card ι := by
      rw [hm, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := i) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, by simpa using hs.symm⟩
    refine ⟨m ⟨0, hN⟩, ?_⟩
    have hac : ∀ c, m c = m ⟨0, hN⟩ := fun c => by
      have e := congrFun (hdiag ⟨0, hN⟩ c) i
      rw [derivMatrix_sub, sub_mulVec, Pi.sub_apply, hd, hd, Pi.zero_apply, sub_eq_zero] at e
      exact_mod_cast (mul_right_cancel₀ hi e).symm
    rw [← hs, Finset.sum_congr rfl fun c _ => hac c]
    simp [mul_comm]
  let e : Fin k × Fin N ≃ ι := Fintype.equivOfCardEq (by simp [hk])
  set v := volumePower e
  have hM := mem_span_permMatrix (K := ℂ) (n := N) (ι := ι) (Y := vecMulVec T v) fun g hg => by
    change vecMulVec T v * piPower ι g = piPower ι g * vecMulVec T v
    rw [vecMulVec_mul, mul_vecMulVec, volumePower_vecMul,
      piPower_mulVec_eq_det_pow hoff hdiag hk hg, vecMulVec_smul, smul_vecMulVec]
  have hv : v ⬝ᵥ v ≠ 0 := by
    have hreal : star v = v := funext fun j => by
      simp only [v, volumePower, Pi.star_apply, star_prod, levi]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← det_conjTranspose, ← det_transpose]
      congr 1
      ext a b
      simp [one_apply, apply_ite, eq_comm]
    rw [← congrArg (· ⬝ᵥ v) hreal]
    refine fun h => ?_
    have := congrFun (dotProduct_star_self_eq_zero.1 h) fun x => (e.symm x).2
    simp only [v, volumePower, levi, Pi.zero_apply, Equiv.symm_apply_apply, Finset.prod_const,
      Finset.card_univ] at this
    rw [show (fun t : Fin N => t) = id from rfl, submatrix_id_id, det_one, one_pow] at this
    exact one_ne_zero this
  have hTv : T = (v ⬝ᵥ v)⁻¹ • (vecMulVec T v *ᵥ v) := by
    funext j
    simp [vecMulVec_mulVec, hv]
  rw [hTv]
  refine Submodule.smul_mem _ _ ?_
  suffices ∀ Z ∈ Submodule.span ℂ (Set.range (permMatrix (n := N) (ι := ι) ℂ)),
      Z *ᵥ v ∈ Submodule.span ℂ {U | ∃ (k : ℕ) (e : Fin k × Fin N ≃ ι), U = volumePower e} from
    this _ hM
  intro Z hZ
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨σ, rfl⟩ := hZ
    refine Submodule.subset_span ⟨k, e.trans σ, ?_⟩
    funext j
    rw [permMatrix_mulVec]
    rfl
  | zero => simp
  | add Y Z _ _ hY hZ => rw [add_mulVec]; exact add_mem hY hZ
  | smul c Y _ hY => rw [smul_mulVec]; exact Submodule.smul_mem _ c hY

end InvariantTheory
