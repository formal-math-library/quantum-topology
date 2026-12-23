import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Analysis.Real.Sqrt

/-!
# Cartan data with a finite Weyl group

A Cartan datum on a finite index set is of finite type exactly when its Weyl group is finite
(`Published.Links.FiniteWeylGroup.isFiniteType_iff_finite_weylGroup`). So notions that are set to
zero outside finite type agree with notions that are set to zero for infinite Weyl groups.
-/

namespace Published.Links.FiniteWeylGroup

open QuantumGroup Finset

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A Cartan datum with a finite Weyl group is of finite type. The sum over the Weyl group of the
standard inner products of the images of two weights is an invariant inner product. On the simple
roots the form of the datum agrees with it up to positive factors, and a combination of simple roots
with nonnegative coefficients, not all zero, is not orthogonal to the sum `ρ` of the fundamental
weights, hence not zero. -/
theorem isFiniteType_of_finite_weylGroup [Finite C.weylGroup] : C.IsFiniteType := by
  classical
  have := Fintype.ofFinite C.weylGroup
  -- the coordinates of all the images of a weight, and the invariant inner product
  let e (x : I → ℤ) (p : C.weylGroup × I) : ℝ :=
    (((p.1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x p.2 : ℤ) : ℝ)
  let b (x y : I → ℤ) : ℝ := ∑ p, e x p * e y p
  let q (i : I) : ℝ := b (C.simpleRoot i) (C.simpleRoot i)
  have hb (x : I → ℤ) (i : I) : 2 * b x (C.simpleRoot i) = x i * q i := by
    let s : C.weylGroup := ⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩
    have hinv (x y : I → ℤ) : b (C.simpleReflection i x) (C.simpleReflection i y) = b x y := by
      simp only [b, Fintype.sum_prod_type]
      exact Equiv.sum_comp (Equiv.mulRight s) fun w => ∑ k, e x (w, k) * e y (w, k)
    have hs : C.simpleReflection i (C.simpleRoot i) = -C.simpleRoot i := by
      rw [CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag, two_smul]
      abel
    have h1 := hinv x (C.simpleRoot i)
    rw [hs] at h1
    have h2 : b (C.simpleReflection i x) (-C.simpleRoot i) =
        x i * q i - b x (C.simpleRoot i) := by
      simp only [q, b, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      simp only [e, CartanDatum.simpleReflection, map_sub, map_neg, map_smul, Pi.sub_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    linarith
  have hq (i : I) : 0 < q i := by
    refine sum_pos' (fun p _ => mul_self_nonneg _) ⟨(1, i), mem_univ _, ?_⟩
    simp [e, CartanDatum.simpleRoot, C.cartan_diag]
  -- the form of the datum is the inner product up to positive factors
  let r (i : I) : ℝ := √(C.d i / q i)
  have hr (i : I) : 0 < r i := Real.sqrt_pos.2 (div_pos (by exact_mod_cast C.d_pos i) (hq i))
  have hrr (i j : I) : (C.d i * C.cartan i j : ℝ) =
      2 * (r i * r j * b (C.simpleRoot j) (C.simpleRoot i)) := by
    have hb' (i j : I) : (C.d i * C.cartan i j : ℝ) =
        2 * (C.d i / q i * b (C.simpleRoot j) (C.simpleRoot i)) := by
      have h := hb (C.simpleRoot j) i
      rw [CartanDatum.simpleRoot] at h
      field_simp [(hq i).ne']
      linear_combination - (C.d i : ℝ) * h
    have hsymm : b (C.simpleRoot i) (C.simpleRoot j) = b (C.simpleRoot j) (C.simpleRoot i) :=
      sum_congr rfl fun p _ => mul_comm _ _
    rcases eq_or_ne (b (C.simpleRoot j) (C.simpleRoot i)) 0 with h0 | h0
    · simp [hb', h0]
    · have h : C.d i / q i = C.d j / q j := by
        have h1 : (C.d i * C.cartan i j : ℝ) = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
        rw [hb', hb', hsymm] at h1
        exact mul_right_cancel₀ h0 (mul_left_cancel₀ two_ne_zero h1)
      rw [hb', show r i * r j = C.d i / q i by
        simp only [r, ← h]
        exact Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (hq i).le)]
  have hnorm (γ : I → ℤ) : (C.rootNorm γ : ℝ) =
      2 * ∑ p, (∑ i, γ i * r i * e (C.simpleRoot i) p) ^ 2 := by
    rw [CartanDatum.rootNorm_eq_sum]
    push_cast
    simp only [sq, sum_mul_sum]
    simp only [mul_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm
    refine Eq.trans (sum_congr rfl fun j _ => ?_) sum_comm
    rw [hrr]
    simp only [b, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  -- a nonzero combination of the simple roots with coefficients of one sign has positive square
  have hpos (γ : I → ℤ) (h0 : 0 ≤ γ) (hne : γ ≠ 0) : 0 < C.rootNorm γ := by
    by_contra! hle
    have hsum : ∑ p, (∑ i, γ i * r i * e (C.simpleRoot i) p) ^ 2 ≤ 0 := by
      have : (C.rootNorm γ : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [hnorm] at this
      linarith
    have hz (p) : ∑ i, γ i * r i * e (C.simpleRoot i) p = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).1
        (hsum.antisymm (sum_nonneg fun p _ => sq_nonneg _)) p (mem_univ p)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hρ : ∑ i, γ i * r i * q i = 0 := by
      have h1 : ∑ p, e C.rho p * ∑ i, γ i * r i * e (C.simpleRoot i) p = 0 :=
        sum_eq_zero fun p _ => by rw [hz, mul_zero]
      have h2 : ∑ i, γ i * r i * (2 * b C.rho (C.simpleRoot i)) = 0 := by
        rw [← mul_zero (2 : ℝ), ← h1]
        simp only [b, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => by ring
      simpa [hb, CartanDatum.rho] using h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : 0 < γ i * r i * q i := mul_pos (mul_pos (by
      exact_mod_cast lt_of_le_of_ne (h0 i) (Ne.symm hi)) (hr i)) (hq i)
    exact hi'.ne' ((sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (mul_nonneg
      (by exact_mod_cast h0 i) (hr i).le) (hq i).le).1 hρ i (mem_univ i))
  intro β hβ
  refine (hpos (fun i => |β i|) (fun i => abs_nonneg _)
    fun h => hβ (funext fun i => abs_eq_zero.1 (congrFun h i))).trans_le ?_
  rw [CartanDatum.rootNorm_eq_sum, CartanDatum.rootNorm_eq_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [abs_mul_abs_self]
  · rw [← abs_mul]
    exact mul_le_mul_of_nonpos_right (le_abs_self _)
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i j hij))

/-- A Cartan datum on a finite index set is of finite type exactly when its Weyl group is finite. -/
theorem isFiniteType_iff_finite_weylGroup : C.IsFiniteType ↔ Finite C.weylGroup :=
  ⟨fun h => h.finite_weylGroup, fun _ => isFiniteType_of_finite_weylGroup⟩

end Published.Links.FiniteWeylGroup
