/-
The Jacobian of the coordinates near the poles of the second row.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Jacobian of the coordinates near the poles of the second row

The map from the coordinates `f`, `k`, `C₁`, `E₁`, `A₂`, `B₂` to the entries `A`, `B`, `C`, `E` is
holomorphic for `f ≠ 0`, and its derivative is triangular.

## Main results

* `SymplecticKhovanov.contDiffAt_poleMap`
* `SymplecticKhovanov.det_fderiv_poleMap`: the Jacobian is `1 / f`.
-/

open Polynomial FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- The determinant of a triangular map is the product of its diagonal entries. -/
theorem det_eq_prod_of_triangular {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] (e : V ≃ₗ[K] (ι → K)) (L : V →ₗ[K] V) (r : ι → ℕ) (c : ι → K)
    (h : ∀ i v, (∀ j, r j < r i → e v j = 0) → e (L v) i = c i * e v i) :
    LinearMap.det L = ∏ i, c i := by
  classical
  let b := Module.Basis.ofEquivFun e
  have h1 : ∀ i j, r i ≤ r j → LinearMap.toMatrix b b L i j = c i * if i = j then 1 else 0 :=
    fun i j hij => by
      have h2 : ∀ i, e (b j) i = if i = j then 1 else 0 := fun i => by
        have h3 := b.repr_self_apply j i
        simp only [eq_comm (a := i)]
        exact h3
      rw [LinearMap.toMatrix_apply, ← h2]
      exact h i (b j) fun k hk => by rw [h2, if_neg (by rintro rfl; omega)]
  have h2 : (LinearMap.toMatrix b b L).BlockTriangular (OrderDual.toDual ∘ r) := fun i j hij => by
    have hij' : r i < r j := hij
    rw [h1 i j hij'.le, if_neg (by rintro rfl; omega), mul_zero]
  rw [← LinearMap.det_toMatrix b, h2.det, ← Finset.prod_fiberwise_of_maps_to
    (fun i _ => Finset.mem_image_of_mem (OrderDual.toDual ∘ r) (Finset.mem_univ i))]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h3 : (LinearMap.toMatrix b b L).toSquareBlock (OrderDual.toDual ∘ r) a =
      Matrix.diagonal fun i : {i // (OrderDual.toDual ∘ r) i = a} => c i := by
    ext i j
    have hij : r i = r j := i.2.trans j.2.symm
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, h1 _ _ hij.le, Matrix.diagonal_apply]
    simp [Subtype.ext_iff]
  rw [h3, Matrix.det_diagonal, Finset.prod_subtype _ (p := fun i => (OrderDual.toDual ∘ r) i = a)
    (by simp)]

/-- The coefficients of the polynomials `F v` are holomorphic functions of `v`. -/
def IsHolomorphicAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (F : V → ℂ[X]) (v : V) :
    Prop :=
  ∀ i, ContDiffAt ℂ ω (fun v => (F v).coeff i) v

namespace IsHolomorphicAt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F G : V → ℂ[X]} {v : V}

theorem const (P : ℂ[X]) : IsHolomorphicAt (fun _ : V => P) v := fun _ => contDiffAt_const

theorem C {f : V → ℂ} (hf : ContDiffAt ℂ ω f v) : IsHolomorphicAt (fun v => C (f v)) v :=
  fun i => by
    simp only [coeff_C]
    split_ifs
    · exact hf
    · exact contDiffAt_const

theorem add (hF : IsHolomorphicAt F v) (hG : IsHolomorphicAt G v) :
    IsHolomorphicAt (fun v => F v + G v) v := fun i => by
  simp only [coeff_add]
  exact (hF i).add (hG i)

theorem sub (hF : IsHolomorphicAt F v) (hG : IsHolomorphicAt G v) :
    IsHolomorphicAt (fun v => F v - G v) v := fun i => by
  simp only [coeff_sub]
  exact (hF i).sub (hG i)

theorem mul (hF : IsHolomorphicAt F v) (hG : IsHolomorphicAt G v) :
    IsHolomorphicAt (fun v => F v * G v) v := fun i => by
  simp only [coeff_mul]
  exact ContDiffAt.sum fun k _ => (hF k.1).mul (hG k.2)

theorem linearMap [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] ℂ[X]) : IsHolomorphicAt L v := fun i =>
  (LinearMap.toContinuousLinearMap (lcoeff ℂ i ∘ₗ L)).contDiff.contDiffAt

end IsHolomorphicAt

variable {n : ℕ}

/-- The entries of the polynomials of matrices are holomorphic. -/
theorem isHolomorphicAt_poleMatrix (z : Slice n) (a b : Fin 2) :
    IsHolomorphicAt (fun z : Slice n => poleMatrix z a b) z :=
  (IsHolomorphicAt.linearMap (Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ poleTail n)).add
    (IsHolomorphicAt.const _)

/-- A map to the slice is holomorphic if the coefficients of its values are. -/
theorem contDiffAt_of_isHolomorphicAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : V → Slice n} {v : V} (h : ∀ a b, IsHolomorphicAt (fun v => tail (F v) a b) v) :
    ContDiffAt ℂ ω F v := by
  let Φ : Slice n →ₗ[ℂ] (Fin n × Fin 2 × Fin 2 → ℂ) :=
    (WithLp.linearEquiv 2 ℂ _).toLinearMap ∘ₗ (sliceDirection n).subtype
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Φ
    (LinearMap.ker_eq_bot.2 ((WithLp.linearEquiv 2 ℂ _).injective.comp Subtype.val_injective))
  have h1 : ContDiffAt ℂ ω (fun v => Φ (F v)) v := contDiffAt_pi.2 fun q => by
    have h2 := h q.2.1 q.2.2 (n - 1 - q.1)
    simp only [coeff_tail] at h2
    exact h2
  refine ((LinearMap.toContinuousLinearMap g).contDiff.contDiffAt.comp v h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v => ?_)
  exact (congrArg (fun f => f (F v)) hg).symm

/-- The map is holomorphic. -/
theorem contDiffAt_poleMap (hn : n ≠ 0) {z : Slice n} (hz : poleFunction n z ≠ 0) :
    ContDiffAt ℂ ω poleMap z := by
  have hL : ∀ L : Slice n →ₗ[ℂ] ℂ, ContDiffAt ℂ ω L z := fun L =>
    (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt
  have hf := IsHolomorphicAt.C (hL (poleFunction n))
  have hf' : IsHolomorphicAt (fun z => C (poleFunction n z)⁻¹) z :=
    IsHolomorphicAt.C ((hL (poleFunction n)).inv hz)
  have hk := IsHolomorphicAt.C (hL (poleShift n))
  have hq : IsHolomorphicAt (fun z => C (poleShift n z + 2 * poleSum n z)) z :=
    IsHolomorphicAt.C (hL (poleShift n + (2 : ℂ) • poleSum n))
  have hP := isHolomorphicAt_poleMatrix z
  have hX := IsHolomorphicAt.const (v := z) X
  have hA := (hf.mul (hP 0 0)).add ((hX.sub hq).mul (hP 1 0))
  have h : ∀ a b, IsHolomorphicAt (fun z => poleProduct z a b) z :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hA,
      (hf.mul (((hX.add hk).mul hA).add (hP 0 1))).add ((hX.sub hq).mul (hP 1 1))⟩,
      Fin.forall_fin_two.2 ⟨hf'.mul (hP 1 0), ((hX.add hk).mul (hP 1 0)).add (hf'.mul (hP 1 1))⟩⟩
  refine contDiffAt_of_isHolomorphicAt fun a b => ?_
  have h1 : ∀ z, tail (poleMap z) a b = Matrix.scalar (Fin 2) (X ^ n) a b - poleProduct z a b :=
    fun z => by rw [← blockPolynomial_poleMap hn, blockPolynomial, Matrix.sub_apply, sub_sub_cancel]
  simp only [h1]
  exact (IsHolomorphicAt.const _).sub (h a b)

/-- Coordinates of the slice. -/
theorem exists_coordinates (m : ℕ) :
    ∃ e : Slice (m + 1) ≃ₗ[ℂ] (Fin m × Fin 2 × Fin 2 ⊕ Fin 3 → ℂ),
      (∀ y i a b, e y (.inl (i, a, b)) = (tail y a b).coeff i) ∧
      ∀ y, e y (.inr 0) = (tail y 1 0).coeff m ∧ e y (.inr 1) = (tail y 1 1).coeff m ∧
        e y (.inr 2) = (tail y 0 1).coeff m := by
  let φ (a b : Fin 2) (i : ℕ) : Slice (m + 1) →ₗ[ℂ] ℂ :=
    lcoeff ℂ i ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail
  let f : Slice (m + 1) →ₗ[ℂ] (Fin m × Fin 2 × Fin 2 ⊕ Fin 3 → ℂ) := LinearMap.pi
    (Sum.elim (fun q => φ q.2.1 q.2.2 q.1) ![φ 1 0 m, φ 1 1 m, φ 0 1 m])
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy => by
    have h1 : ∀ i a b, (tail y a b).coeff (i : Fin m) = 0 := fun i a b =>
      congrFun hy (.inl (i, a, b))
    have h2 : (tail y 0 0).coeff m + (tail y 1 1).coeff m = 0 := coeff_tail_add m.succ_ne_zero y
    have h3 : (tail y 1 1).coeff m = 0 := congrFun hy (.inr 1)
    have h4 : ∀ a b, (tail y a b).coeff m = 0 := Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨by rwa [h3, add_zero] at h2, congrFun hy (.inr 2)⟩,
        Fin.forall_fin_two.2 ⟨congrFun hy (.inr 0), h3⟩⟩
    refine Subtype.ext (PiLp.ext fun q => ?_)
    obtain ⟨i, a, b⟩ := q
    rw [← coeff_tail]
    by_cases hi : m + 1 - 1 - i.val < m
    · exact h1 ⟨_, hi⟩ a b
    · rw [show m + 1 - 1 - i.val = m by omega]
      exact h4 a b
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq f hf ?_, fun _ _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  rw [finrank_slice, Module.finrank_fintype_fun_eq_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The polynomials of matrices along a line. -/
theorem poleMatrix_add_smul (z v : Slice n) (t : ℂ) (a b : Fin 2) :
    poleMatrix (z + t • v) a b = poleMatrix z a b + C t * poleTail n v a b := by
  rw [poleMatrix, map_add, map_smul, poleMatrix, ← smul_eq_C_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply]
  ring

section Derivative

variable (hn : n ≠ 0) {z : Slice n} (hz : poleFunction n z ≠ 0)

include hn hz

/-- The coefficients of the derivative are the derivatives of the coefficients. -/
theorem coeff_tail_fderiv_poleMap {v : Slice n} {a b : Fin 2} {i : ℕ} {s : ℂ}
    (h : HasDerivAt (fun t : ℂ => (poleProduct (z + t • v) a b).coeff i) s 0) :
    (tail (fderiv ℂ poleMap z v) a b).coeff i = -s := by
  let φ : Slice n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (lcoeff ℂ i ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail)
  refine ((φ.hasFDerivAt.comp z ((contDiffAt_poleMap hn hz).differentiableAt
    (by simp)).hasFDerivAt).hasLineDerivAt v).unique
      ((h.const_sub ((Matrix.scalar (Fin 2) (X ^ n) a b).coeff i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_))
  change (tail (poleMap (z + t • v)) a b).coeff i = (Matrix.scalar (Fin 2) (X ^ n) a b).coeff i -
    (poleProduct (z + t • v) a b).coeff i
  rw [← blockPolynomial_poleMap hn, blockPolynomial, Matrix.sub_apply, coeff_sub, sub_sub_cancel]

theorem tail_fderiv_poleMap {v : Slice n} {a b : Fin 2} {Q : ℂ[X]}
    (h : ∀ t : ℂ, poleProduct (z + t • v) a b = poleProduct z a b + C t * Q) :
    tail (fderiv ℂ poleMap z v) a b = -Q := by
  ext i
  rw [coeff_neg]
  refine coeff_tail_fderiv_poleMap hn hz ?_
  simp only [h, coeff_add, coeff_C_mul]
  simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (Q.coeff i)).const_add
    ((poleProduct z a b).coeff i)

/-- **The Jacobian** of the map. -/
theorem det_fderiv_poleMap : (fderiv ℂ poleMap z).det = (poleFunction n z)⁻¹ := by
  have hL := fun v a b Q => tail_fderiv_poleMap hn hz (v := v) (a := a) (b := b) (Q := Q)
  have hφ : ∀ (φ : Slice n →ₗ[ℂ] ℂ) (v : Slice n) (t : ℂ), φ (z + t • v) = φ z + t * φ v :=
    fun φ v t => by rw [map_add, map_smul, smul_eq_mul]
  set f := poleFunction n z with hf
  have h10 : ∀ w : Slice n, poleProduct w 1 0 = C (poleFunction n w)⁻¹ * poleMatrix w 1 0 :=
    fun _ => rfl
  have h11 : ∀ w : Slice n, poleProduct w 1 1 = (X + C (poleShift n w)) * poleMatrix w 1 0 +
    C (poleFunction n w)⁻¹ * poleMatrix w 1 1 := fun _ => rfl
  have h00 : ∀ w : Slice n, poleProduct w 0 0 = C (poleFunction n w) * poleMatrix w 0 0 +
    (X - C (poleShift n w + 2 * poleSum n w)) * poleMatrix w 1 0 := fun _ => rfl
  have h01 : ∀ w : Slice n, poleProduct w 0 1 = C (poleFunction n w) *
    ((X + C (poleShift n w)) * poleProduct w 0 0 + poleMatrix w 0 1) +
    (X - C (poleShift n w + 2 * poleSum n w)) * poleMatrix w 1 1 := fun _ => rfl
  have t10 : ∀ v : Slice n, poleTail n v 1 0 = tail v 1 0 + -C (poleFunction n v) * X ^ (n - 1) :=
    fun _ => rfl
  have t11 : ∀ v : Slice n, poleTail n v 1 1 = tail v 1 1 + -C (poleShift n v) * X ^ (n - 1) :=
    fun _ => rfl
  have t00 : ∀ v : Slice n, poleTail n v 0 0 = tail v 0 0 + C (poleShift n v) * X ^ (n - 1) :=
    fun _ => rfl
  have t01 : ∀ v : Slice n, poleTail n v 0 1 = tail v 0 1 + C (poleSum n v) * X ^ n := fun _ => rfl
  have hv0 : ∀ v : Slice n, tail v 1 0 = 0 → poleFunction n v = 0 ∧ poleSum n v = 0 :=
    fun v hv => by
      rw [poleFunction_apply, poleSum_apply, hv, mul_zero, coeff_zero]
      exact ⟨rfl, rfl⟩
  have s1 : ∀ v : Slice n, poleFunction n v = 0 →
      tail (fderiv ℂ poleMap z v) 1 0 = -(C f⁻¹ * tail v 1 0) := fun v hv => by
    refine hL v 1 0 _ fun t => ?_
    rw [h10, h10, hφ, poleMatrix_add_smul, t10, hv, C_0, mul_zero, add_zero, ← hf]
    ring
  have s2 : ∀ v : Slice n, tail v 1 0 = 0 → tail (fderiv ℂ poleMap z v) 1 1 =
      -(C (poleShift n v) * poleMatrix z 1 0 + C f⁻¹ * poleTail n v 1 1) := fun v hv => by
    refine hL v 1 1 _ fun t => ?_
    rw [h11, h11, hφ, hφ, poleMatrix_add_smul, poleMatrix_add_smul, t10, hv, (hv0 v hv).1, C_0,
      mul_zero, add_zero, ← hf, C_add, C_mul]
    ring
  have s3 : ∀ v : Slice n, tail v 1 0 = 0 → poleShift n v = 0 →
      tail (fderiv ℂ poleMap z v) 0 0 = -(C f * tail v 0 0) := fun v hv hk => by
    refine hL v 0 0 _ fun t => ?_
    rw [h00, h00, hφ, hφ, hφ, poleMatrix_add_smul, poleMatrix_add_smul, t10, t00, hv, (hv0 v hv).1,
      (hv0 v hv).2, hk, C_0, mul_zero, add_zero, add_zero, add_zero, ← hf]
    ring
  have s4 : ∀ v : Slice n, tail v 1 0 = 0 → tail v 1 1 = 0 → tail v 0 0 = 0 →
      tail (fderiv ℂ poleMap z v) 0 1 = -(C f * tail v 0 1) := fun v hv hv1 hv2 => by
    refine hL v 0 1 _ fun t => ?_
    have hk : poleShift n v = 0 := by rw [poleShift_apply, hv1, coeff_zero]
    rw [h01, h01, h00, h00, hφ, hφ, hφ]
    simp only [poleMatrix_add_smul, t10, t00, t01, t11, hv, hv1, hv2, hv0 v hv, hk, C_0, mul_zero,
      add_zero, ← hf]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨e, he, he'⟩ := exists_coordinates m
  have h0 : ∀ (v : Slice (m + 1)) a b, (∀ i : Fin m, (tail v a b).coeff i = 0) →
      (tail v a b).coeff m = 0 → tail v a b = 0 := fun v a b h h' => by
    ext i
    by_cases hi : i < m
    · exact h ⟨i, hi⟩
    · obtain rfl | hi := (not_lt.1 hi).eq_or_lt
      · exact h'
      · exact coeff_eq_zero_of_degree_lt ((degree_tail_lt v a b).trans_le (Nat.cast_le.2 hi))
  let r : Fin m × Fin 2 × Fin 2 ⊕ Fin 3 → ℕ :=
    Sum.elim (fun q => !![3, 4; 1, 3] q.2.1 q.2.2) ![0, 2, 4]
  have h := det_eq_prod_of_triangular e (fderiv ℂ poleMap z).toLinearMap r
    (Sum.elim (fun q => !![-f, -f; -f⁻¹, -f⁻¹] q.2.1 q.2.2) ![f⁻¹ ^ 2, -1, -f]) ?_
  · refine h.trans ?_
    have h1 : -f * -f * (-f⁻¹ * -f⁻¹) = 1 := by field_simp
    simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_two,
      Fin.prod_univ_three]
    refine (congrArg₂ _ (Finset.prod_eq_one fun i _ => h1) rfl).trans ?_
    rw [one_mul]
    change f⁻¹ ^ 2 * -1 * -f = f⁻¹
    field_simp
  · intro i v hv
    have r0 : 0 < r i → (tail v 1 0).coeff m = 0 := fun hi => (he' v).1 ▸ hv (.inr 0) hi
    have r1 : 1 < r i → tail v 1 0 = 0 := fun hi =>
      h0 v 1 0 (fun j => he v j 1 0 ▸ hv (.inl (j, 1, 0)) hi) (r0 (by omega))
    have r2 : 2 < r i → poleShift (m + 1) v = 0 := fun hi =>
      (he' v).2.1.symm.trans (hv (.inr 1) hi)
    have r3 : 3 < r i → tail v 1 1 = 0 := fun hi =>
      h0 v 1 1 (fun j => he v j 1 1 ▸ hv (.inl (j, 1, 1)) hi) (r2 (by omega))
    have r4 : 3 < r i → tail v 0 0 = 0 := fun hi =>
      h0 v 0 0 (fun j => he v j 0 0 ▸ hv (.inl (j, 0, 0)) hi) (by
        have h5 : (tail v 0 0).coeff m + (tail v 1 1).coeff m = 0 := coeff_tail_add hn v
        rwa [r3 hi, coeff_zero, add_zero] at h5)
    obtain ⟨i, a, b⟩ | i := i
    · rw [he, he]
      fin_cases a <;> fin_cases b
      · change (tail (fderiv ℂ poleMap z v) 0 0).coeff i = -f * (tail v 0 0).coeff i
        rw [s3 v (r1 (by simp [r])) (r2 (by simp [r])), coeff_neg, coeff_C_mul, neg_mul]
      · change (tail (fderiv ℂ poleMap z v) 0 1).coeff i = -f * (tail v 0 1).coeff i
        rw [s4 v (r1 (by simp [r])) (r3 (by simp [r])) (r4 (by simp [r])), coeff_neg, coeff_C_mul,
          neg_mul]
      · change (tail (fderiv ℂ poleMap z v) 1 0).coeff i = -f⁻¹ * (tail v 1 0).coeff i
        rw [s1 v (r0 (by simp [r])), coeff_neg, coeff_C_mul, neg_mul]
      · change (tail (fderiv ℂ poleMap z v) 1 1).coeff i = -f⁻¹ * (tail v 1 1).coeff i
        rw [s2 v (r1 (by simp [r])), t11, r2 (by simp [r]), C_0, neg_zero, zero_mul, zero_add,
          zero_mul, add_zero, coeff_neg, coeff_C_mul, neg_mul]
    · fin_cases i
      · refine (he' _).1.trans (Eq.trans ?_ (congrArg _ (he' v).1).symm)
        refine (coeff_tail_fderiv_poleMap hn hz
          (s := -(poleFunction (m + 1) v) / f ^ 2) ?_).trans ?_
        · have h5 := (((hasDerivAt_id (0 : ℂ)).mul_const (poleFunction (m + 1) v)).const_add f).inv
            (by simpa using hz)
          refine (h5.congr_deriv (by simp)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => ?_)
          have h6 : (poleMatrix (z + t • v) 1 0).coeff m = 1 := coeff_poleMatrix hn _
          change (poleProduct (z + t • v) 1 0).coeff m = (f + t * poleFunction (m + 1) v)⁻¹
          rw [h10, coeff_C_mul, h6, mul_one, hφ]
        · change _ = f⁻¹ ^ 2 * poleFunction (m + 1) v
          field_simp
      · refine (he' _).2.1.trans (Eq.trans ?_ (congrArg _ (he' v).2.1).symm)
        have h5 : (poleMatrix z 1 0).coeff m = 1 := coeff_poleMatrix hn z
        have h6 : (poleTail (m + 1) v 1 1).coeff m = 0 := coeff_eq_zero_of_degree_lt
          (mem_degreeLT.1 (poleTail_mem (a := 1) (b := 1) hn v (by simp)))
        change (tail (fderiv ℂ poleMap z v) 1 1).coeff m = -1 * poleShift (m + 1) v
        rw [s2 v (r1 (by simp [r])), coeff_neg, coeff_add, coeff_C_mul, coeff_C_mul, h5, h6,
          mul_zero, add_zero, mul_one, neg_one_mul]
      · refine (he' _).2.2.trans (Eq.trans ?_ (congrArg _ (he' v).2.2).symm)
        change (tail (fderiv ℂ poleMap z v) 0 1).coeff m = -f * (tail v 0 1).coeff m
        rw [s4 v (r1 (by simp [r])) (r3 (by simp [r])) (r4 (by simp [r])), coeff_neg, coeff_C_mul,
          neg_mul]

theorem injective_fderiv_poleMap : Function.Injective (fderiv ℂ poleMap z) :=
  (LinearMap.equivOfDetNeZero (fderiv ℂ poleMap z).toLinearMap
    ((det_fderiv_poleMap hn hz).trans_ne (inv_ne_zero hz))).injective

end Derivative

end SymplecticKhovanov
