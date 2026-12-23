/-
Dominant polynomial maps: the Jacobian criterion and sweeps by exponentials of nilpotent maps.
-/
import Canon.Lemmas.InvariantTheory.Reflection.Polynomial
import Canon.Lemmas.InvariantTheory.Restriction.LinearPullback
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Dominant polynomial maps

In characteristic zero a polynomial map with surjective differential at a point pulls back
injectively: a relation between the coordinates of least degree has all partial derivatives zero.
For endomorphisms `A l` of `ι → k` and a linear map `j : (κ → k) → (ι → k)` the map
`(s, x) ↦ ∏ l, exp (s l • A l) (j x)`, with the exponential series cut at a degree `N ≥ 2`, has
surjective differential at `(0, x₀)` if the `A l (j x₀)` and the range of `j` span.

## Main definitions

* `MvPolynomial.expSweep A j N`: the coordinates of that map.

## Main results

* `MvPolynomial.injective_aeval_of_span_jacobian`: the criterion.
* `MvPolynomial.injective_aeval_expSweep`: the sweep is dominant.
-/

namespace MvPolynomial

variable {k : Type*} [Field k] {ι σ : Type*} [Fintype ι]

/-- **The Jacobian criterion for dominance**: if the columns of the Jacobian at some point span,
the pullback of polynomials is injective. -/
theorem injective_aeval_of_span_jacobian [CharZero k] [Finite σ] (Φ : ι → MvPolynomial σ k)
    (z : σ → k)
    (h : Submodule.span k (Set.range fun s => fun i => eval z (pderiv s (Φ i))) = ⊤) :
    Function.Injective (aeval (R := k) Φ) := by
  classical
  have := Fintype.ofFinite σ
  -- a right inverse of the Jacobian at the point
  have hsolve : ∀ i₀ : ι, ∃ r : σ → k,
      ∑ s, r s • (fun i => eval z (pderiv s (Φ i))) = Pi.single i₀ 1 := fun i₀ =>
    Submodule.mem_span_range_iff_exists_fun k |>.1 (h ▸ Submodule.mem_top)
  choose r hr using hsolve
  let M : Matrix ι ι (MvPolynomial σ k) :=
    Matrix.of fun i i₀ => ∑ s, C (r i₀ s) * pderiv s (Φ i)
  have hM : M.det ≠ 0 := fun h0 => by
    have h1 : M.map (eval z) = 1 := by
      ext i i₀
      have := congrFun (hr i₀) i
      simpa [M, Matrix.one_apply, Pi.single_apply] using this
    have := congrArg Matrix.det h1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  induction hn : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ n IH =>
    subst hn
    have hpd : ∀ i, pderiv i F = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨i₁, hi₁⟩ := hne
      have hzero : (fun i => aeval Φ (pderiv i F)) = 0 := by
        refine Matrix.eq_zero_of_vecMul_eq_zero hM (_root_.funext fun i₀ => ?_)
        simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Finset.mul_sum, Pi.zero_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ => ?_
        simp only [mul_left_comm _ (C (r i₀ s)), ← Finset.mul_sum, ← pderiv_aeval_chainRule, hF,
          map_zero, mul_zero]
      have hdeg : (pderiv i₁ F).totalDegree < F.totalDegree := by
        obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup (pderiv i₁ F).support
          (support_nonempty.mpr hi₁) fun s => s.sum fun _ e => e
        have hm' : m + Finsupp.single i₁ 1 ∈ F.support := by
          rw [mem_support_iff]
          intro h0
          have h1 := coeff_pderiv F m (i := i₁)
          rw [h0, zero_mul] at h1
          exact mem_support_iff.mp hm h1
        have h2 := le_totalDegree hm'
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at h2
        have h3 : (pderiv i₁ F).totalDegree = m.sum fun _ e => e := hdeg
        omega
      exact hi₁ (IH _ hdeg _ (congrFun hzero i₁) rfl)
    have hC : F = C (F.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hm (Finsupp.ext h')
      have h0 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
      have h1 := coeff_pderiv F (m - Finsupp.single i 1) (i := i)
      rw [hpd i, coeff_zero, h0] at h1
      rw [coeff_C, if_neg (Ne.symm hm)]
      refine (mul_eq_zero.1 h1.symm).resolve_right ?_
      exact Nat.cast_add_one_ne_zero _
    rw [hC, aeval_C, algebraMap_eq, C_eq_zero] at hF
    rw [hC, hF, map_zero]

/-- A partial derivative at a point is the linear coefficient along a coordinate line. -/
theorem eval_pderiv_eq_coeff_one [DecidableEq σ] (z : σ → k) (v : σ) (F : MvPolynomial σ k) :
    eval z (pderiv v F) =
      (aeval (fun w => Polynomial.C (z w) + if w = v then Polynomial.X else 0) F).coeff 1 := by
  have h0 : ∀ G : MvPolynomial σ k,
      (aeval (fun w => Polynomial.C (z w) + if w = v then Polynomial.X else 0) G).coeff 0 =
        eval z G := fun G => by
    induction G using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p w hp => by_cases hw : w = v <;> simp [hp, hw, Polynomial.mul_coeff_zero]
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, eval_X, map_mul, aeval_X, mul_add,
      Polynomial.coeff_add, Polynomial.coeff_mul_C]
    by_cases hw : w = v
    · subst hw
      simp [h0]
    · simp [hw, pderiv_X_of_ne hw]

section Sweep

variable [CharZero k] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}

/-- The coordinates of `(s, x) ↦ ∏ l, exp (s l • A l) (j x)`, the series cut at degree `N`. -/
noncomputable def expSweep (A : Fin m → Module.End k (ι → k)) (j : (κ → k) →ₗ[k] (ι → k)) (N : ℕ) :
    ι → MvPolynomial (Fin m ⊕ κ) k :=
  ((List.finRange m).map fun l => ∑ n ∈ Finset.range N,
      ((n.factorial : k)⁻¹ • (X (Sum.inl l) : MvPolynomial (Fin m ⊕ κ) k) ^ n) •
        (LinearMap.toMatrix' (A l) ^ n).map (algebraMap k (MvPolynomial (Fin m ⊕ κ) k))).prod.mulVec
    fun i => rename Sum.inr ((LinearMap.toMatrix' j).toMvPolynomial i)

omit [CharZero k] in
/-- The sweep substituted by values in an algebra. -/
theorem aeval_expSweep {S : Type*} [CommRing S] [Algebra k S]
    (A : Fin m → Module.End k (ι → k)) (j : (κ → k) →ₗ[k] (ι → k)) (N : ℕ)
    (q : Fin m ⊕ κ → S) :
    (fun i => aeval q (expSweep A j N i)) =
      ((List.finRange m).map fun l => ∑ n ∈ Finset.range N,
          ((n.factorial : k)⁻¹ • q (Sum.inl l) ^ n) •
            (LinearMap.toMatrix' (A l) ^ n).map (algebraMap k S)).prod.mulVec
        fun i => ∑ c, algebraMap k S (LinearMap.toMatrix' j i c) * q (Sum.inr c) := by
  refine _root_.funext fun i => ?_
  change (aeval q).toRingHom _ = _
  rw [expSweep, RingHom.map_mulVec]
  refine congrFun (congrArg₂ Matrix.mulVec ?_ (_root_.funext fun i => ?_)) i
  · rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
    rw [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ext a b
    simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, map_mul, map_smul, map_pow, aeval_X, AlgHom.commutes]
  · simp [Matrix.toMvPolynomial, ← C_mul_X_eq_monomial, algebraMap_eq]

omit [CharZero k] in
/-- The value of the sweep at a point. -/
theorem eval_expSweep (A : Fin m → Module.End k (ι → k)) (j : (κ → k) →ₗ[k] (ι → k)) (N : ℕ)
    (z : Fin m ⊕ κ → k) :
    (fun i => eval z (expSweep A j N i)) =
      ((List.finRange m).map fun l => ∑ n ∈ Finset.range N,
          ((n.factorial : k)⁻¹ * z (Sum.inl l) ^ n) • A l ^ n).prod (j fun c => z (Sum.inr c)) := by
  have h := aeval_expSweep A j N z
  simp only [aeval_eq_eval] at h
  rw [h]
  have hj : (fun i => ∑ c, algebraMap k k (LinearMap.toMatrix' j i c) * z (Sum.inr c)) =
      j fun c => z (Sum.inr c) := by
    rw [← LinearMap.toMatrix'_mulVec]
    rfl
  rw [hj, ← LinearMap.toMatrix'_mulVec ((List.map _ _).prod)]
  refine congrArg (fun P => Matrix.mulVec P _) ?_
  change _ = LinearMap.toMatrixAlgEquiv' _
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_pow]
  change _ = _ • LinearMap.toMatrix' (A l) ^ n
  simp

/-- The sweep is dominant when the images `A l (j x₀)` and the range of `j` span. -/
theorem injective_aeval_expSweep (A : Fin m → Module.End k (ι → k))
    (j : (κ → k) →ₗ[k] (ι → k)) {N : ℕ} (hN : 2 ≤ N) (x₀ : κ → k)
    (h : Submodule.span k (Set.range fun l => A l (j x₀)) ⊔ j.range = ⊤) :
    Function.Injective (aeval (R := k) (expSweep A j N)) := by
  classical
  set z : Fin m ⊕ κ → k := Sum.elim 0 x₀
  refine injective_aeval_of_span_jacobian _ z (eq_top_iff.2 ?_)
  rw [← h, sup_le_iff, Submodule.span_le, Set.range_subset_iff]
  have hterm : ∀ {S : Type _} [CommRing S] [Algebra k S] (l : Fin m),
      (∑ n ∈ Finset.range N, ((n.factorial : k)⁻¹ • (0 : S) ^ n) •
        (LinearMap.toMatrix' (A l) ^ n).map (algebraMap k S)) = 1 := fun {S} _ _ l => by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n _ hn; simp [hn]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  have hline : ∀ v : Fin m ⊕ κ, (fun i => eval z (pderiv v (expSweep A j N i))) =
      fun i => (aeval (fun w => Polynomial.C (z w) + if w = v then Polynomial.X else 0)
        (expSweep A j N i)).coeff 1 := fun v => _root_.funext fun i => eval_pderiv_eq_coeff_one _ _ _
  refine ⟨fun l₀ => Submodule.subset_span ⟨Sum.inl l₀, ?_⟩, ?_⟩
  · refine (hline _).trans (_root_.funext fun i => ?_)
    rw [congrFun (aeval_expSweep A j N _) i]
    rw [List.prod_map_eq_pow_single l₀ _ (fun l hl _ => by
      simpa [z, hl] using hterm (S := Polynomial k) l)]
    rw [List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange l₀), pow_one]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      Polynomial.finsetSum_coeff]
    rw [← LinearMap.toMatrix'_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [← LinearMap.toMatrix'_mulVec]
      simp [z, Matrix.mulVec, dotProduct, Polynomial.algebraMap_eq, ← map_mul,
        ← map_sum]
    · intro n _ hn
      simp [z, Polynomial.algebraMap_eq, ← map_mul, ← map_sum, Polynomial.coeff_X_pow, Ne.symm hn]
    · intro h1; exact absurd (Finset.mem_range.2 (by omega)) h1
  · rintro _ ⟨x, rfl⟩
    rw [pi_eq_sum_univ' x, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr c, ?_⟩)
    refine (hline _).trans (_root_.funext fun i => ?_)
    rw [congrFun (aeval_expSweep A j N _) i, List.prod_eq_one (by
      intro P hP
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hP
      simpa [z] using hterm (S := Polynomial k) l), Matrix.one_mulVec]
    simp [z, Polynomial.algebraMap_eq, apply_ite (fun P : Polynomial k => P.coeff 1)]

end Sweep

end MvPolynomial
