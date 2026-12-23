/-
The eigenvalues of a diagonal operator with a bounded term, near the imaginary axis.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DiagonalGreen
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.CompactSpectrum
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Weights without eigenvalues

Let `D` be a diagonal operator on a real Hilbert space whose eigenvalues leave every bounded set,
and let `B` be any bounded operator, symmetric or not.  The complex eigenvalues of `D + B` with
bounded real parts are finitely many.  If no eigenvalue has a real part in a compact set, then
`D + B - m` is bounded below on the imaginary axis, uniformly for `m` in the set.

The complex numbers are written out: `x` and `y` are the real and the imaginary part of a vector.

## Main definitions

* `FurtherProofs.InstantonKnot.IsDiagonal`: the values of a diagonal operator.
* `FurtherProofs.InstantonKnot.IsEigenvalueAt`: complex eigenvalues of `D + B`.
* `FurtherProofs.InstantonKnot.IsClear`: lower bounds on the imaginary axis.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_not_isEigenvalueAt`: real parts of eigenvalues do not
  accumulate at zero.
* `FurtherProofs.InstantonKnot.exists_isClear`: the lower bounds.
-/

open Module Filter Topology Set
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
  (lam : ι → ℝ)

/-- The vector `p` is the value at `x` of the diagonal operator with the eigenvalues `lam`. -/
def IsDiagonal (x p : H) : Prop :=
  ∀ k, ⟪b k, p⟫ = lam k * ⟪b k, x⟫

variable {b lam}

/-- Vectors with the same coefficients are equal. -/
theorem eq_of_forall_inner_basis {x y : H} (h : ∀ k, ⟪b k, x⟫ = ⟪b k, y⟫) : x = y :=
  b.repr.injective (lp.ext (funext fun k => by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h k]))

/-- Eigenvalues which leave every bounded set are countably many. -/
theorem countable_of_eigenvalues (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    Countable ι := by
  choose F hF using fun n : ℕ => hfin (n + 1)
  refine countable_univ_iff.1 ((countable_iUnion fun n => (F n).countable_toSet).mono
    fun k _ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge |lam k|
  exact mem_iUnion.2 ⟨n, by_contra fun h => ((hF n k h).trans hn).not_gt (lt_add_one _)⟩

/-- A diagonal operator whose eigenvalues tend to zero is compact. -/
theorem exists_diagonal [CompleteSpace H] {c : ι → ℝ} (hc : ∀ ε > 0, {k | ε ≤ |c k|}.Finite) :
    ∃ R : H →L[ℝ] H, IsCompactOperator R ∧ ∀ x k, ⟪b k, R x⟫ = c k * ⟪b k, x⟫ := by
  classical
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ k, |c k| ≤ C := by
    obtain ⟨C, hC⟩ := ((hc 1 one_pos).image fun k => |c k|).bddAbove
    refine ⟨max 1 C, by positivity, fun k => ?_⟩
    by_contra! h
    exact (hC ⟨k, ((le_max_left _ _).trans_lt h).le, rfl⟩).not_gt ((le_max_right _ _).trans_lt h)
  have hsum {F : Finset ι} {N : ℝ} (hN : ∀ k ∈ F, |c k| ≤ N) (hN0 : 0 ≤ N) (x : H) :
      ∑ k ∈ F, (c k * ⟪b k, x⟫) ^ 2 ≤ (N * ‖x‖) ^ 2 := by
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inner_sq_le (b := b) F x) (sq_nonneg N))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le (hN k hk))
      (le_of_abs_le (hN k hk))) (sq_nonneg _)
  have hmem (x : H) : Memℓp (fun k => c k * ⟪b k, x⟫) 2 :=
    memℓp_gen' (C := (C * ‖x‖) ^ 2) fun F => by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using
        hsum (F := F) (fun k _ => hC k) hC0 x
  set f : H → H := fun x => b.repr.symm ⟨fun k => c k * ⟪b k, x⟫, hmem x⟩
  have hf (x : H) (k : ι) : ⟪b k, f x⟫ = c k * ⟪b k, x⟫ := by
    rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  set R : H →L[ℝ] H := LinearMap.mkContinuous
    { toFun := f
      map_add' := fun x y => eq_of_forall_inner_basis (b := b) fun k => by
        simp only [inner_add_right, hf, mul_add]
      map_smul' := fun a x => eq_of_forall_inner_basis (b := b) fun k => by
        simp only [inner_smul_right, hf, RingHom.id_apply, mul_left_comm] }
    C fun x => norm_le_of_sum_sq_le (b := b) (by positivity) fun F => by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, hf] using hsum (fun k _ => hC k) hC0 x
  have hR (x : H) (k : ι) : ⟪b k, R x⟫ = c k * ⟪b k, x⟫ := hf x k
  refine ⟨R, ?_, hR⟩
  have hcut (F : Finset ι) : IsCompactOperator (cut b F) := by
    have h0 : IsCompactOperator (∑ k ∈ F, (innerSL ℝ (b k)).smulRight (b k) : H →L[ℝ] H) := by
      refine Finset.sum_induction (fun k => (innerSL ℝ (b k)).smulRight (b k))
        (fun A : H →L[ℝ] H => IsCompactOperator A) (fun _ _ h h' => h.add h')
        isCompactOperator_zero fun k _ => ?_
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℝ (b k))).comp_clm (innerSL ℝ (b k))
    exact h0
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun F : Finset ι => cut b F ∘L R)
    ?_ (Eventually.of_forall fun F => (hcut F).comp_clm R)
  refine Metric.tendsto_atTop.2 fun ε hε => ⟨(hc (ε / 2) (half_pos hε)).toFinset, fun F hF => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x =>
    norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_).trans_lt (half_lt_self hε)
  have h1 (k : ι) : ⟪b k, (R - cut b F ∘L R) x⟫ = if k ∈ F then 0 else c k * ⟪b k, x⟫ := by
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right, inner_cut, hR]
    split_ifs <;> simp
  simp only [h1, ite_pow, zero_pow two_ne_zero, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine hsum (fun k hk => ?_) (half_pos hε).le x
  by_contra! h
  exact (Finset.mem_filter.1 hk).2 (hF ((Set.Finite.mem_toFinset _).2 h.le))

/-- **The resolvent of a diagonal operator** whose eigenvalues leave every bounded set. -/
theorem exists_resolvent_diagonal [CompleteSpace H]
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    ∃ (m : ℝ) (R : H →L[ℝ] H), IsCompactOperator R ∧
      (∀ x, IsDiagonal b lam (R x) (x + m • R x)) ∧
        ∀ x p, IsDiagonal b lam x p → x = R (p - m • x) := by
  classical
  obtain ⟨F, hF⟩ := hfin 2
  obtain ⟨m, hm, hmF⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset (F.image lam)
  have h0 (k : ι) : lam k - m ≠ 0 := fun h => by
    have h1 := sub_eq_zero.1 h
    by_cases hk : k ∈ F
    · exact hmF (Finset.mem_image.2 ⟨k, hk, h1⟩)
    · have h2 := hF k hk
      rw [h1, abs_of_pos hm.1] at h2
      linarith [hm.2]
  obtain ⟨R, hR, hRb⟩ := exists_diagonal (b := b) (c := fun k => (lam k - m)⁻¹) fun ε hε => by
    obtain ⟨G, hG⟩ := hfin (ε⁻¹ + |m| + 1)
    refine G.finite_toSet.subset fun k hk => ?_
    by_contra hkG
    have h1 := hG k hkG
    have h2 : |lam k| ≤ |lam k - m| + |m| := by simpa using abs_add_le (lam k - m) m
    have h3 : ε ≤ |lam k - m|⁻¹ := by rw [← abs_inv]; exact hk
    have h4 := inv_anti₀ hε h3
    rw [inv_inv] at h4
    linarith
  refine ⟨m, R, hR, fun x k => ?_, fun x p hp => eq_of_forall_inner_basis (b := b) fun k => ?_⟩
  · rw [inner_add_right, inner_smul_right, hRb]
    field_simp [h0 k]
    ring
  · rw [hRb, inner_sub_right, inner_smul_right, hp k, ← sub_mul, inv_mul_cancel_left₀ (h0 k)]


/-- Diagonal operators are symmetric. -/
theorem IsDiagonal.inner_eq {x y p q : H} (hx : IsDiagonal b lam x p) (hy : IsDiagonal b lam y q) :
    ⟪p, y⟫ = ⟪x, q⟫ := by
  refine (b.hasSum_inner_mul_inner p y).unique ?_
  convert b.hasSum_inner_mul_inner x q using 2 with k
  rw [hy k, real_inner_comm, hx k, real_inner_comm]
  ring

theorem IsDiagonal.smul {x p : H} (h : IsDiagonal b lam x p) (c : ℝ) :
    IsDiagonal b lam (c • x) (c • p) := fun k => by
  rw [inner_smul_right, inner_smul_right, h k, mul_left_comm]

variable (b lam) in
/-- The number `m + i ω` is an eigenvalue of `D + B`, where `D` is the diagonal operator with the
eigenvalues `lam`. -/
def IsEigenvalueAt (B : H →L[ℝ] H) (m ω : ℝ) : Prop :=
  ∃ x y p q, ¬ (x = 0 ∧ y = 0) ∧ IsDiagonal b lam x p ∧ IsDiagonal b lam y q ∧
    p + B x = m • x - ω • y ∧ q + B y = m • y + ω • x

variable (b lam) in
/-- The operator `D + B`, where `D` is the diagonal operator with the eigenvalues `lam`, is bounded
below by `c` on the imaginary axis. -/
def IsClear (B : H →L[ℝ] H) (c : ℝ) : Prop :=
  ∀ (ω : ℝ) (x y p q : H), IsDiagonal b lam x p → IsDiagonal b lam y q →
    c ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖p + B x - ω • y‖ ^ 2 + ‖q + B y + ω • x‖ ^ 2

/-- The imaginary part of a number where `D + B` is almost not bounded below. -/
theorem IsDiagonal.abs_mul_le {B : H →L[ℝ] H} {x y p q : H} (hx : IsDiagonal b lam x p)
    (hy : IsDiagonal b lam y q) (m ω : ℝ) :
    (|ω| - ‖B‖) * √(‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
      √(‖p + B x - m • x - ω • y‖ ^ 2 + ‖q + B y - m • y + ω • x‖ ^ 2) := by
  set P := p + B x - m • x - ω • y
  set Q := q + B y - m • y + ω • x
  set n := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have h1 : ω * n = ⟪Q, x⟫ - ⟪P, y⟫ + (⟪B x, y⟫ - ⟪B y, x⟫) := by
    have e1 : ⟪p, y⟫ = ⟪q, x⟫ := (hx.inner_eq hy).trans (real_inner_comm _ _)
    simp only [P, Q, n, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, e1]
    linear_combination m * real_inner_comm x y
  have h2 : |⟪Q, x⟫ - ⟪P, y⟫| ≤ √(‖P‖ ^ 2 + ‖Q‖ ^ 2) * √n := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.abs_le_sqrt ?_
    have h3 := abs_le.1 (abs_real_inner_le_norm Q x)
    have h4 := abs_le.1 (abs_real_inner_le_norm P y)
    have h5 : |⟪Q, x⟫ - ⟪P, y⟫| ≤ ‖Q‖ * ‖x‖ + ‖P‖ * ‖y‖ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h5 2).trans ?_
    nlinarith [sq_nonneg (‖Q‖ * ‖y‖ - ‖P‖ * ‖x‖)]
  have h6 : |⟪B x, y⟫ - ⟪B y, x⟫| ≤ ‖B‖ * n := by
    have h3 := (abs_real_inner_le_norm (B x) y).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))
    have h4 := (abs_real_inner_le_norm (B y) x).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg x))
    refine ((abs_sub _ _).trans (add_le_add h3 h4)).trans ?_
    nlinarith [mul_nonneg (norm_nonneg B) (sq_nonneg (‖x‖ - ‖y‖))]
  have h7 : |ω| * n ≤ √(‖P‖ ^ 2 + ‖Q‖ ^ 2) * √n + ‖B‖ * n := by
    rw [← abs_of_nonneg (show 0 ≤ n by positivity), ← abs_mul, h1,
      abs_of_nonneg (show 0 ≤ n by positivity)]
    exact (abs_add_le _ _).trans (add_le_add h2 h6)
  obtain h0 | h0 := (Real.sqrt_nonneg n).eq_or_lt
  · rw [← h0, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    linarith

/-- The imaginary parts of the eigenvalues are bounded. -/
theorem IsEigenvalueAt.abs_le {B : H →L[ℝ] H} {m ω : ℝ} (h : IsEigenvalueAt b lam B m ω) :
    |ω| ≤ ‖B‖ := by
  obtain ⟨x, y, p, q, h0, hx, hy, h1, h2⟩ := h
  have h3 := hx.abs_mul_le hy (B := B) m (-ω)
  rw [h1, h2, abs_neg, show m • x - ω • y - m • x - -ω • y = 0 by module,
    show m • y + ω • x - m • y + -ω • x = 0 by module, norm_zero, zero_pow two_ne_zero, add_zero,
    Real.sqrt_zero] at h3
  have h4 : 0 < √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    refine Real.sqrt_pos.2 ?_
    obtain hx0 | hy0 := not_and_or.1 h0
    · have := norm_pos_iff.2 hx0
      positivity
    · have := norm_pos_iff.2 hy0
      positivity
  by_contra! h5
  exact (mul_pos (sub_pos.2 h5) h4).not_ge h3

/-- The term of order zero in the equation `D w + B w = i ω w` for complex vectors, when `m` is
subtracted from `D`. -/
private def pairTerm (B : H →L[ℝ] H) (m ω : ℝ) : H × H →L[ℝ] H × H :=
  (B + m • ContinuousLinearMap.id ℝ H).prodMap (B + m • ContinuousLinearMap.id ℝ H) -
    ω • (-ContinuousLinearMap.snd ℝ H H).prod (ContinuousLinearMap.fst ℝ H H)

private theorem pairTerm_apply (B : H →L[ℝ] H) (m ω : ℝ) (x y : H) :
    pairTerm B m ω (x, y) = (B x + m • x + ω • y, B y + m • y - ω • x) := by
  simp [pairTerm]

private theorem isCompactOperator_prodMap {R : H →L[ℝ] H} (hR : IsCompactOperator R) :
    IsCompactOperator (R.prodMap R) := by
  have h1 : (R.prodMap R : H × H → H × H) = (ContinuousLinearMap.inl ℝ H H ∘ R) ∘
      ContinuousLinearMap.fst ℝ H H + (ContinuousLinearMap.inr ℝ H H ∘ R) ∘
        ContinuousLinearMap.snd ℝ H H := funext fun w => Prod.ext (by simp) (by simp)
  rw [h1]
  exact ((hR.clm_comp _).comp_clm _).add ((hR.clm_comp _).comp_clm _)

private theorem exists_equiv_add_pairTerm [CompleteSpace H] {m₀ ω : ℝ} {R B : H →L[ℝ] H}
    (hR : IsCompactOperator R) (hR1 : ∀ x, IsDiagonal b lam (R x) (x + m₀ • R x))
    (h : ¬ IsEigenvalueAt b lam B 0 ω) :
    ∃ U : (H × H) ≃L[ℝ] H × H, ∀ w, U w = w + R.prodMap R (pairTerm B m₀ ω w) := by
  have hU := SpectralFlow.CompactResolvent.bijective_add_of_isCompactOperator
    (K := R.prodMap R ∘L pairTerm B m₀ ω) (ContinuousLinearEquiv.refl ℝ (H × H))
      ((isCompactOperator_prodMap hR).comp_clm _) <| (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨x, y⟩ := w
    have h1 : x = R (-(B x + m₀ • x + ω • y)) ∧ y = R (-(B y + m₀ • y - ω • x)) := by
      have h2 : (x, y) + R.prodMap R (pairTerm B m₀ ω (x, y)) = 0 := hw
      rw [pairTerm_apply] at h2
      rw [map_neg, map_neg, ← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg]
      exact Prod.ext_iff.1 h2
    by_contra h0
    have hx := hR1 (-(B x + m₀ • x + ω • y))
    have hy := hR1 (-(B y + m₀ • y - ω • x))
    rw [← h1.1] at hx
    rw [← h1.2] at hy
    exact h ⟨x, y, _, _, fun h => h0 (Prod.ext h.1 h.2), hx, hy, by module, by module⟩
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hU.1) (LinearMap.range_eq_top.2 hU.2),
    fun w => rfl⟩

/-- **The eigenvalues** of `D + B` with bounded real parts are finitely many. -/
theorem finite_setOf_isEigenvalueAt [CompleteSpace H]
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (B : H →L[ℝ] H) (r : ℝ) :
    {z : ℂ | |z.re| ≤ r ∧ IsEigenvalueAt b lam B z.re z.im}.Finite := by
  obtain ⟨m₀, R, hR, hR1, hR2⟩ := exists_resolvent_diagonal (b := b) hfin
  set ω₀ := ‖B‖ + 1
  set J : H × H →L[ℝ] H × H := (-ContinuousLinearMap.snd ℝ H H).prod (ContinuousLinearMap.fst ℝ H H)
  set RR : H × H →L[ℝ] H × H := R.prodMap R
  set G : H × H →L[ℝ] H × H := pairTerm B m₀ ω₀
  have hG (x y : H) : G (x, y) = (B x + m₀ • x + ω₀ • y, B y + m₀ • y - ω₀ • x) :=
    pairTerm_apply B m₀ ω₀ x y
  have hRR : IsCompactOperator RR := isCompactOperator_prodMap hR
  obtain ⟨U, hUa⟩ := exists_equiv_add_pairTerm hR hR1 fun h : IsEigenvalueAt b lam B 0 ω₀ =>
    (h.abs_le.trans_lt (lt_add_one ‖B‖)).not_ge (le_abs_self _)
  set K : H × H →L[ℝ] H × H := (U.symm : H × H →L[ℝ] H × H) ∘L RR
  have hK : IsCompactOperator K := hRR.clm_comp U.symm.toContinuousLinearMap
  have hUK (w : H × H) : U (K w) = RR w := U.apply_symm_apply _
  have hKJ (w : H × H) : K (J w) = J (K w) := U.injective <| by
    have h1 (w : H × H) : RR (J w) = J (RR w) := by simp [RR, J]
    have h2 (w : H × H) : G (J w) = J (G w) := by
      obtain ⟨x, y⟩ := w
      rw [hG, show J (x, y) = (-y, x) from rfl, hG]
      exact Prod.ext (by simp [J]; abel) (by simp [J])
    rw [hUK, hUa, h2, h1, h1, ← map_add, ← hUa, hUK]
  set P := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  refine ((finite_setOf_eq_smul_of_comm (J := P.symm.toContinuousLinearMap ∘L J ∘L
      P.toContinuousLinearMap) (K := P.symm.toContinuousLinearMap ∘L K ∘L P.toContinuousLinearMap)
         (fun w => ?_) (fun a c w => ?_)
    ?_ (fun w => ?_) (|r| + ‖B‖ + ω₀)).preimage
      (sub_left_injective (b := ω₀ * Complex.I)).injOn).subset fun z hz => ?_
  · exact P.injective (Prod.ext (by simp [J]) (by simp [J]))
  · obtain ⟨⟨x, y⟩, rfl⟩ := P.symm.surjective w
    have h1 (v : H × H) : ‖P.symm v‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have h2 : a • P.symm (x, y) + c • (P.symm.toContinuousLinearMap ∘L J ∘L
        P.toContinuousLinearMap) (P.symm (x, y)) = P.symm (a • x - c • y, a • y + c • x) :=
      P.injective (Prod.ext (by simp [J, sub_eq_add_neg]) (by simp [J]))
    rw [h2, h1, h1]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  · exact (hK.comp_clm P.toContinuousLinearMap).clm_comp P.symm.toContinuousLinearMap
  · simp [hKJ]
  · have hz2 := hz.2.abs_le
    obtain ⟨x, y, p, q, h0, hx, hy, h1, h2⟩ := hz.2
    have e1 : (z - ω₀ * Complex.I).re = z.re := by simp
    have e2 : (z - ω₀ * Complex.I).im = z.im - ω₀ := by simp
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, P.symm (x, y), fun h => h0 ?_, ?_⟩
    · rw [e1, e2]
      have h3 := abs_sub z.im ω₀
      rw [abs_of_nonneg (show 0 ≤ ω₀ by positivity)] at h3
      linarith [hz.1, le_abs_self r]
    · simpa using P.symm.map_eq_zero_iff.1 h
    · have h3 : (x, y) = RR (p - m₀ • x, q - m₀ • y) := Prod.ext (hR2 x p hx) (hR2 y q hy)
      have h4 : (x, y) = z.re • K (x, y) + (z.im - ω₀) • J (K (x, y)) := U.injective <| by
        rw [← hKJ, ← map_smul K, ← map_smul K, ← map_add K, hUK, hUa, hG]
        nth_rewrite 1 [h3]
        rw [← map_add]
        refine congrArg RR (Prod.ext ?_ ?_)
        · rw [← eq_sub_iff_add_eq] at h1
          simp [J, h1]
          module
        · rw [← eq_sub_iff_add_eq] at h2
          simp [J, h2]
          module
      rw [e1, e2]
      exact P.injective (by simpa using h4)

/-- **The real parts of the eigenvalues** of `D + B` do not accumulate at zero. -/
theorem exists_forall_not_isEigenvalueAt [CompleteSpace H]
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (B : H →L[ℝ] H) :
    ∃ γ > 0, ∀ m ω, m ≠ 0 → |m| ≤ γ → ¬ IsEigenvalueAt b lam B m ω := by
  have h1 := ((finite_setOf_isEigenvalueAt (b := b) hfin B 1).image Complex.re).subset
    (sdiff_subset (t := {0}))
  obtain ⟨γ, hγ, h2⟩ := Metric.mem_nhds_iff.1
    (h1.isClosed.isOpen_compl.mem_nhds (x := 0) fun h => h.2 rfl)
  refine ⟨min 1 (γ / 2), lt_min one_pos (half_pos hγ), fun m ω hm hmγ h => ?_⟩
  refine h2 (mem_ball_zero_iff.2 ((hmγ.trans (min_le_right _ _)).trans_lt (half_lt_self hγ)))
    ⟨⟨⟨m, ω⟩, ⟨hmγ.trans (min_le_left _ _), h⟩, rfl⟩, hm⟩

/-- **Weights which are not the real part of an eigenvalue** are clear, uniformly on compact
sets. -/
theorem exists_isClear [CompleteSpace H] (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
    {B : H →L[ℝ] H} {M : Set ℝ} (hM : IsCompact M)
    (h : ∀ m ∈ M, ∀ ω, ¬ IsEigenvalueAt b lam B m ω) :
    ∃ c > 0, ∀ m ∈ M, IsClear b lam (B - m • ContinuousLinearMap.id ℝ H) c := by
  by_contra! h0
  obtain ⟨m₀, R, hR, -, hR2⟩ := exists_resolvent_diagonal (b := b) hfin
  have h1 (n : ℕ) : ∃ m ∈ M, ∃ ω : ℝ, ∃ x y p q : H, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 ∧
      IsDiagonal b lam x p ∧ IsDiagonal b lam y q ∧
        ‖p + B x - m • x - ω • y‖ ^ 2 + ‖q + B y - m • y + ω • x‖ ^ 2 <
          (1 / ((n : ℝ) + 1)) ^ 2 := by
    obtain ⟨m, hm, h2⟩ := h0 (1 / ((n : ℝ) + 1)) (by positivity)
    rw [IsClear] at h2
    push Not at h2
    obtain ⟨ω, x, y, p, q, hx, hy, h3⟩ := h2
    set r := ‖x‖ ^ 2 + ‖y‖ ^ 2
    have hr : 0 < r := by
      by_contra! h4
      exact (h3.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h4)).not_ge (by positivity)
    set s := (√r)⁻¹
    have hs : s ^ 2 * r = 1 := by
      rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
    have hs' (v : H) : ‖s • v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine ⟨m, hm, ω, s • x, s • y, s • p, s • q, ?_, hx.smul s, hy.smul s, ?_⟩
    · rw [hs', hs', ← mul_add, hs]
    · rw [show s • p + B (s • x) - m • s • x - ω • s • y =
          s • (p + (B - m • ContinuousLinearMap.id ℝ H) x - ω • y) by simp; module,
        show s • q + B (s • y) - m • s • y + ω • s • x =
          s • (q + (B - m • ContinuousLinearMap.id ℝ H) y + ω • x) by simp; module, hs', hs',
        ← mul_add]
      refine (mul_lt_mul_of_pos_left h3 (by positivity)).trans_eq ?_
      rw [mul_left_comm, hs, mul_one]
  choose m hm ω x y p q hn hx hy hlt using h1
  set P := fun n => p n + B (x n) - m n • x n - ω n • y n
  set Q := fun n => q n + B (y n) - m n • y n + ω n • x n
  have h1n (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hω (n : ℕ) : |ω n| ≤ ‖B‖ + 1 := by
    have h1 := (hx n).abs_mul_le (hy n) (B := B) (m n) (ω n)
    rw [hn n, Real.sqrt_one, mul_one] at h1
    have h2 := Real.sqrt_le_one.2 ((hlt n).le.trans (pow_le_one₀ (by positivity) (h1n n)))
    linarith
  have hPn (n : ℕ) : ‖P n‖ ≤ 1 / ((n : ℝ) + 1) := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    ((le_add_of_nonneg_right (sq_nonneg ‖Q n‖)).trans (hlt n).le)
  have hQn (n : ℕ) : ‖Q n‖ ≤ 1 / ((n : ℝ) + 1) := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    ((le_add_of_nonneg_left (sq_nonneg ‖P n‖)).trans (hlt n).le)
  obtain ⟨Cm, hCm⟩ := hM.isBounded.exists_norm_le
  have hxn (n : ℕ) : ‖x n‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [hn n, sq_nonneg ‖y n‖])
  have hyn (n : ℕ) : ‖y n‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [hn n, sq_nonneg ‖x n‖])
  have hb (n : ℕ) {u v w : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      w - B u + m n • u + ω n • v - m₀ • u ∈
        Metric.closedBall (0 : H) (1 + ‖B‖ + Cm + (‖B‖ + 1) + |m₀|) := by
    refine mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add hw ?_)) ?_)) ?_)) ?_))
    · exact (B.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg B) hu)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (hCm _ (hm n))
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (hω n)
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) hu
  have hp (n : ℕ) : p n = P n - B (x n) + m n • x n + ω n • y n := by simp only [P]; module
  have hq (n : ℕ) : q n = Q n - B (y n) + m n • y n + ω n • -x n := by simp only [Q]; module
  obtain ⟨K, hK, hK'⟩ := hR.image_closedBall_subset_compact (1 + ‖B‖ + Cm + (‖B‖ + 1) + |m₀|)
  obtain ⟨⟨m', ω', x', y'⟩, ⟨hm', -⟩, φ, hφ, hlim⟩ :=
    (hM.prod ((isCompact_Icc (a := -(‖B‖ + 1)) (b := ‖B‖ + 1)).prod (hK.prod hK))).tendsto_subseq
      (x := fun n => (m n, ω n, x n, y n)) fun n => ⟨hm n, abs_le.1 (hω n),
        hR2 _ _ (hx n) ▸ hK' ⟨_, hp n ▸ hb n (hxn n) (hyn n) ((hPn n).trans (h1n n)), rfl⟩,
        hR2 _ _ (hy n) ▸ hK' ⟨_, hq n ▸ hb n (hyn n) ((norm_neg _).trans_le (hxn n))
          ((hQn n).trans (h1n n)), rfl⟩⟩
  obtain ⟨hl1, hl2, hl3, hl4⟩ : Tendsto (m ∘ φ) atTop (𝓝 m') ∧ Tendsto (ω ∘ φ) atTop (𝓝 ω') ∧
      Tendsto (x ∘ φ) atTop (𝓝 x') ∧ Tendsto (y ∘ φ) atTop (𝓝 y') := by
    simp only [nhds_prod_eq, tendsto_prod_iff'] at hlim
    exact hlim
  have hε : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlp : Tendsto (p ∘ φ) atTop (𝓝 (0 - B x' + m' • x' + ω' • y')) := by
    refine Tendsto.congr (fun n => (hp (φ n)).symm) ((((squeeze_zero_norm (fun n => hPn (φ n))
      hε).sub ((B.continuous.tendsto x').comp hl3)).add (hl1.smul hl3)).add (hl2.smul hl4))
  have hlq : Tendsto (q ∘ φ) atTop (𝓝 (0 - B y' + m' • y' + ω' • -x')) := by
    refine Tendsto.congr (fun n => (hq (φ n)).symm) ((((squeeze_zero_norm (fun n => hQn (φ n))
      hε).sub ((B.continuous.tendsto y').comp hl4)).add (hl1.smul hl4)).add (hl2.smul hl3.neg))
  have hd {u v : ℕ → H} {u' v' : H} (h : ∀ n, IsDiagonal b lam (u n) (v n))
      (hu : Tendsto (u ∘ φ) atTop (𝓝 u')) (hv : Tendsto (v ∘ φ) atTop (𝓝 v')) :
      IsDiagonal b lam u' v' := fun k => tendsto_nhds_unique (tendsto_const_nhds.inner hv)
    (((tendsto_const_nhds.inner hu).const_mul (lam k)).congr fun n => (h (φ n) k).symm)
  refine h m' hm' (-ω') ⟨x', y', _, _, fun h0 => ?_, hd hx hl3 hlp, hd hy hl4 hlq, by module,
    by module⟩
  have h1 := ((hl3.norm.pow 2).add (hl4.norm.pow 2)).congr fun n => hn (φ n)
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  simp [h0.1, h0.2] at h2

namespace IsClear

variable {B : H →L[ℝ] H} {c : ℝ} (h : IsClear b lam B c)
include h

theorem not_isEigenvalueAt (hc : 0 < c) (ω : ℝ) : ¬ IsEigenvalueAt b lam B 0 ω := by
  rintro ⟨x, y, p, q, h0, hx, hy, h1, h2⟩
  have h3 := h (-ω) x y p q hx hy
  rw [h1, h2, show (0 : ℝ) • x - ω • y - -ω • y = 0 by module,
    show (0 : ℝ) • y + ω • x + -ω • x = 0 by module, norm_zero, zero_pow two_ne_zero,
    add_zero] at h3
  have h4 := nonpos_of_mul_nonpos_right h3 (by positivity)
  have h5 := sq_nonneg ‖x‖
  have h6 := sq_nonneg ‖y‖
  exact h0 ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩

/-- The operator with the opposite sign. -/
theorem neg : IsClear b (-lam) (-B) c := fun ω x y p q hx hy => by
  have h1 {x p : H} (hx : IsDiagonal b (-lam) x p) : IsDiagonal b lam x (-p) := fun k => by
    rw [inner_neg_right, hx k, Pi.neg_apply, neg_mul, neg_neg]
  refine (h (-ω) x y (-p) (-q) (h1 hx) (h1 hy)).trans_eq ?_
  rw [← norm_neg (-p + B x - -ω • y), ← norm_neg (-q + B y + -ω • x)]
  congr 3
  · simp only [_root_.neg_apply]
    module
  · simp only [_root_.neg_apply]
    module

/-- **The adjoint** is bounded below by the same number. -/
theorem adjoint [CompleteSpace H] (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (hc : 0 < c) :
    IsClear b lam (ContinuousLinearMap.adjoint B) c := by
  intro ω x' y' p' q' hx' hy'
  obtain ⟨m₀, R, hR, hR1, hR2⟩ := exists_resolvent_diagonal (b := b) hfin
  obtain ⟨U, hU⟩ := exists_equiv_add_pairTerm hR hR1 (h.not_isEigenvalueAt hc ω)
  obtain ⟨⟨x, y⟩, hxy⟩ := U.surjective (R.prodMap R (x', y'))
  have h1 : x = R (x' - (B x + m₀ • x + ω • y)) ∧ y = R (y' - (B y + m₀ • y - ω • x)) := by
    rw [hU, pairTerm_apply, ← eq_sub_iff_add_eq, ← map_sub] at hxy
    exact Prod.ext_iff.1 hxy
  have hx := hR1 (x' - (B x + m₀ • x + ω • y))
  have hy := hR1 (y' - (B y + m₀ • y - ω • x))
  rw [← h1.1] at hx
  rw [← h1.2] at hy
  have h2 := h (-ω) x y _ _ hx hy
  rw [show x' - (B x + m₀ • x + ω • y) + m₀ • x + B x - -ω • y = x' by module,
    show y' - (B y + m₀ • y - ω • x) + m₀ • y + B y + -ω • x = y' by module] at h2
  set g := p' + ContinuousLinearMap.adjoint B x' - ω • y'
  set k := q' + ContinuousLinearMap.adjoint B y' + ω • x'
  have h3 : ‖x'‖ ^ 2 + ‖y'‖ ^ 2 = ⟪x, g⟫ + ⟪y, k⟫ := by
    have e1 := hx.inner_eq hx'
    have e2 := hy.inner_eq hy'
    simp only [g, k, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq] at e1 e2 ⊢
    linarith
  have h4 := (abs_le.1 (abs_real_inner_le_norm x g)).2
  have h5 := (abs_le.1 (abs_real_inner_le_norm y k)).2
  obtain h0 | h0 := (show 0 ≤ ‖x'‖ ^ 2 + ‖y'‖ ^ 2 by positivity).eq_or_lt
  · rw [← h0, mul_zero]
    positivity
  · have h6 : (‖x'‖ ^ 2 + ‖y'‖ ^ 2) ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖g‖ ^ 2 + ‖k‖ ^ 2) := by
      refine (pow_le_pow_left₀ h0.le (h3.trans_le (add_le_add h4 h5)) 2).trans ?_
      nlinarith [sq_nonneg (‖x‖ * ‖k‖ - ‖y‖ * ‖g‖)]
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg c),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ ‖g‖ ^ 2 + ‖k‖ ^ 2 by positivity)]

end IsClear

end FurtherProofs.InstantonKnot
