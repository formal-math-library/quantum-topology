/-
The loci of matrices with a double eigenvalue as a family.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.DoubleLocus
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The family of the double loci

The matrices of the slice with a two-dimensional eigenspace for the double eigenvalue `d` and the
other eigenvalues `o` are the zeros of a polynomial map that depends on `d` and `o`.  Where the
values of `o` are distinct it is a submersion, and the motions of `d` and `o` lift with linear
growth.

## Main definition

* `FurtherProofs.SeidelSmith.locusEquation`

## Main results

* `FurtherProofs.SeidelSmith.mem_doubleLocus_iff_locusEquation`
* `FurtherProofs.SeidelSmith.contDiff_locusEquation`
* `FurtherProofs.SeidelSmith.surjective_fderiv_locusEquation`
* `FurtherProofs.SeidelSmith.exists_lift_locusEquation`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The mean of a double and `2 n` simple eigenvalues. -/
def locusMean (p : ℂ × (Fin (2 * n) → ℂ)) : ℂ :=
  (2 * p.1 + ∑ k, p.2 k) / (2 * n + 2)

/-- The eigenvalues less their mean. -/
def locusRoots (p : ℂ × (Fin (2 * n) → ℂ)) : Fin 2 ⊕ Fin (2 * n) → ℂ :=
  Sum.elim (fun _ => p.1 - locusMean p) fun k => p.2 k - locusMean p

/-- The equation of the family of the double loci. -/
def locusEquation (n : ℕ) (q : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) :
    (Fin 2 × Fin 2 → ℂ) × (Fin (2 * n - 1) → ℂ) :=
  (fun a => (blockPolynomial q.2 a.1 a.2).eval (q.1.1 - locusMean q.1), fun k =>
    (blockPolynomial q.2).det.coeff (k + 2) - (∏ i, (X - C (locusRoots q.1 i))).coeff (k + 2))

/-- The sum of the normalised eigenvalues. -/
theorem sum_locusRoots (p : ℂ × (Fin (2 * n) → ℂ)) : ∑ i, locusRoots p i = 0 := by
  have h : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  rw [Fintype.sum_sum_type]
  simp only [locusRoots, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, locusMean]
  push_cast
  field_simp
  ring

/-- The product of the linear factors. -/
theorem prod_locusRoots (p : ℂ × (Fin (2 * n) → ℂ)) : ∏ i, (X - C (locusRoots p i)) =
    (X - C (p.1 - locusMean p)) ^ 2 * ∏ k, (X - C (p.2 k - locusMean p)) := by
  rw [Fintype.prod_sum_type]
  simp [locusRoots]

/-- **The double loci are the zero sets of the equation.** -/
theorem mem_doubleLocus_iff_locusEquation (p : ℂ × (Fin (2 * n) → ℂ)) (y : Slice (n + 1)) :
    y ∈ doubleLocus n (p.1 - locusMean p) (fun k => p.2 k - locusMean p) ↔
      locusEquation n (p, y) = 0 := by
  have hdet : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ[X],
      (∀ a b, blockPolynomial y a b = (X - C (p.1 - locusMean p)) * Q a b) →
        (blockPolynomial y).det = (X - C (p.1 - locusMean p)) ^ 2 * Q.det := fun Q h => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, h, h, h, h]
    ring
  rw [mem_doubleLocus_iff]
  refine ⟨fun ⟨Q, hQ, hPQ, hQdet⟩ => Prod.ext (funext fun a => ?_) (funext fun k => ?_),
    fun h => ?_⟩
  · simp [locusEquation, hPQ]
  · change (blockPolynomial y).det.coeff _ - (∏ i, (X - C (locusRoots p i))).coeff _ = 0
    rw [hdet Q hPQ, hQdet, prod_locusRoots, sub_self]
  · obtain ⟨Q, hQ, hPQ⟩ := (isMonicOfDegree_blockPolynomial y).exists_eq_mul
      fun a b => congrFun (congrArg Prod.fst h) (a, b)
    refine ⟨Q, hQ, hPQ, sub_eq_zero.1 (by_contra fun hne => ?_)⟩
    have h1 : (X - C (p.1 - locusMean p)) ^ 2 * (Q.det - ∏ k, (X - C (p.2 k - locusMean p))) =
        (blockPolynomial y).det - ∏ i, (X - C (locusRoots p i)) := by
      rw [hdet Q hPQ, prod_locusRoots, mul_sub]
    have h2 : ∀ k, 2 ≤ k → ((blockPolynomial y).det - ∏ i, (X - C (locusRoots p i))).coeff k = 0 :=
        fun k hk => by
      have hm : (∏ i, (X - C (locusRoots p i))).Monic :=
        monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
      have hd : (∏ i, (X - C (locusRoots p i))).natDegree = 2 * n + 2 := by
        rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin, add_comm]
      rw [coeff_sub, sub_eq_zero]
      rcases lt_trichotomy k (2 * n + 1) with hk' | rfl | hk'
      · have h3 := congrFun (congrArg Prod.snd h) ⟨k - 2, by omega⟩
        rw [Prod.snd_zero, Pi.zero_apply] at h3
        simpa [show k - 2 + 2 = k by omega] using sub_eq_zero.1 h3
      · have h3 := prod_X_sub_C_coeff_card_pred Finset.univ (locusRoots p) (by simp)
        rw [sum_locusRoots, neg_zero] at h3
        have h4 := coeff_det_blockPolynomial (by omega) y
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h4
        rw [h4, ← h3]
        congr 1
        simp
        omega
      · rcases (show 2 * n + 2 ≤ k from hk').eq_or_lt with rfl | hk'
        · rw [← hd, hm.coeff_natDegree, hd, show 2 * n + 2 = (n + 1) + (n + 1) by ring,
            (isMonicOfDegree_blockPolynomial y).coeff_det]
        · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk'), coeff_eq_zero_of_natDegree_lt
            ((isMonicOfDegree_blockPolynomial y).natDegree_det.trans_lt (by omega))]
    have h3 := (((monic_X_sub_C (p.1 - locusMean p)).pow 2).natDegree_mul' hne)
    rw [h1] at h3
    have h4 : ((blockPolynomial y).det - ∏ i, (X - C (locusRoots p i))) ≠ 0 := by
      rw [← h1]
      exact mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero _)) hne
    refine leadingCoeff_ne_zero.2 h4 (h2 _ ?_)
    rw [h3, natDegree_pow, natDegree_X_sub_C]
    omega

/-- The values of the polynomials of matrices. -/
theorem eval_blockPolynomial (y : Slice n) (a b : Fin 2) (z : ℂ) : (blockPolynomial y a b).eval z =
    (if a = b then z ^ n else 0) - ∑ i : Fin n, y.1 (i, a, b) * z ^ (n - 1 - i.val) := by
  have h : tail y a b = ∑ i : Fin n, monomial (n - 1 - i) (y.1 (i, a, b)) := rfl
  rw [blockPolynomial, Matrix.sub_apply, h, eval_sub, eval_finsetSum, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  congr 1
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun i _ => eval_monomial

/-- The mean is smooth. -/
theorem contDiff_locusMean : ContDiff ℂ ω (locusMean (n := n)) :=
  ((contDiff_const.mul contDiff_fst).add (ContDiff.sum fun k _ =>
    (contDiff_apply _ _ k).comp contDiff_snd)).div_const _

/-- The equation is polynomial. -/
theorem contDiff_locusEquation (n : ℕ) : ContDiff ℂ ω (locusEquation n) := by
  have h1 : ContDiff ℂ ω fun q : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) =>
      q.1.1 - locusMean q.1 :=
    (contDiff_fst.comp contDiff_fst).sub (contDiff_locusMean.comp contDiff_fst)
  refine (contDiff_pi.2 fun a => ?_).prodMk (contDiff_pi.2 fun k => ?_)
  · simp only [eval_blockPolynomial]
    refine ContDiff.sub ?_ (ContDiff.sum fun i _ => ContDiff.mul ?_ (h1.pow _))
    · split_ifs
      · exact h1.pow _
      · exact contDiff_const
    · exact ((EuclideanSpace.proj (𝕜 := ℂ) (i, a.1, a.2)).comp
        (sliceDirection (n + 1)).subtypeL).contDiff.comp contDiff_snd
  · have h2 : ContDiff ℂ ω fun y : Slice (n + 1) => (blockPolynomial y).det.coeff (k + 2) := by
      have h := contDiff_pi.1 (contDiff_adjointQuotient (n + 1)) ⟨k + 2, by omega⟩
      simpa only [adjointQuotient_apply] using h
    refine (h2.comp contDiff_snd).sub (contDiff_coeff_prod Finset.univ (fun i => ?_) _)
    rcases i with i | i
    · exact h1
    · exact ((contDiff_apply ℂ ℂ i).comp (contDiff_snd.comp contDiff_fst)).sub
        (contDiff_locusMean.comp contDiff_fst)

/-- The normalised eigenvalues depend linearly on the eigenvalues. -/
theorem locusMean_add_smul (p w : ℂ × (Fin (2 * n) → ℂ)) (r : ℂ) :
    locusMean (p + r • w) = locusMean p + r * locusMean w := by
  simp only [locusMean, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The differential of the equation.** -/
theorem fderiv_locusEquation_apply (p w : ℂ × (Fin (2 * n) → ℂ)) (y v : Slice (n + 1)) :
    fderiv ℂ (locusEquation n) (p, y) (w, v) =
      (fun a : Fin 2 × Fin 2 => (blockPolynomial y a.1 a.2).derivative.eval (p.1 - locusMean p) *
        (w.1 - locusMean w) - (tail v a.1 a.2).eval (p.1 - locusMean p),
        fun k : Fin (2 * n - 1) => -(mixedDet (blockPolynomial y) (tail v)).coeff (k + 2) +
            (∑ i, C (locusRoots w i) * ∏ j ∈ Finset.univ.erase i,
              (X - C (locusRoots p j))).coeff (k + 2)) := by
  have h := ((contDiff_locusEquation n).differentiable (by simp)
    (p, y)).hasFDerivAt.hasLineDerivAt (w, v)
  refine Prod.ext (funext fun a => ?_) (funext fun k => ?_)
  · have h1 := hasDerivAt_pi.1 ((ContinuousLinearMap.fst ℂ _ _).hasFDerivAt.comp_hasDerivAt 0 h) a
    refine h1.unique ?_
    have h2 : HasDerivAt (fun r : ℂ => p.1 - locusMean p + r * (w.1 - locusMean w))
        (w.1 - locusMean w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (w.1 - locusMean w)).const_add
        (p.1 - locusMean p)
    have h3 := (((blockPolynomial y a.1 a.2).hasDerivAt _).comp (0 : ℂ) h2).sub
      ((hasDerivAt_id (0 : ℂ)).mul (((tail v a.1 a.2).hasDerivAt _).comp (0 : ℂ) h2))
    have h4 : ∀ r : ℂ, (locusEquation n ((p, y) + r • (w, v))).1 a =
        (blockPolynomial y a.1 a.2).eval (p.1 - locusMean p + r * (w.1 - locusMean w)) -
          r * (tail v a.1 a.2).eval (p.1 - locusMean p + r * (w.1 - locusMean w)) := fun r => by
      have h5 : blockPolynomial (y + r • v) = blockPolynomial y - r • tail v := by
        rw [blockPolynomial, blockPolynomial, map_add, map_smul, sub_sub]
      change (blockPolynomial (y + r • v) a.1 a.2).eval ((p + r • w).1 - locusMean (p + r • w)) = _
      rw [h5, locusMean_add_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Matrix.sub_apply,
        eval_sub, Matrix.smul_apply, eval_smul, smul_eq_mul,
        show p.1 + r * w.1 - (locusMean p + r * locusMean w) =
          p.1 - locusMean p + r * (w.1 - locusMean w) by ring]
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall h4)
    simp
  · have h1 := hasDerivAt_pi.1 ((ContinuousLinearMap.snd ℂ _ _).hasFDerivAt.comp_hasDerivAt 0 h) k
    refine h1.unique ?_
    have h2 := (hasDerivAt_pi.1 (((contDiff_adjointQuotient (n + 1)).differentiable (by simp)
      y).hasFDerivAt.hasLineDerivAt v)) ⟨k + 2, by omega⟩
    rw [fderiv_adjointQuotient_apply] at h2
    have h3 := h2.sub (hasDerivAt_coeff_prod Finset.univ (locusRoots p) (locusRoots w) (k + 2))
    have h4 : ∀ (r : ℂ) i, locusRoots (p + r • w) i = locusRoots p i + r * locusRoots w i :=
      fun r i => by
        rcases i with i | i <;> simp [locusRoots, locusMean_add_smul] <;> ring
    simp only [adjointQuotient_apply, ← h4] at h3
    exact h3.congr_deriv (by ring)

/-- The polarised determinant of a multiple. -/
theorem mixedDet_of_eq_mul {P Q : Matrix (Fin 2) (Fin 2) ℂ[X]} {f : ℂ[X]}
    (h : ∀ a b, P a b = f * Q a b) (T : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    mixedDet P T = f * mixedDet Q T := by
  simp only [mixedDet, h]
  ring

/-- **The equation is a submersion along the loci with distinct simple eigenvalues.** -/
theorem surjective_fderiv_locusEquation (hn : 1 ≤ n) {p : ℂ × (Fin (2 * n) → ℂ)}
    (hp : Function.Injective p.2) {y : Slice (n + 1)} (hy : locusEquation n (p, y) = 0) :
    Function.Surjective (fderiv ℂ (fun y => locusEquation n (p, y)) y) := by
  have h1 : ∀ v, fderiv ℂ (fun y => locusEquation n (p, y)) y v =
      fderiv ℂ (locusEquation n) (p, y) (0, v) := fun v => by
    have h := (((contDiff_locusEquation n).differentiable (by simp) (p, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right p y)).fderiv
    exact congrArg (· v) h
  obtain ⟨Q, hQ, hPQ, hdet⟩ := (mem_doubleLocus_iff _ _ _).1
    ((mem_doubleLocus_iff_locusEquation p y).2 hy)
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 - locusMean p := ⟨_, rfl⟩
  rw [← hd] at hPQ
  rintro ⟨A, c⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B = Matrix.of fun a b => -A (a, b) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ[X], g = ∑ k : Fin (2 * n - 1), monomial (k.val + 2) (c k) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (mixedDet Q (B.map C)).eval d := ⟨_, rfl⟩
  have hm : ((X - C d) ^ 2).Monic := (monic_X_sub_C d).pow 2
  have hd2 : ((X - C d) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  have hg1 : g.natDegree ≤ 2 * n := hg ▸ natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_monomial_le _).trans (by omega)
  have hq : (C β - (X - C d) * (g /ₘ (X - C d) ^ 2)).natDegree ≤ 2 * n - 1 :=
    (natDegree_sub_le_of_le (natDegree_C β).le (natDegree_mul_le_of_le (natDegree_X_sub_C d).le
      (natDegree_divByMonic g hm).le)).trans (by rw [hd2, max_le_iff]; omega)
  obtain ⟨v, hv, hv'⟩ := hQ.exists_tail (exists_eval_ne_zero hdet fun i j hij =>
    hp (by simpa using hij)) (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega)))
      (q := C β - (X - C d) * (g /ₘ (X - C d) ^ 2)) (A := B) (d := d) (by simp [hβ])
  refine ⟨v, ?_⟩
  have h2 : locusMean (0 : ℂ × (Fin (2 * n) → ℂ)) = 0 := by simp [locusMean]
  rw [h1, fderiv_locusEquation_apply, ← hd]
  refine Prod.ext (funext fun a => ?_) (funext fun k => ?_)
  · simp [h2, hv, hB]
  · have h3 : ∀ i, locusRoots (0 : ℂ × (Fin (2 * n) → ℂ)) i = 0 := fun i => by
      rcases i with i | i <;> simp [locusRoots, h2]
    have h4 : -((X - C d) * mixedDet Q (tail v)) = g - g %ₘ (X - C d) ^ 2 - (X - C d) * C β := by
      rw [hv', modByMonic_eq_sub_mul_div]
      ring
    have h5 : (g %ₘ (X - C d) ^ 2).coeff (k + 2) = 0 := coeff_eq_zero_of_degree_lt <|
      (degree_modByMonic_lt g hm).trans_le (by
        rw [degree_eq_natDegree hm.ne_zero, hd2]
        exact Nat.cast_le.2 (by omega))
    have h6 : ((X - C d) * C β).coeff (k + 2) = 0 := by
      rw [coeff_mul_C, coeff_sub, coeff_X, coeff_C, if_neg (by omega), if_neg (by omega), sub_zero,
        zero_mul]
    simp only [h3, C_0, zero_mul, Finset.sum_const_zero, coeff_zero, add_zero]
    rw [← coeff_neg, mixedDet_of_eq_mul hPQ, h4, coeff_sub, coeff_sub, h5, h6, sub_zero, sub_zero,
      hg, finsetSum_coeff, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), coeff_monomial,
      if_pos rfl]
    rw [coeff_monomial, if_neg fun h => hj (Fin.ext (by omega))]

/-- The norm of the mean. -/
theorem norm_locusMean_le (p : ℂ × (Fin (2 * n) → ℂ)) : ‖locusMean p‖ ≤ ‖p‖ := by
  have h : ‖∑ k, p.2 k‖ ≤ 2 * n * ‖p‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      (norm_le_pi_norm p.2 k).trans (norm_snd_le p)).trans ?_)
    simp
  have h1 : ‖(2 * n + 2 : ℂ)‖ = 2 * n + 2 := by exact_mod_cast Complex.norm_natCast (2 * n + 2)
  rw [locusMean, norm_div, h1, div_le_iff₀' (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith [norm_fst_le p]

/-- The norms of the normalised eigenvalues. -/
theorem norm_locusRoots_le (p : ℂ × (Fin (2 * n) → ℂ)) (i : Fin 2 ⊕ Fin (2 * n)) :
    ‖locusRoots p i‖ ≤ 2 * ‖p‖ := by
  rw [two_mul]
  rcases i with i | i
  · exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le p) (norm_locusMean_le p))
  · exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm p.2 i).trans (norm_snd_le p))
      (norm_locusMean_le p))

/-- The derivative of the product of the linear factors. -/
theorem sum_prod_erase_locusRoots (p w : ℂ × (Fin (2 * n) → ℂ)) :
    ∑ i, C (locusRoots w i) * ∏ j ∈ Finset.univ.erase i, (X - C (locusRoots p j)) =
      (X - C (p.1 - locusMean p)) * (2 * C (w.1 - locusMean w) *
        ∏ k, (X - C (p.2 k - locusMean p)) + (X - C (p.1 - locusMean p)) *
          ∑ k, C (w.2 k - locusMean w) *
            ∏ j ∈ Finset.univ.erase k, (X - C (p.2 j - locusMean p))) := by
  have h1 : ∀ i, (X - C (locusRoots p i)) *
      ∏ j ∈ Finset.univ.erase i, (X - C (locusRoots p j)) = (X - C (p.1 - locusMean p)) ^ 2 *
        ∏ k, (X - C (p.2 k - locusMean p)) := fun i => by
    rw [← prod_locusRoots]
    exact Finset.mul_prod_erase _ (fun j => X - C (locusRoots p j)) (Finset.mem_univ i)
  have h2 : ∀ a, ∏ j ∈ Finset.univ.erase (Sum.inl a), (X - C (locusRoots p j)) =
      (X - C (p.1 - locusMean p)) * ∏ k, (X - C (p.2 k - locusMean p)) := fun a =>
    mul_left_cancel₀ (X_sub_C_ne_zero (p.1 - locusMean p))
      ((h1 (Sum.inl a)).trans (by ring))
  have h3 : ∀ k, ∏ j ∈ Finset.univ.erase (Sum.inr k), (X - C (locusRoots p j)) =
      (X - C (p.1 - locusMean p)) ^ 2 *
        ∏ j ∈ Finset.univ.erase k, (X - C (p.2 j - locusMean p)) := fun k => by
    refine mul_left_cancel₀ (X_sub_C_ne_zero (p.2 k - locusMean p)) ((h1 (Sum.inr k)).trans ?_)
    rw [← Finset.mul_prod_erase _ (fun j => X - C (p.2 j - locusMean p)) (Finset.mem_univ k)]
    ring
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, h2, h2, Finset.sum_congr rfl fun k _ =>
    congrArg (C (locusRoots w (Sum.inr k)) * ·) (h3 k), mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun k _ => ?_)
  · simp only [locusRoots, Sum.elim_inl]
    ring
  · simp only [locusRoots, Sum.elim_inr]
    ring

/-- **The motions of the eigenvalues lift with linear growth.** -/
theorem exists_lift_locusEquation (hn : 1 ≤ n) (R : ℝ) :
    ∃ K : ℝ, ∀ p : ℂ × (Fin (2 * n) → ℂ), ‖p‖ ≤ R → ∀ y, locusEquation n (p, y) = 0 → ∀ w, ∃ v,
      fderiv ℂ (locusEquation n) (p, y) (w, v) = 0 ∧ ‖v‖ ≤ K * (1 + ‖y‖) * ‖w‖ := by
  obtain ⟨S, hS⟩ : ∃ S, S = max 1 (2 * R) := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (n + 1 : ℕ) * S ^ (n + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  refine ⟨(n + 1 : ℕ) * 4 * (2 * A + (1 + S) * (2 * n * (2 * (n * S ^ n * (2 * A))))),
    fun p hp y hy w => ?_⟩
  obtain ⟨Q, hQ, hPQ, hdet⟩ := (mem_doubleLocus_iff _ _ _).1
    ((mem_doubleLocus_iff_locusEquation p y).2 hy)
  have hpS : ∀ i, ‖locusRoots p i‖ ≤ S := fun i =>
    (norm_locusRoots_le p i).trans (hS ▸ le_max_of_le_right (by linarith))
  have hM : ∀ a b i, ‖(Q a b).coeff i‖ ≤ A * (1 + ‖y‖) := fun a b i => by
    have h := norm_coeff_divByMonic_le (natDegree_blockPolynomial_le y a b) hS1
      (hpS (Sum.inl 0)) (norm_coeff_blockPolynomial_le y a b) i
    rwa [hPQ, locusRoots, Sum.elim_inl, mul_divByMonic_cancel_left _ (monic_X_sub_C _), ← hA] at h
  obtain ⟨T, h1, h2, h3, h4⟩ := hQ.exists_lift hn hdet hS1 (fun k => hpS (Sum.inr k)) hM
    fun k => w.2 k - locusMean w
  have h5 : ∀ (d e : ℂ) (q t : ℂ[X]) k, (C e * q + (X - C d) * t).coeff (k + 1) =
      e * q.coeff (k + 1) + (t.coeff k - d * t.coeff (k + 1)) := fun d e q t k => by
    rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  have hT : ∀ a b k, n ≤ k → (T a b).coeff k = 0 := fun a b k hk =>
    (degree_lt_iff_coeff_zero _ _).1 (h1 a b) k hk
  obtain ⟨v, hv⟩ := exists_tail_eq (n := n + 1) (T := Matrix.of fun a b =>
      C (w.1 - locusMean w) * Q a b + (X - C (p.1 - locusMean p)) * T a b) (fun a b => by
    refine (degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Matrix.of_apply, Nat.succ_eq_add_one, h5, coeff_eq_zero_of_natDegree_lt
        ((hQ.natDegree_le a b).trans_lt (by omega)), hT a b k (by omega), hT a b (k + 1) (by omega)]
    ring) (by
    have h6 := sum_locusRoots w
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at h6
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h2 ⊢
    rw [Matrix.of_apply, Matrix.of_apply, h5, h5, hQ.coeff_eq, hQ.coeff_eq, hT 0 0 (m + 1) le_rfl,
      hT 1 1 (m + 1) le_rfl]
    simp only [if_true, mul_one, mul_zero, sub_zero]
    rw [add_add_add_comm, h2]
    exact h6)
  refine ⟨v, ?_, ?_⟩
  · rw [fderiv_locusEquation_apply, hv]
    refine Prod.ext (funext fun a => ?_) (funext fun k => ?_)
    · simp [hPQ]
      ring
    · have h6 : mixedDet Q (Matrix.of fun a b => C (w.1 - locusMean w) * Q a b +
          (X - C (p.1 - locusMean p)) * T a b) = 2 * C (w.1 - locusMean w) * Q.det +
            (X - C (p.1 - locusMean p)) * mixedDet Q T := by
        simp only [mixedDet, Matrix.of_apply, Matrix.det_fin_two]
        ring
      simp only
      rw [sum_prod_erase_locusRoots, mixedDet_of_eq_mul hPQ, h6, hdet, h3, neg_add_cancel]
      rfl
  · have hw : ‖fun k => w.2 k - locusMean w‖ ≤ 2 * ‖w‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => norm_locusRoots_le w (Sum.inr k)
    have hT' : ∀ a b i, ‖(T a b).coeff i‖ ≤
        2 * n * (2 * ‖w‖ * (n * S ^ n * (2 * (A * (1 + ‖y‖))))) := fun a b i =>
      (h4 a b i).trans (by gcongr)
    have h6 : ∀ (d e : ℂ) (q t : ℂ[X]) i, ‖(C e * q + (X - C d) * t).coeff i‖ ≤
        ‖e‖ * ‖q.coeff i‖ + (‖(X * t).coeff i‖ + ‖d‖ * ‖t.coeff i‖) := fun d e q t i => by
      rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, ← norm_mul, ← norm_mul]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    refine (norm_le_of_coeff_tail (M := 2 * ‖w‖ * (A * (1 + ‖y‖)) + (1 + S) *
      (2 * n * (2 * ‖w‖ * (n * S ^ n * (2 * (A * (1 + ‖y‖))))))) fun a b i => ?_).trans
        (le_of_eq (by ring))
    rw [hv, Matrix.of_apply, add_mul, one_mul]
    refine (h6 _ _ _ _ i).trans (add_le_add ?_ (add_le_add ?_ ?_))
    · exact mul_le_mul (norm_locusRoots_le w (Sum.inl 0)) (hM a b i) (norm_nonneg _) (by positivity)
    · rcases i with _ | i
      · rw [mul_coeff_zero, coeff_X_zero, zero_mul, norm_zero]
        positivity
      · rw [coeff_X_mul]
        exact hT' a b i
    · exact mul_le_mul (hpS (Sum.inl 0)) (hT' a b i) (norm_nonneg _) (by positivity)

end FurtherProofs.SeidelSmith
