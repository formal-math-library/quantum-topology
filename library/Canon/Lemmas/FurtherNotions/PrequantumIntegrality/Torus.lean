/-
Diagonal elements of the Lie algebra of SU(n).
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.JonesRep.UnitaryExp
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistFamily

/-!
# Diagonal elements of the Lie algebra of `SU(n)`

## Main definition

* `FurtherNotions.PrequantumIntegrality.torusVec`: the diagonal element with given entries.

## Main results

* `FurtherNotions.PrequantumIntegrality.exists_suAd_torusVec`: permutations of the entries.
* `FurtherNotions.PrequantumIntegrality.exists_eq_torusVec`: centralisers of regular elements.
-/

open FurtherTheory.Faithful FlatConnection Matrix
open scoped Real

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

variable {n : ℕ} [NeZero n]

/-- The diagonal element of the Lie algebra of `SU(n)` with the entries `2πi x j`, up to a scalar
that makes the trace zero. -/
def torusVec : (Fin n → ℝ) →ₗ[ℝ] suAlgebra n where
  toFun x := ⟨diagonal fun j => (2 * π * (x j - (∑ k, x k) / n) : ℝ) * Complex.I, by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext j
    simp, by
    have h : ∑ j, (x j - (∑ k, x k) / n) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (NeZero.ne (n : ℝ)), sub_self]
    rw [trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, h]
    simp⟩
  map_add' x y := Subtype.ext (by
    refine Eq.trans (congrArg diagonal (funext fun j => ?_)) (diagonal_add _ _).symm
    simp [Finset.sum_add_distrib]
    ring)
  map_smul' r x := Subtype.ext (by
    refine Eq.trans (congrArg diagonal (funext fun j => ?_)) (diagonal_smul r _)
    simp [← Finset.mul_sum]
    ring)

/-- The matrix of a diagonal element. -/
theorem coe_torusVec (x : Fin n → ℝ) : (torusVec x).1 = diagonal fun j =>
    ((2 * π * (x j - (∑ k, x k) / n) : ℝ) * Complex.I) := rfl

/-- Diagonal elements commute. -/
theorem commute_torusVec (x y : Fin n → ℝ) : Commute (torusVec x).1 (torusVec y).1 :=
  commute_diagonal _ _

/-- The exponential of a diagonal element. -/
theorem coe_suExp_torusVec (x : Fin n → ℝ) : (suExp (torusVec x)).1 = diagonal fun j =>
    Complex.exp ((2 * π * (x j - (∑ k, x k) / n) : ℝ) * Complex.I) :=
  JonesRep.exp_diagonal_complex _

/-- The invariant form of two diagonal elements. -/
theorem suForm_torusVec (x y : Fin n → ℝ) : suForm n (torusVec x) (torusVec y) =
    4 * π ^ 2 * (∑ j, x j * y j - (∑ j, x j) * (∑ j, y j) / n) := by
  have h : ∀ j, (2 * π * (x j - (∑ k, x k) / n) : ℝ) * Complex.I *
      ((2 * π * (y j - (∑ k, y k) / n) : ℝ) * Complex.I) =
      ((-(4 * π ^ 2) * ((x j - (∑ k, x k) / n) * (y j - (∑ k, y k) / n)) : ℝ) : ℂ) := fun j => by
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    push_cast
    ring
  rw [suForm_apply, coe_torusVec, coe_torusVec, diagonal_mul_diagonal, trace_diagonal]
  simp only [h]
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum, neg_mul, neg_neg]
  congr 1
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [NeZero.ne (n : ℝ)]
  ring

/-- The exponential of a diagonal element fixes the diagonal elements. -/
theorem suAd_torusVec (x y : Fin n → ℝ) :
    suAd n (suExp (torusVec x)) (torusVec y) = torusVec y := by
  refine Subtype.ext ?_
  rw [coe_suAd, coe_suExp, ((commute_torusVec x y).exp_left).eq, mul_assoc, ← coe_suExp,
    su_mul_star, mul_one]

omit [NeZero n] in
/-- Every matrix of `SU(n)` is an exponential. -/
theorem surjective_suExp : Function.Surjective (suExp (n := n)) := fun W => by
  obtain ⟨X, h1, h2, h3⟩ := JonesRep.exists_exp_eq_of_mem_specialUnitaryGroup W.2
  exact ⟨⟨X, h1, h2⟩, Subtype.ext h3.symm⟩

/-- **Permutations of the entries** of the diagonal elements are adjoint actions. -/
theorem exists_suAd_torusVec (σ : Equiv.Perm (Fin n)) :
    ∃ Z : suAlgebra n, ∀ x, suAd n (suExp Z) (torusVec x) = torusVec (x ∘ σ) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((σ.sign : ℤ) : ℂ) (NeZero.pos n)
  have hc1 : ‖c‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg c) (NeZero.ne n)).1 ?_
    rw [← norm_pow, hc]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    simp
  let M : Matrix (Fin n) (Fin n) ℂ := c • σ.permMatrix ℂ
  have hM : ∀ v, M * diagonal v * star M = diagonal (v ∘ σ) := fun v => by
    rw [star_smul, star_eq_conjTranspose, conjTranspose_permMatrix, smul_mul_assoc,
      smul_mul_smul_comm, hcc, one_smul, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix]
    exact submatrix_diagonal_equiv v σ
  have hW : M ∈ specialUnitaryGroup (Fin n) ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · have h := hM 1
      rwa [Matrix.diagonal_one', mul_one] at h
    · rw [det_smul, det_permutation, Fintype.card_fin, hc]
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  obtain ⟨Z, hZ⟩ := surjective_suExp ⟨M, hW⟩
  refine ⟨Z, fun x => Subtype.ext ?_⟩
  rw [hZ, coe_suAd, coe_torusVec, hM, coe_torusVec]
  congr 1
  funext j
  simp [Equiv.sum_comp σ x]

/-- **The centraliser of a regular diagonal matrix** consists of the diagonal elements. -/
theorem exists_eq_torusVec {x : Fin n → ℝ}
    (hx : Function.Injective fun j => Complex.exp ((2 * π * x j : ℝ) * Complex.I)) {B : suAlgebra n}
    (hB : suAd n (suExp (torusVec x)) B = B) : ∃ y, torusVec y = B := by
  have h1 : (suExp (torusVec x)).1 * B.1 = B.1 * (suExp (torusVec x)).1 := by
    conv_rhs => rw [← hB]
    rw [coe_suAd, mul_assoc, su_star_mul, mul_one]
  have h2 : ∀ i j, i ≠ j → B.1 i j = 0 := fun i j hij => by
    have h3 := congrFun (congrFun h1 i) j
    rw [coe_suExp_torusVec, diagonal_mul, mul_diagonal, mul_comm] at h3
    by_contra h0
    have h4 := congrArg (· * Complex.exp ((2 * π * ((∑ k, x k) / n) : ℝ) * Complex.I))
      (mul_left_cancel₀ h0 h3)
    simp only [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add, sub_add_cancel] at h4
    exact hij (hx h4)
  have h3 : ∀ j, B.1 j j = ((B.1 j j).im : ℝ) * Complex.I := fun j => by
    have h4 := congrArg Complex.re (congrFun (congrFun B.2.1 j) j)
    refine Complex.ext ?_ (by simp)
    simp at h4 ⊢
    linarith
  have h4 : ∑ j, (B.1 j j).im = 0 := (Complex.im_sum _ _).symm.trans (congrArg Complex.im B.2.2)
  refine ⟨fun j => (B.1 j j).im / (2 * π), Subtype.ext (Matrix.ext fun i j => ?_)⟩
  rw [coe_torusVec]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq, ← Finset.sum_div, h4, zero_div, zero_div, sub_zero,
      mul_div_cancel₀ _ Real.two_pi_pos.ne', ← h3]
  · rw [diagonal_apply_ne _ hij, h2 i j hij]

end FurtherNotions.PrequantumIntegrality
