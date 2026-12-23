import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Isotropic pairs of vectors in a split orthogonal sum

A pair of vectors of `ℂ^ι ⊕ ℂ^ι`, orthogonal to themselves and to each other for the sum of the
squares, is a limit of such pairs whose parts in the first summand span a nondegenerate plane: it
is the start of a line of isotropic pairs that reaches one of them.  So a polynomial that
vanishes on the pairs of the second kind vanishes on all isotropic pairs.

For `ι` with four elements these are the points of the zero fibre of the moment map that glues
two copies of `ℂ² ⊗ ℂ² ⊗ ℂ²`, and the second kind are those where this moment map is semisimple
and nonzero on each copy.

## Main statements

* `GarsideBaxter.MooreTachikawa.eval_eq_zero_of_isIsotropicPair`: the density.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa

variable {ι : Type*} [Fintype ι]

/-- The products of the vectors of two pairs. -/
def pairing (z w : Fin 2 → ι ⊕ ι → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q => ∑ s, z p s * w q s

/-- The products of the parts of a pair in the first summand. -/
def leftGram (z : Fin 2 → ι ⊕ ι → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q => ∑ i, z p (.inl i) * z q (.inl i)

/-- A pair of vectors is isotropic when all three of its products vanish. -/
def IsIsotropicPair (z : Fin 2 → ι ⊕ ι → ℂ) : Prop :=
  pairing z z = 0

/-- Exchanging two pairs transposes their products. -/
theorem pairing_transpose (z w : Fin 2 → ι ⊕ ι → ℂ) : (pairing z w)ᵀ = pairing w z := by
  ext p q
  simp [pairing, mul_comm]

/-- Linear combinations of the vectors of the second pair. -/
theorem pairing_mix (z w : Fin 2 → ι ⊕ ι → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pairing z (fun q s => ∑ r, M q r * w r s) = pairing z w * Mᵀ := by
  ext p q
  simp only [pairing, mul_apply, transpose_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- Linear combinations of the vectors act on the products of the first parts. -/
theorem leftGram_mix (w : Fin 2 → ι ⊕ ι → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    leftGram (fun q s => ∑ r, M q r * w r s) = M * leftGram w * Mᵀ := by
  ext p q
  simp only [leftGram, mul_apply, transpose_apply, of_apply, Finset.mul_sum, Finset.sum_mul,
    Fin.sum_univ_two, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Two isotropic pairs with antisymmetric products span isotropic pairs. -/
theorem isIsotropicPair_add {z w : Fin 2 → ι ⊕ ι → ℂ} (hz : IsIsotropicPair z)
    (hw : IsIsotropicPair w) (h : pairing z w + pairing w z = 0) (a b : ℂ) :
    IsIsotropicPair fun p s => a * z p s + b * w p s := by
  have e : pairing (fun p s => a * z p s + b * w p s) (fun p s => a * z p s + b * w p s) =
      (a * a) • pairing z z + (a * b) • (pairing z w + pairing w z) +
        (b * b) • pairing w w := by
    ext p q
    simp only [pairing, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [IsIsotropicPair, e, hz, hw, h, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Along a line a polynomial is a polynomial of the parameter. -/
theorem exists_polynomial_line {σ : Type*} (f : MvPolynomial σ ℂ) (x y : σ → ℂ) :
    ∃ g : Polynomial ℂ, ∀ s, g.eval s = MvPolynomial.eval (fun i => x i + s * y i) f := by
  refine ⟨MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) f,
    fun s => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X]

/-- A polynomial that vanishes on a line, except possibly at the zeros of a polynomial that is
not zero on it, vanishes at the start of the line. -/
theorem eval_eq_zero_of_line {σ : Type*} (f : MvPolynomial σ ℂ) {x y : σ → ℂ}
    {d : Polynomial ℂ} (hd : d ≠ 0)
    (h : ∀ s, d.eval s ≠ 0 → MvPolynomial.eval (fun i => x i + s * y i) f = 0) :
    MvPolynomial.eval x f = 0 := by
  obtain ⟨g, hg⟩ := exists_polynomial_line f x y
  have hgd : g * d = 0 := Polynomial.funext fun s => by
    rw [Polynomial.eval_mul, Polynomial.eval_zero, mul_eq_zero, hg]
    exact or_iff_not_imp_right.2 (h s)
  have := hg 0
  simpa [(mul_eq_zero.1 hgd).resolve_right hd] using this.symm

variable [DecidableEq ι]

/-- A vector `(e_k + c e'_l)` of the two summands. -/
def axisVector (k l : ι) (c : ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim (Pi.single k 1) (Pi.single l c)

/-- The product of a vector with an axis vector. -/
theorem sum_mul_axisVector (x : ι ⊕ ι → ℂ) (k l : ι) (c : ℂ) :
    ∑ s, x s * axisVector k l c s = x (.inl k) + c * x (.inr l) := by
  simp [axisVector, Fintype.sum_sum_type, Pi.single_apply, Finset.sum_ite_eq', mul_comm]

/-- A pair of independent vectors is opposite to an isotropic pair of the second kind. -/
theorem exists_opposite [Nontrivial ι] {z : Fin 2 → ι ⊕ ι → ℂ}
    (h : ∃ s t, z 0 s * z 1 t - z 0 t * z 1 s ≠ 0) :
    ∃ w, IsIsotropicPair w ∧ (leftGram w).det ≠ 0 ∧ (pairing z w).det ≠ 0 := by
  by_contra! hno
  have key : ∀ k m l n : ι, k ≠ m → l ≠ n → ∀ c d : ℂ, c * c = -1 → d * d = -1 →
      (z 0 (.inl k) + c * z 0 (.inr l)) * (z 1 (.inl m) + d * z 1 (.inr n)) -
        (z 0 (.inl m) + d * z 0 (.inr n)) * (z 1 (.inl k) + c * z 1 (.inr l)) = 0 := by
    intro k m l n hkm hln c d hc hd
    have hiso : IsIsotropicPair ![axisVector k l c, axisVector m n d] := by
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [pairing, axisVector, Pi.single_apply, hkm, hkm.symm, hln, hln.symm, hc, hd]
    have hgram : (leftGram ![axisVector k l c, axisVector m n d]).det ≠ 0 := by
      simp [leftGram, det_fin_two, axisVector, Pi.single_apply, hkm, hkm.symm]
    have := hno _ hiso hgram
    simpa only [pairing, of_apply, det_fin_two, sum_mul_axisVector, cons_val_zero, cons_val_one]
      using this
  obtain ⟨s, t, hst⟩ := h
  have signs : ∀ k m l n : ι, k ≠ m → l ≠ n →
      z 0 (.inl k) * z 1 (.inl m) - z 0 (.inl m) * z 1 (.inl k) = 0 ∧
      z 0 (.inl k) * z 1 (.inr n) - z 0 (.inr n) * z 1 (.inl k) = 0 ∧
      z 0 (.inr l) * z 1 (.inr n) - z 0 (.inr n) * z 1 (.inr l) = 0 := by
    intro k m l n hkm hln
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hI' : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg]; exact hI
    have e₁ := key k m l n hkm hln _ _ hI hI
    have e₂ := key k m l n hkm hln _ _ hI hI'
    have e₃ := key k m l n hkm hln _ _ hI' hI
    have e₄ := key k m l n hkm hln _ _ hI' hI'
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (e₁ + e₂ + e₃ + e₄) / 4
    · linear_combination (-Complex.I / 4) * (e₁ - e₂ + e₃ - e₄) +
        (z 0 (.inl k) * z 1 (.inr n) - z 0 (.inr n) * z 1 (.inl k)) * hI
    · linear_combination (-1 / 4 : ℂ) * (e₁ - e₂ - e₃ + e₄) +
        (z 0 (.inr l) * z 1 (.inr n) - z 0 (.inr n) * z 1 (.inr l)) * hI
  have zero : ∀ a b, z 0 a * z 1 b - z 0 b * z 1 a = 0 := by
    rintro (a | a) (b | b)
    · rcases eq_or_ne a b with rfl | hab
      · ring
      · exact (signs a b a b hab hab).1
    · obtain ⟨m, hm⟩ := exists_ne a
      obtain ⟨l, hl⟩ := exists_ne b
      exact (signs a m l b hm.symm hl).2.1
    · obtain ⟨m, hm⟩ := exists_ne b
      obtain ⟨l, hl⟩ := exists_ne a
      linear_combination -(signs b m l a hm.symm hl).2.1
    · rcases eq_or_ne a b with rfl | hab
      · ring
      · exact (signs a b a b hab hab).2.2
  exact hst (zero s t)

/-- A polynomial that vanishes on the pairs of the second kind vanishes on isotropic pairs of
independent vectors. -/
theorem eval_eq_zero_of_independent [Nontrivial ι] (f : MvPolynomial (Fin 2 × (ι ⊕ ι)) ℂ)
    (hf : ∀ z, IsIsotropicPair z → (leftGram z).det ≠ 0 →
      MvPolynomial.eval (fun a => z a.1 a.2) f = 0)
    {z : Fin 2 → ι ⊕ ι → ℂ} (hz : IsIsotropicPair z)
    (h : ∃ s t, z 0 s * z 1 t - z 0 t * z 1 s ≠ 0) :
    MvPolynomial.eval (fun a => z a.1 a.2) f = 0 := by
  obtain ⟨w, hw, hgw, hzw⟩ : ∃ w, IsIsotropicPair w ∧ (leftGram w).det ≠ 0 ∧
      pairing z w = !![0, 1; -1, 0] := by
    obtain ⟨w₀, hw₀, hg, hP⟩ := exists_opposite h
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
        M = ((pairing z w₀)⁻¹ * !![0, 1; -1, 0])ᵀ := ⟨_, rfl⟩
    refine ⟨fun q s => ∑ r, M q r * w₀ r s, ?_, ?_, ?_⟩
    · rw [IsIsotropicPair, pairing_mix, ← pairing_transpose, pairing_mix, hw₀]
      simp
    · have hdet : M.det ≠ 0 := by
        rw [hM, det_transpose, det_mul, det_nonsing_inv, det_fin_two_of]
        simp [hP]
      rw [leftGram_mix, det_mul, det_mul, det_transpose]
      exact mul_ne_zero (mul_ne_zero hdet hg) hdet
    · rw [pairing_mix, hM, transpose_transpose, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP), Matrix.one_mul]
  have hwz : pairing w z = !![0, -1; 1, 0] := by
    rw [← pairing_transpose, hzw]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  -- the segment from `z` to `w`, its end being of the second kind
  obtain ⟨d, hd⟩ : ∃ d : Polynomial ℂ,
      ∀ s, d.eval s = (leftGram fun p t => z p t + s * (w p t - z p t)).det := by
    refine ⟨(Matrix.of fun p q => ∑ i, (Polynomial.C (z p (.inl i)) + Polynomial.X *
        Polynomial.C (w p (.inl i) - z p (.inl i))) * (Polynomial.C (z q (.inl i)) +
        Polynomial.X * Polynomial.C (w q (.inl i) - z q (.inl i)))).det, fun s => ?_⟩
    simp [det_fin_two, leftGram, Polynomial.eval_finsetSum]
  have hd0 : d ≠ 0 := fun e => hgw <| by simpa [e] using (hd 1).symm
  refine eval_eq_zero_of_line f (y := fun a => w a.1 a.2 - z a.1 a.2) hd0 fun s hs => ?_
  refine hf (fun p t => z p t + s * (w p t - z p t)) ?_ (hd s ▸ hs)
  have e : (fun p t => z p t + s * (w p t - z p t)) =
      fun p t => (1 - s) * z p t + s * w p t := by
    funext p t
    ring
  rw [e]
  refine isIsotropicPair_add hz hw ?_ _ _
  rw [hzw, hwz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every vector is orthogonal to an isotropic one, off its line when the vector is nonzero. -/
theorem exists_isotropic_orthogonal [Nontrivial ι] (u : ι ⊕ ι → ℂ) :
    ∃ w : ι ⊕ ι → ℂ, ∑ s, w s * w s = 0 ∧ ∑ s, u s * w s = 0 ∧
      (u ≠ 0 → ∃ s t, u s * w t - u t * w s ≠ 0) := by
  obtain ⟨k, m, hkm⟩ := exists_pair_ne ι
  set c : ι → ℂ := fun i => u (.inl i) + Complex.I * u (.inr i) with hc
  have hiso : ∀ a : ι → ℂ, ∑ s, Sum.elim a (fun i => Complex.I * a i) s *
      Sum.elim a (fun i => Complex.I * a i) s = 0 := fun a => by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by linear_combination a i * a i * Complex.I_mul_I
  have horth : ∀ a : ι → ℂ, ∑ s, u s * Sum.elim a (fun i => Complex.I * a i) s =
      ∑ i, c i * a i := fun a => by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, hc]
    exact Finset.sum_congr rfl fun i _ => by ring
  by_cases hc0 : c = 0
  · by_cases hu : u = 0
    · exact ⟨0, by simp, by simp, fun h => absurd hu h⟩
    obtain ⟨i, hi⟩ : ∃ i, u (.inl i) ≠ 0 := by
      by_contra! h
      refine hu (funext fun s => ?_)
      rcases s with i | i
      · exact h i
      · simpa [hc, h i] using congrFun hc0 i
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨Sum.elim (Pi.single j 1) fun l => Complex.I * Pi.single (M := fun _ => ℂ) j 1 l,
      hiso _, by simp [horth, hc0], fun _ => ⟨.inl i, .inl j, ?_⟩⟩
    simp [hi, hj.symm]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hc0
    obtain ⟨j, hj⟩ := exists_ne i
    set a : ι → ℂ := Pi.single i (c j) - Pi.single j (c i) with ha
    have haj : a j = -c i := by simp [ha, hj]
    have hai : a i = c j := by simp [ha, hj.symm]
    refine ⟨Sum.elim a fun l => Complex.I * a l, hiso _, ?_, fun _ => ?_⟩
    · rw [horth]
      simp [ha, Pi.single_apply, mul_comm]
      simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_comm]
    · by_contra! h
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at h
      have h₁ := h.1 j |>.2 j
      have hcj : c j = 0 := by
        have e : Complex.I * (a j * c j) =
            u (.inl j) * (Complex.I * a j) - u (.inr j) * a j := by
          simp only [hc]
          linear_combination (a j * u (.inr j)) * Complex.I_mul_I
        rw [h₁, haj] at e
        simpa [Complex.I_ne_zero, show c i ≠ 0 from hi] using e
      have hl := h.1 i |>.1 j
      have hr := h.2 i |>.2 j
      simp only [hai, hcj, haj, mul_zero, sub_zero, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero,
        show c i ≠ 0 from hi, or_false] at hl hr
      exact hi (by simp [hc, hl, hr])

/-- A line of isotropic pairs leads from a pair of dependent vectors to independent ones. -/
theorem exists_independent_line [Nontrivial ι] {z : Fin 2 → ι ⊕ ι → ℂ} (hz : IsIsotropicPair z)
    (h : ∀ s t, z 0 s * z 1 t - z 0 t * z 1 s = 0) :
    ∃ v : Fin 2 → ι ⊕ ι → ℂ, (∀ c : ℂ, IsIsotropicPair fun p t => z p t + c * v p t) ∧
      ∀ c : ℂ, c ≠ 0 → ∃ a b, (z 0 a + c * v 0 a) * (z 1 b + c * v 1 b) -
        (z 0 b + c * v 0 b) * (z 1 a + c * v 1 a) ≠ 0 := by
  by_cases hz0 : z = 0
  · obtain ⟨k, m, hkm⟩ := exists_pair_ne ι
    refine ⟨![axisVector k k Complex.I, axisVector m m Complex.I], fun c => ?_,
      fun c hc => ⟨.inl k, .inl m, ?_⟩⟩
    · ext p q
      fin_cases p <;> fin_cases q <;>
        simp [hz0, pairing, axisVector, Pi.single_apply, hkm, hkm.symm, mul_mul_mul_comm]
    · simp [hz0, axisVector, hkm, hkm.symm, hc]
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hz0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hp₀
  obtain ⟨w, hw, huw, hind⟩ := exists_isotropic_orthogonal (z p₀)
  obtain ⟨x, y, hxy⟩ := hind hp₀
  obtain ⟨l, hl⟩ : ∃ l : Fin 2 → ℂ, ∀ p t, z p t = l p * z p₀ t := by
    refine ⟨fun p => z p a / z p₀ a, fun p t => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨p₀, rfl⟩ with rfl | rfl <;>
      first | linear_combination h t a | linear_combination h a t | ring
  obtain ⟨m, hm⟩ : ∃ m : Fin 2 → ℂ, l 0 * m 1 - l 1 * m 0 ≠ 0 := by
    by_contra! e
    have h₀ : l 0 = 0 := by simpa using e ![0, 1]
    have h₁ : l 1 = 0 := by simpa using e ![1, 0]
    refine hp₀ (funext fun t => ?_)
    rcases Fin.exists_fin_two.1 ⟨p₀, rfl⟩ with e | e <;> rw [hl p₀ t, e] <;> simp [h₀, h₁]
  refine ⟨fun p t => m p * w t, fun c => ?_, fun c hc => ⟨x, y, ?_⟩⟩
  · have hzw : pairing z (fun p t => m p * w t) = 0 := by
      ext p q
      calc ∑ t, z p t * (m q * w t) = l p * m q * ∑ t, z p₀ t * w t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by rw [hl p t]; ring
        _ = 0 := by rw [huw, mul_zero]
    have hwz : pairing (fun p t => m p * w t) z = 0 := by
      rw [← pairing_transpose, hzw, transpose_zero]
    have hiso : IsIsotropicPair fun p t => m p * w t := by
      ext p q
      calc ∑ t, m p * w t * (m q * w t) = m p * m q * ∑ t, w t * w t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [hw, mul_zero]
    simpa using isIsotropicPair_add hz hiso (by rw [hzw, hwz, add_zero]) 1 c
  · have e : (z 0 x + c * (m 0 * w x)) * (z 1 y + c * (m 1 * w y)) -
        (z 0 y + c * (m 0 * w y)) * (z 1 x + c * (m 1 * w x)) =
        c * (l 0 * m 1 - l 1 * m 0) * (z p₀ x * w y - z p₀ y * w x) := by
      rw [hl 0 x, hl 0 y, hl 1 x, hl 1 y]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero hc hm) hxy

/-- **Density.** A polynomial that vanishes on the isotropic pairs of the second kind vanishes on
every isotropic pair. -/
theorem eval_eq_zero_of_isIsotropicPair [Nontrivial ι] (f : MvPolynomial (Fin 2 × (ι ⊕ ι)) ℂ)
    (hf : ∀ z, IsIsotropicPair z → (leftGram z).det ≠ 0 →
      MvPolynomial.eval (fun a => z a.1 a.2) f = 0)
    {z : Fin 2 → ι ⊕ ι → ℂ} (hz : IsIsotropicPair z) :
    MvPolynomial.eval (fun a => z a.1 a.2) f = 0 := by
  by_cases h : ∃ s t, z 0 s * z 1 t - z 0 t * z 1 s ≠ 0
  · exact eval_eq_zero_of_independent f hf hz h
  push Not at h
  obtain ⟨v, hv, hd⟩ := exists_independent_line hz h
  refine eval_eq_zero_of_line (x := fun a => z a.1 a.2) (y := fun a => v a.1 a.2)
    (d := Polynomial.X) f Polynomial.X_ne_zero fun s hs => ?_
  rw [Polynomial.eval_X] at hs
  exact eval_eq_zero_of_independent (z := fun p t => z p t + s * v p t) f hf (hv s) (hd s hs)

end GarsideBaxter.MooreTachikawa
