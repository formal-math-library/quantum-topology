/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.VerlindeNumber

/-!
# The Verlinde numbers from modular transformations

The fusion matrix `N a` of a label `a` counts the vacua at three points of a sphere, and the entry
at the vacuum of the `g`-th power of `∑ a, N a * N (star a)` those of a closed surface of genus `g`.
If an invertible matrix `S` turns all `N a` into diagonal matrices, this entry is a sum over the
first row of `S` and the first column of its inverse (`Matrix.sum_mul_star_pow_apply`).

Let moreover the square of `S` exchange the labels with their duals, and let `S` and the twists `θ`
satisfy the relation of the modular group, as for the action on the vacua of a torus.  If the Gauss
sum of the twists and of a positive eigenvector `d` of the `N a` has the absolute value of the norm
of `d`, the summands are the squares of the entries of the normalised `d`
(`Matrix.apply_mul_inv_apply_eq_of_twist`).  So for the labels of level `k` the number is the
Verlinde number (`FurtherProofs.LevelVacua.natCast_pow_apply_eq_number`).
-/

open QuantumGroup Verlinde Verlinde.AlcoveComplex

namespace Matrix

section Field

variable {K Λ : Type*} [Field K] [Fintype Λ] [DecidableEq Λ] {N : Λ → Matrix Λ Λ K} {o : Λ}
  {star : Λ → Λ} (hinv : Function.Involutive star) (ho : ∀ a b, N a o b = if b = a then 1 else 0)
  (hstar : ∀ a b, N a b o = if b = star a then 1 else 0) {S : Matrix Λ Λ K} (hdet : IsUnit S.det)
  {l : Λ → Λ → K} (hS : ∀ a, N a * S = S * diagonal (l a))

include hdet hS in
/-- The inverse of a matrix that diagonalises the fusion matrices from the right does so from the
left. -/
theorem inv_mul_of_diagonal (a : Λ) : S⁻¹ * N a = diagonal (l a) * S⁻¹ := by
  rw [← Matrix.mul_one (S⁻¹ * N a), ← mul_nonsing_inv S hdet, Matrix.mul_assoc,
    ← Matrix.mul_assoc (N a), hS, Matrix.mul_assoc S, ← Matrix.mul_assoc, nonsing_inv_mul S hdet,
    Matrix.one_mul]

include ho hS in
/-- A column of a matrix that diagonalises the fusion matrices consists of the eigenvalues, up to a
factor. -/
theorem apply_eq_mul_of_diagonal (a y : Λ) : S a y = l a y * S o y := by
  have h := congrFun (congrFun (hS a) o) y
  rw [Matrix.mul_apply, mul_diagonal] at h
  simpa [ho, mul_comm] using h

include hstar hdet hS in
/-- So does a row of its inverse. -/
theorem inv_apply_eq_mul_of_diagonal (a y : Λ) : S⁻¹ y (star a) = l a y * S⁻¹ y o := by
  have h := congrFun (congrFun (inv_mul_of_diagonal hdet hS a) y) o
  rw [Matrix.mul_apply, diagonal_mul] at h
  simpa [hstar] using h

include hinv ho hstar hdet hS

/-- The entries at the vacuum of a column and of the row of the inverse. -/
theorem sum_mul_apply_mul_inv_apply (y : Λ) :
    (∑ a, l a y * l (star a) y) * (S o y * S⁻¹ y o) = 1 := by
  rw [← one_apply_eq (α := K) y, ← nonsing_inv_mul S hdet, Matrix.mul_apply,
    ← Equiv.sum_comp hinv.toPerm fun a => S⁻¹ y a * S a y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.Involutive.coe_toPerm, inv_apply_eq_mul_of_diagonal hstar hdet hS,
    apply_eq_mul_of_diagonal ho hS (star a)]
  ring

/-- **The number of a closed surface** from a matrix that diagonalises the fusion matrices. -/
theorem sum_mul_star_pow_apply (g : ℕ) :
    ((∑ a, N a * N (star a)) ^ g) o o = ∑ y, (S o y * S⁻¹ y o) ^ (1 - (g : ℤ)) := by
  set h : Λ → K := fun y => ∑ a, l a y * l (star a) y
  have hH : SemiconjBy S (diagonal h) (∑ a, N a * N (star a)) := by
    have h1 : diagonal h = ∑ a, diagonal (l a) * diagonal (l (star a)) := by
      ext x y
      simp only [diagonal_mul_diagonal, sum_apply, diagonal_apply]
      split_ifs
      exacts [rfl, Finset.sum_const_zero.symm]
    rw [SemiconjBy, h1, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.mul_assoc (N a), hS (star a), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS a]
  have hpow : (∑ a, N a * N (star a)) ^ g = S * diagonal (h ^ g) * S⁻¹ := by
    rw [← diagonal_pow, (hH.pow_right g).eq, Matrix.mul_assoc, mul_nonsing_inv S hdet,
      Matrix.mul_one]
  rw [hpow, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : h y * (S o y * S⁻¹ y o) = 1 := sum_mul_apply_mul_inv_apply hinv ho hstar hdet hS y
  rw [mul_diagonal, Pi.pow_apply, eq_inv_of_mul_eq_one_left hy,
    zpow_sub₀ (right_ne_zero_of_mul_eq_one hy), zpow_one, zpow_natCast, inv_pow]
  ring

end Field

variable {Λ : Type*} [Fintype Λ]

/-- An eigenvalue of a matrix with entries `≥ 0` is at most that of a positive eigenvector. -/
theorem norm_le_of_eigenvector {M : Matrix Λ Λ ℕ} {d : Λ → ℝ} (hd : ∀ x, 0 < d x) {r : ℝ}
    (hM : ∀ x, ∑ y, (M x y : ℝ) * d y = r * d x) {v : Λ → ℂ} {c : ℂ} {z : Λ} (hv : v z ≠ 0)
    (h : ∀ x, ∑ y, (M x y : ℂ) * v y = c * v x) : ‖c‖ ≤ r := by
  have : Nonempty Λ := ⟨z⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖v x‖ / d x
  have hq : 0 < ‖v x‖ := (div_pos_iff_of_pos_right (hd x)).1
    ((div_pos (norm_pos_iff.2 hv) (hd z)).trans_le (hx z))
  refine le_of_mul_le_mul_right ?_ hq
  calc ‖c‖ * ‖v x‖ = ‖∑ y, (M x y : ℂ) * v y‖ := by rw [h, norm_mul]
    _ ≤ ∑ y, (M x y : ℝ) * (‖v x‖ / d x * d y) := norm_sum_le_of_le _ fun y _ => by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hd y)).1 (hx y)) (Nat.cast_nonneg _)
    _ = r * ‖v x‖ := by
        simp only [mul_left_comm _ (‖v x‖ / d x), ← Finset.mul_sum, hM]
        rw [mul_left_comm, div_mul_cancel₀ _ (hd x).ne']

variable [DecidableEq Λ] {N : Λ → Matrix Λ Λ ℕ} {o : Λ} {star : Λ → Λ}

/-- **The first row of the modular transformation.**  Let an invertible matrix `S` turn the fusion
matrices into diagonal matrices, let its square exchange the labels with their duals, and let `S`
and the twists `θ` satisfy the relation of the modular group.  If `d` is a positive eigenvector of
the fusion matrices with `d o = 1` and the Gauss sum `∑ θ x * d x ^ 2` has the absolute value
`√(∑ d x ^ 2)`, the entry of `S` at the vacuum and `y` times that of the inverse is
`d y ^ 2 / ∑ d x ^ 2`. -/
theorem apply_mul_inv_apply_eq_of_twist (hinv : Function.Involutive star)
    (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0) {S : Matrix Λ Λ ℂ}
    (hdet : IsUnit S.det) {l : Λ → Λ → ℂ}
    (hS : ∀ a, (N a).map (Nat.cast : ℕ → ℂ) * S = S * diagonal (l a))
    (hSS : ∀ x z, z ≠ star x → (S * S) z x = 0) {θ : Λ → ℂ} (hθ : ∀ x, ‖θ x‖ = 1) {c : ℂ}
    (hST : ∀ x y, θ x * (S * diagonal θ * S) x y * θ y = c * S x y) {d : Λ → ℝ}
    (hd : ∀ x, 0 < d x) (hd1 : d o = 1) (hds : ∀ x, d (star x) = d x)
    (hN : ∀ a x, ∑ y, (N a x y : ℝ) * d y = d a * d x)
    (hG : ‖∑ x, θ x * (d x : ℂ) ^ 2‖ ^ 2 = ∑ x, d x ^ 2) (y : Λ) :
    S o y * S⁻¹ y o = ((d y ^ 2 / ∑ x, d x ^ 2 : ℝ) : ℂ) := by
  set N' : Λ → Matrix Λ Λ ℂ := fun a => (N a).map (Nat.cast : ℕ → ℂ)
  have ho' : ∀ a b, N' a o b = if b = a then 1 else 0 := fun a b => by simp [N', ho]
  have hstar' : ∀ a b, N' a b o = if b = star a then 1 else 0 := fun a b => by simp [N', hstar]
  have hso : star o = o := by
    by_contra h
    have h1 := hstar o o
    rw [ho, if_pos rfl, if_neg (Ne.symm h)] at h1
    exact one_ne_zero h1
  have hC := apply_eq_mul_of_diagonal ho' hS
  have hR : ∀ a y, S⁻¹ y a = l (star a) y * S⁻¹ y o := fun a y => by
    rw [← inv_apply_eq_mul_of_diagonal hstar' hdet hS, hinv]
  have hone := sum_mul_apply_mul_inv_apply hinv ho' hstar' hdet hS
  have hne : ∀ y, S o y ≠ 0 := fun y => left_ne_zero_of_mul
    (right_ne_zero_of_mul (hone y ▸ one_ne_zero))
  -- the square of `S`
  set m : Λ → ℂ := fun a => (S * S) (star a) a
  have hm₁ : ∀ x y, S y x = S⁻¹ y (star x) * m x := fun x y => by
    have h : (S⁻¹ * (S * S)) y x = S y x := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul S hdet, Matrix.one_mul]
    rw [← h, Matrix.mul_apply, Finset.sum_eq_single (star x)]
    · exact fun z _ hz => by rw [hSS x z hz, mul_zero]
    · simp
  have hm₂ : ∀ x y, S (star x) y = m x * S⁻¹ x y := fun x y => by
    have h : (S * S * S⁻¹) (star x) y = S (star x) y := by
      rw [Matrix.mul_assoc, mul_nonsing_inv S hdet, Matrix.mul_one]
    rw [← h, Matrix.mul_apply, Finset.sum_eq_single x]
    · exact fun z _ hz => by
        rw [hSS z _ fun h => hz (hinv.injective h).symm, zero_mul]
    · simp
  have hS₀ : ∀ a, S o a = l (star a) o * S o o := fun a => by
    have h := hm₂ o a
    have h' := hm₂ o o
    rw [hso] at h h'
    rw [h, hR, h']
    ring
  have hl : ∀ a, l a o ≠ 0 := fun a => left_ne_zero_of_mul (b := S o o) (by
    have h := hS₀ (star a)
    rw [hinv] at h
    exact h ▸ hne _)
  have hm₃ : ∀ a, S o a = m a * S⁻¹ a o := fun a => by rw [hS₀, ← hC, hm₂]
  have hm : ∀ a, m a ≠ 0 := fun a => left_ne_zero_of_mul (hm₃ a ▸ hne a)
  have hm₀ : ∀ a, m a * l a o = m o * l (star a) o := fun a => mul_right_cancel₀ (hne o) (by
    rw [mul_assoc, ← hC, hm₁, hso, mul_assoc (m o), ← hS₀, hm₃ a]
    ring)
  have hdual : ∀ a y, l (star a) y * l a o = l (star a) o * l a (star y) := fun a y => by
    have h1 := hm₁ (star y) a
    rw [hinv] at h1
    have h2 : m (star y) * S (star a) y = m a * S a (star y) := by
      rw [h1, hm₂]
      ring
    have h3 := hm₀ (star y)
    have h4 := hS₀ (star y)
    rw [hinv] at h3 h4
    rw [hC, hC a, hS₀ y, h4] at h2
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hm o) (hl y)) (hne o)) ?_
    linear_combination l a o * h2 - l a o * l (star a) y * S o o * h3 +
      l a (star y) * l y o * S o o * hm₀ a
  -- the column of the positive eigenvector
  obtain ⟨p, hp⟩ : ∃ p, ∀ a, l a p = d a := by
    obtain ⟨p, hp⟩ : ∃ p, (S⁻¹ *ᵥ fun x => (d x : ℂ)) p ≠ 0 := by
      by_contra! h
      have h0 : S *ᵥ (S⁻¹ *ᵥ fun x => (d x : ℂ)) = 0 := by rw [funext h]; exact mulVec_zero S
      rw [mulVec_mulVec, mul_nonsing_inv S hdet, one_mulVec] at h0
      exact (hd o).ne' (Complex.ofReal_eq_zero.1 (congrFun h0 o))
    refine ⟨p, fun a => mul_right_cancel₀ hp ?_⟩
    have h : S⁻¹ *ᵥ (N' a *ᵥ fun x => (d x : ℂ)) = (d a : ℂ) • (S⁻¹ *ᵥ fun x => (d x : ℂ)) := by
      rw [← mulVec_smul]
      refine congrArg _ (funext fun x => ?_)
      simpa [N', mulVec, dotProduct] using congrArg (Complex.ofReal) (hN a x)
    rw [mulVec_mulVec, inv_mul_of_diagonal hdet hS, ← mulVec_mulVec] at h
    simpa [mulVec_diagonal] using congrFun h p
  have hle : ∀ a, ‖l a o‖ ≤ ‖l (star a) o‖ := fun a => by
    have h1 := hdual a p
    rw [hp, hds] at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd a).le] at h2
    have h3 : ‖l a (star p)‖ ≤ d a := norm_le_of_eigenvector hd (hN a)
      (v := fun x => S x (star p)) (hne (star p)) fun x => by
        have h := congrFun (congrFun (hS a) x) (star p)
        rwa [Matrix.mul_apply, mul_diagonal, mul_comm (S x _)] at h
    refine le_of_mul_le_mul_left (h2.trans_le ?_) (hd a)
    rw [mul_comm (d a)]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have hμ : ∀ a, ‖m a‖ = ‖m o‖ := fun a => by
    have h := congrArg norm (hm₀ a)
    rw [norm_mul, norm_mul, ((hle (star a)).trans_eq (by rw [hinv])).antisymm (hle a)] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 (hl a)) h
  set D : ℝ := ∑ x, d x ^ 2
  have hD : 0 < D := Finset.sum_pos (fun x _ => pow_pos (hd x) 2) ⟨o, Finset.mem_univ o⟩
  have hDp : (D : ℂ) * (S o p * S⁻¹ p o) = 1 := by
    rw [← hone p]
    refine congrArg (· * _) ?_
    simp only [D, hp, hds, Complex.ofReal_sum, Complex.ofReal_mul, sq]
  have hnp : D * ‖S o p‖ ^ 2 = ‖m o‖ := by
    have h : (D : ℂ) * S o p ^ 2 = m p := by linear_combination m p * hDp + D * S o p * hm₃ p
    rw [← hμ p, ← h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hD.le]
  -- the row of the dual label
  have hrow : ∀ y, S (star p) y = d y * S o p := fun y => by
    rw [hm₂, hR, hp, hds, hm₃ p]
    ring
  -- the scalar of the relation
  have hc : ‖c‖ ^ 2 = ‖m o‖ := by
    have : Nonempty Λ := ⟨o⟩
    have h1 : diagonal θ * (S * diagonal θ * S) * diagonal θ = c • S := by
      ext x y
      rw [mul_diagonal, diagonal_mul, hST, Matrix.smul_apply, smul_eq_mul]
    have h2 : (S * S).submatrix hinv.toPerm id = diagonal m := by
      ext x y
      rw [submatrix_apply, id, diagonal_apply]
      split_ifs with h
      · rw [h]
        rfl
      · exact hSS _ _ fun h' => h (hinv.injective h')
    have h1 := congrArg (‖det ·‖) h1
    have h2 := congrArg (‖det ·‖) h2
    have hθ' : ‖∏ x, θ x‖ = 1 := by simp [norm_prod, hθ]
    have hs : ‖((Equiv.Perm.sign hinv.toPerm : ℤˣ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign hinv.toPerm) with h | h <;> simp [h]
    simp only [det_permute, det_mul, det_smul, det_diagonal, norm_mul, norm_pow, hθ', one_mul,
      mul_one, hs] at h1 h2
    rw [norm_prod, Finset.prod_congr rfl fun a _ => hμ a, Finset.prod_const, Finset.card_univ,
      mul_right_cancel₀ (norm_ne_zero_iff.2 hdet.ne_zero) h1, ← sq, ← pow_mul, mul_comm _ 2,
      pow_mul] at h2
    exact (pow_left_inj₀ (sq_nonneg _) (norm_nonneg _) Fintype.card_ne_zero).1 h2
  -- the Gauss sum
  have hdp : d p = 1 := by
    have h : θ (star p) * (S o p * S o p * ∑ x, θ x * (d x : ℂ) ^ 2) * θ p = c * (d p * S o p) := by
      rw [← hrow, ← hST, Matrix.mul_apply, Finset.mul_sum]
      refine congrArg (θ (star p) * · * θ p) (Finset.sum_congr rfl fun x _ => ?_)
      rw [mul_diagonal, hrow, hC x p, hp]
      ring
    have h := congrArg (‖·‖ ^ 2) h
    simp only [norm_mul, hθ, one_mul, mul_one, mul_pow, hG, hc, Complex.norm_real,
      Real.norm_of_nonneg (hd p).le] at h
    have h0 : 0 < ‖S o p‖ := norm_pos_iff.2 (hne p)
    have h1 : d p ^ 2 = 1 := by
      refine mul_right_cancel₀ (mul_pos (norm_pos_iff.2 (hm o)) (pow_pos h0 2)).ne' ?_
      linear_combination ‖S o p‖ ^ 2 * hnp - h
    exact (pow_eq_one_iff_of_nonneg (hd p).le two_ne_zero).1 h1
  -- so the label is invertible
  have hlp : ∀ y, l p y * l (star p) y = 1 := fun y => by
    have hpo : N (star p) p o = 1 := by rw [hstar, hinv, if_pos rfl]
    have h1 : ∀ z, z ≠ o → N (star p) p z = 0 := fun z hz => by
      have h := hN (star p) p
      rw [hds, hdp, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), hpo, hd1,
        Nat.cast_one, mul_one, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
          mul_nonneg (Nat.cast_nonneg _) (hd z).le] at h
      exact Nat.cast_eq_zero.1 ((mul_eq_zero.1 (h z (Finset.mem_erase.2
        ⟨hz, Finset.mem_univ z⟩))).resolve_right (hd z).ne')
    have h2 := congrFun (congrFun (hS (star p)) p) y
    rw [Matrix.mul_apply, mul_diagonal, Finset.sum_eq_single o (fun z _ hz => by
      rw [map_apply, h1 z hz, Nat.cast_zero, zero_mul]) (by simp), map_apply, hpo, Nat.cast_one,
      one_mul, hC p] at h2
    exact mul_right_cancel₀ (hne y) (by linear_combination -h2)
  have hlp₀ : ∀ y, l p y ≠ 0 := fun y => left_ne_zero_of_mul (hlp y ▸ one_ne_zero)
  have hSp : ∀ y, S o y = l p y * (d y * S o p) := fun y => by
    rw [← hrow, hC (star p), ← mul_assoc, hlp, one_mul]
  have hmy : ∀ y, m y * l p o ^ 2 = m o * l p y ^ 2 := fun y => by
    have h1 := hdual (star p) y
    have h2 := hS₀ (star y)
    have h3 := hSp (star y)
    rw [hinv] at h1 h2
    rw [hds] at h3
    have h4 : m y * l p (star y) = m o * l p y := by
      refine mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hd y).ne') (hne p)) ?_
      linear_combination m y * (h2 - h3) + S o o * hm₀ y - m o * (hS₀ y - hSp y)
    have h5 : l p y * l p (star y) = l p o ^ 2 := by
      linear_combination -(l p y * l p (star y)) * hlp o + l p (star y) * l p o * h1 +
        l p o ^ 2 * hlp (star y)
    rw [← h5]
    linear_combination l p y * h4
  have hmp : m y = m p * l p y ^ 2 := by
    have h := hmy p
    rw [hp, hdp, Complex.ofReal_one, one_pow, mul_one] at h
    refine mul_right_cancel₀ (pow_ne_zero 2 (hlp₀ o)) ?_
    rw [hmy, ← h]
    ring
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hD.ne'), Complex.ofReal_pow]
  refine mul_left_cancel₀ (hm y) ?_
  linear_combination -(S o y * D) * hm₃ y + D * (S o y + l p y * (d y * S o p)) * hSp y +
    l p y ^ 2 * d y ^ 2 * D * S o p * hm₃ p + l p y ^ 2 * d y ^ 2 * m p * hDp - d y ^ 2 * hmp

end Matrix

namespace FurtherProofs.LevelVacua

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The positive eigenvector of the small fusion matrices is one of all fusion matrices. -/
theorem sum_mul_sinWeylProduct_mul (hC : C.IsSimple) (e : Λ ≃ Label C k) {o : Λ} {star : Λ → Λ}
    (hinv : Function.Involutive star) {N : Λ → Matrix Λ Λ ℕ}
    (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0)
    (hcomm : ∀ a b, N a * N b = N b * N a)
    (hsmall : ∀ A ∈ smallFusion C k, ∃ a, ∀ x y, (N a x y : ℤ) = A (e x) (e y)) {w : Λ → ℝ}
    (hw : ∀ x, w x = C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber))
      ((e x).1 + C.rho)) (a x : Λ) :
    (∑ y, (N a x y : ℝ) * w y) * w o = w a * w x := by
  have hpos : ∀ x, 0 < w x := fun x => hw x ▸
    hC.sinWeylProduct_add_rho_pos (d_dvd_lacingNumber_mul hC)
      ((mem_levelWeights_iff_mem_alcove hC (e x).1).1 (e x).2)
  -- no row vanishes
  have hrow : ∀ x, ∃ z, N a x z ≠ 0 := fun x => by
    by_contra! h
    have h1 : (N x * (N a * N (star a))) o x = (N a * N (star a) * N x) o x := by
      rw [← Matrix.mul_assoc, hcomm x a, Matrix.mul_assoc, hcomm x, Matrix.mul_assoc]
    have h2 : (N x * (N a * N (star a))) o x = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x (fun y _ hy => by rw [ho, if_neg hy, zero_mul])
        (by simp), Matrix.mul_apply, Finset.sum_eq_zero fun z _ => by rw [h, zero_mul], mul_zero]
    have h3 : (N a * N (star a)) o o = 1 := by
      simp [Matrix.mul_apply, hstar, ho, hinv a]
    rw [h2, Matrix.mul_apply, eq_comm, Finset.sum_eq_zero_iff] at h1
    have h4 := h1 o (Finset.mem_univ o)
    rw [h3, ho, if_pos rfl] at h4
    exact one_ne_zero h4
  let M : Λ → Matrix Λ Λ ℝ := fun a => (N a).map (Nat.castRingHom ℝ)
  have hM : ∀ a b, M a * M b = M b * M a := fun a b =>
    Matrix.map_mul.symm.trans ((congrArg (·.map (Nat.castRingHom ℝ)) (hcomm a b)).trans
      Matrix.map_mul)
  let T : Set (Matrix Λ Λ ℝ) := {B | ∃ A ∈ smallFusion C k, ∀ x y, B x y = A (e x) (e y)}
  have hT : ∀ B ∈ T, ∃ c : ℝ, B *ᵥ w = c • w := fun B ⟨A, hA, hB⟩ => by
    obtain ⟨c, hc⟩ := exists_smallFusion_mul_sinWeylProduct hC hA
    refine ⟨c, funext fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hw, ← hc, ← e.sum_comp]
    simp only [mulVec, dotProduct, hB, hw]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_common_eigenvector (S := T) (v := M a *ᵥ w) (w := w)
    (fun B ⟨A, hA, hB⟩ x y hxy => by
      rw [hB]
      exact Int.cast_nonneg (smallFusion_nonneg hA (e.injective.ne hxy)))
    (fun x y => by
      have h := (reflTransGen_smallFusion hC (e x) (e y)).lift
        (p := fun i j => ∃ B ∈ T, B i j ≠ 0) e.symm fun x y ⟨A, hA, h⟩ =>
          ⟨fun i j => A (e i) (e j), ⟨A, hA, fun _ _ => rfl⟩, by simpa using h⟩
      simpa only [Function.onFun, e.symm_apply_apply] using h)
    (fun x => by
      obtain ⟨z, hz⟩ := hrow x
      exact Finset.sum_pos' (fun y _ => mul_nonneg (Nat.cast_nonneg _) (hpos y).le)
        ⟨z, Finset.mem_univ z, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hz)) (hpos z)⟩)
    hpos (fun B hB => by
      obtain ⟨c, hc⟩ := hT B hB
      obtain ⟨A, hA, hB⟩ := hB
      obtain ⟨b, hb⟩ := hsmall A hA
      obtain rfl : M b = B := Matrix.ext fun x y => by
        rw [hB, ← hb, Int.cast_natCast]
        rfl
      exact ⟨c, by rw [mulVec_mulVec, hM, ← mulVec_mulVec, hc, mulVec_smul]⟩) hT
  have h : ∀ x, ∑ y, (N a x y : ℝ) * w y = c * w x := fun x => congrFun hc x
  have h1 := h o
  rw [Finset.sum_eq_single a (fun y _ hy => by rw [ho, if_neg hy, Nat.cast_zero, zero_mul])
    (by simp), ho, if_pos rfl, Nat.cast_one, one_mul] at h1
  rw [h, h1]
  ring

/-- **The positive eigenvector of the fusion matrices**: it has the same entries at a label and its
dual, and its normalised squares are the projector traces. -/
theorem exists_sum_mul_eq (hC : C.IsSimple) (e : Λ ≃ Label C k) {o : Λ} {star : Λ → Λ}
    (hinv : Function.Involutive star) {N : Λ → Matrix Λ Λ ℕ}
    (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0)
    (hcomm : ∀ a b, N a * N b = N b * N a)
    (hsmall : ∀ A ∈ smallFusion C k, ∃ a, ∀ x y, (N a x y : ℤ) = A (e x) (e y)) :
    ∃ d : Λ → ℝ, (∀ x, 0 < d x) ∧ d o = 1 ∧ (∀ x, d (star x) = d x) ∧
      (∀ a x, ∑ y, (N a x y : ℝ) * d y = d a * d x) ∧
      ∀ x, d x ^ 2 / ∑ y, d y ^ 2 = projectorTrace C k (e x).1 := by
  obtain ⟨w, hw⟩ : ∃ w : Λ → ℝ, ∀ x, w x = C.sinWeylProduct
      (C.lacingNumber * (k + C.dualCoxeterNumber)) ((e x).1 + C.rho) := ⟨_, fun _ => rfl⟩
  have hpos : ∀ x, 0 < w x := fun x => hw x ▸
    hC.sinWeylProduct_add_rho_pos (d_dvd_lacingNumber_mul hC)
      ((mem_levelWeights_iff_mem_alcove hC (e x).1).1 (e x).2)
  obtain ⟨d, hdw⟩ : ∃ d : Λ → ℝ, ∀ x, d x = w x / w o := ⟨_, fun _ => rfl⟩
  have hd : ∀ x, 0 < d x := fun x => hdw x ▸ div_pos (hpos x) (hpos o)
  have key : ∀ {f : Λ → ℝ} {a x : Λ}, (∑ y, f y * w y) * w o = w a * w x →
      ∑ y, f y * d y = d a * d x := fun {f a x} h => by
    have h0 := (hpos o).ne'
    simp only [hdw, ← mul_div_assoc, ← Finset.sum_div]
    rw [eq_div_of_mul_eq h0 h]
    field_simp
  have hN : ∀ a x, ∑ y, (N a x y : ℝ) * d y = d a * d x := fun a x =>
    key (sum_mul_sinWeylProduct_mul hC e hinv ho hstar hcomm hsmall hw a x)
  have hN' : ∀ a x, ∑ y, (N (star a) y x : ℝ) * d y = d a * d x := fun a x =>
    key (sum_mul_sinWeylProduct_mul hC e hinv (N := fun a => (N (star a))ᵀ)
      (fun a b => (hstar _ _).trans (by rw [hinv])) (fun a b => ho _ _)
      (fun a b => by rw [← transpose_mul, ← transpose_mul, hcomm]) (fun A hA => by
        obtain ⟨b, hb⟩ := hsmall _ (transpose_mem_smallFusion hC hA)
        exact ⟨star b, fun x y => by
          rw [hinv, transpose_apply, hb, transpose_apply]⟩) hw a x)
  have hD : 0 < ∑ y, d y ^ 2 := Finset.sum_pos (fun y _ => pow_pos (hd y) 2) ⟨o, Finset.mem_univ o⟩
  refine ⟨d, hd, (hdw o).trans (div_self (hpos o).ne'), fun a => ?_, hN, fun x => ?_⟩
  · refine mul_right_cancel₀ hD.ne' ?_
    calc d (star a) * ∑ y, d y ^ 2 = ∑ y, (∑ x, (N (star a) y x : ℝ) * d x) * d y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [hN]; ring
      _ = ∑ x, (∑ y, (N (star a) y x : ℝ) * d y) * d x := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = d a * ∑ y, d y ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [hN']; ring
  · have h := sq_eq_projectorTrace (k := k) hC (s := fun z => d (e.symm z) / √(∑ y, d y ^ 2))
      (fun z => div_pos (hd _) (Real.sqrt_pos.2 hD)) ?_ (fun A hA => ?_) (e x)
    · rw [← h, e.symm_apply_apply, div_pow, Real.sq_sqrt hD.le]
    · simp only [div_pow, Real.sq_sqrt hD.le, ← Finset.sum_div]
      rw [e.symm.sum_comp fun y => d y ^ 2, div_self hD.ne']
    · obtain ⟨b, hb⟩ := hsmall A hA
      refine ⟨d b, fun z => ?_⟩
      rw [← mul_div_assoc, ← hN, ← e.sum_comp, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h := hb (e.symm z) y
      rw [e.apply_symm_apply] at h
      rw [e.symm_apply_apply, ← h, Int.cast_natCast, mul_div_assoc]

/-- **The Verlinde number from modular transformations.**  Let `N` be the fusion matrices of the
labels of level `k`, the small ones among them, and let an invertible matrix `S` turn them into
diagonal matrices.  If the square of `S` exchanges the labels with their duals, `S` and the twists
`θ` satisfy the relation of the modular group, and the Gauss sum of the twists has the right
absolute value, the entry at the vacuum of a power of the handle matrix is the Verlinde number. -/
theorem natCast_pow_apply_eq_number (hC : C.IsSimple) (e : Λ ≃ Label C k) {o : Λ} {star : Λ → Λ}
    (hinv : Function.Involutive star) {N : Λ → Matrix Λ Λ ℕ}
    (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0)
    (hsmall : ∀ A ∈ smallFusion C k, ∃ a, ∀ x y, (N a x y : ℤ) = A (e x) (e y))
    {S : Matrix Λ Λ ℂ} (hdet : IsUnit S.det) {l : Λ → Λ → ℂ}
    (hS : ∀ a, (N a).map (Nat.cast : ℕ → ℂ) * S = S * diagonal (l a))
    (hSS : ∀ x z, z ≠ star x → (S * S) z x = 0) {θ : Λ → ℂ} (hθ : ∀ x, ‖θ x‖ = 1) {c : ℂ}
    (hST : ∀ x y, θ x * (S * diagonal θ * S) x y * θ y = c * S x y)
    (hG : ‖∑ x, θ x * (projectorTrace C k (e x).1 : ℂ)‖ ^ 2 = projectorTrace C k (e o).1) (g : ℕ) :
    (((∑ a, N a * N (star a)) ^ g) o o : ℂ) = number C k g := by
  let f : Matrix Λ Λ ℕ →+* Matrix Λ Λ ℂ := (Nat.castRingHom ℂ).mapMatrix
  have hf : Function.Injective f := Matrix.map_injective Nat.cast_injective
  have hN : ∀ a, f (N a) = S * diagonal (l a) * S⁻¹ := fun a => by
    rw [← hS, Matrix.mul_assoc, mul_nonsing_inv S hdet, Matrix.mul_one]
    rfl
  have hcomm : ∀ a b, N a * N b = N b * N a := fun a b => hf (by
    have h : ∀ a b, f (N a) * f (N b) = S * (diagonal (l a) * diagonal (l b)) * S⁻¹ := fun a b => by
      rw [hN, hN, Matrix.mul_assoc, Matrix.mul_assoc S _ S⁻¹, ← Matrix.mul_assoc S⁻¹,
        nonsing_inv_mul S hdet, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [map_mul, map_mul, h, h, (commute_diagonal _ _).eq])
  obtain ⟨d, hd, hd1, hds, hdN, hdp⟩ := exists_sum_mul_eq hC e hinv ho hstar hcomm hsmall
  have hD : 0 < ∑ x, d x ^ 2 := Finset.sum_pos (fun x _ => pow_pos (hd x) 2) ⟨o, Finset.mem_univ o⟩
  have hG' : ‖∑ x, θ x * (d x : ℂ) ^ 2‖ ^ 2 = ∑ x, d x ^ 2 := by
    have h : ∑ x, θ x * (d x : ℂ) ^ 2 =
        (∑ x, d x ^ 2 : ℝ) * ∑ x, θ x * (projectorTrace C k (e x).1 : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hdp, mul_left_comm, ← Complex.ofReal_mul, mul_div_cancel₀ _ hD.ne', Complex.ofReal_pow]
    rw [h, norm_mul, mul_pow, hG, ← hdp, hd1, Complex.norm_real, Real.norm_of_nonneg hD.le]
    field_simp
  have hcast : (((∑ a, N a * N (star a)) ^ g) o o : ℂ) =
      ((∑ a, f (N a) * f (N (star a))) ^ g) o o := by
    simp only [← map_mul, ← map_sum, ← map_pow]
    rfl
  rw [hcast, sum_mul_star_pow_apply hinv (N := fun a => f (N a)) (fun a b => ?_) (fun a b => ?_)
    hdet hS, LevelWeights.number_eq_sum, ← Equiv.sum_comp e]
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hne : (projectorTrace C k (e y).1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (LevelWeights.projectorTrace_pos C k (e y).2).ne'
    rw [apply_mul_inv_apply_eq_of_twist hinv ho hstar hdet hS hSS hθ hST hd hd1 hds hdN hG', hdp,
      zpow_sub₀ hne, zpow_one, zpow_natCast, inv_pow, div_eq_mul_inv]
  · simp [f, ho]
  · simp [f, hstar]

end FurtherProofs.LevelVacua
