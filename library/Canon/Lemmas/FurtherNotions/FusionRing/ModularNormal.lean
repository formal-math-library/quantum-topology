/-
The normal form of a matrix that diagonalises the fusion matrices.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.ModularRows
import Canon.Lemmas.FurtherProofs.LevelVacua.ModularMatrix

/-!
# The modular matrix of fusion matrices in normal form

The torus of a modular functor gives an invertible matrix `S` that turns the fusion matrices into
diagonal ones and satisfies with the twists the relation of the modular group.  Its row at the
vacuum has the absolute values of a positive eigenvector `d`, but the signs are not known.  The
quotients `B x` of `d x` and the eigenvalue at the vacuum are multiplicative, and conjugation by
them gives a modular matrix in the sense of `FurtherNotions.FusionRing.IsModular`.

## Main results

* `FurtherNotions.FusionRing.exists_isModular_of_twist`.
-/

namespace FurtherNotions.FusionRing

open Matrix

/-- If a sum of complex numbers is the sum of bounds for their norms, they are these bounds. -/
theorem eq_of_norm_le_of_sum_eq {ι : Type*} {s : Finset ι} {z : ι → ℂ} {r : ι → ℝ}
    (h : ∀ i ∈ s, ‖z i‖ ≤ r i) (hs : ∑ i ∈ s, z i = ∑ i ∈ s, r i) {i : ι} (hi : i ∈ s) :
    z i = r i := by
  have hre (i) (hi : i ∈ s) : (z i).re ≤ r i := (Complex.re_le_norm _).trans (h i hi)
  have h1 : ∑ i ∈ s, (z i).re = ∑ i ∈ s, r i := by
    rw [← Complex.re_sum, hs, Complex.ofReal_re]
  have h2 : (z i).re = r i := (Finset.sum_eq_sum_iff_of_le hre).1 h1 i hi
  have h3 : |(z i).re| = ‖z i‖ :=
    (Complex.abs_re_le_norm _).antisymm ((h i hi).trans (h2 ▸ le_abs_self _))
  exact Complex.ext h2 (Complex.abs_re_eq_norm.1 h3)

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : Λ → Matrix Λ Λ ℕ} {o : Λ} {star : Λ → Λ}

/-- **The normal form of the modular matrix.** -/
theorem exists_isModular_of_twist (hinv : Function.Involutive star)
    (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0) {S : Matrix Λ Λ ℂ}
    (hdet : IsUnit S.det) {l : Λ → Λ → ℂ}
    (hS : ∀ a, (N a).map (Nat.cast : ℕ → ℂ) * S = S * diagonal (l a))
    (hSS : ∀ x z, z ≠ star x → (S * S) z x = 0) {θ : Λ → ℂ} (hθ : ∀ x, ‖θ x‖ = 1) (hθo : θ o = 1)
    {c : ℂ} (hST : ∀ x y, θ x * (S * diagonal θ * S) x y * θ y = c * S x y) {d : Λ → ℝ}
    (hd : ∀ x, 0 < d x) (hd1 : d o = 1) (hds : ∀ x, d (star x) = d x)
    (hN : ∀ a x, ∑ y, (N a x y : ℝ) * d y = d a * d x)
    (hG : ‖∑ x, θ x * (d x : ℂ) ^ 2‖ ^ 2 = ∑ x, d x ^ 2) :
    ∃ T : Matrix Λ Λ ℂ, IsModular o θ (fun x => (d x : ℂ)) T ∧
      ∀ a x y, (∑ w, (N a x w : ℂ) * T w y) * d y = T a y * T x y := by
  set M : Λ → Matrix Λ Λ ℂ := fun a => (N a).map (Nat.cast : ℕ → ℂ)
  have ho' : ∀ a b, M a o b = if b = a then 1 else 0 := fun a b => by simp [M, ho]
  have hstar' : ∀ a b, M a b o = if b = star a then 1 else 0 := fun a b => by simp [M, hstar]
  have hso : star o = o := by
    by_contra h
    have h1 := hstar o o
    rw [ho, if_pos rfl, if_neg (Ne.symm h)] at h1
    exact one_ne_zero h1
  have hdo : ∀ x, (d x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hd x).ne'
  set D : ℝ := ∑ x, d x ^ 2
  have hD : 0 < D := Finset.sum_pos (fun x _ => pow_pos (hd x) 2) ⟨o, Finset.mem_univ o⟩
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have key : ∀ y, S o y * S⁻¹ y o * D = d y ^ 2 := fun y => by
    rw [apply_mul_inv_apply_eq_of_twist hinv ho hstar hdet hS hSS hθ hST hd hd1 hds hN hG y,
      Complex.ofReal_div, div_mul_cancel₀ _ hD', Complex.ofReal_pow]
  have hne : ∀ y, S o y ≠ 0 := fun y h => pow_ne_zero 2 (hdo y) (by
    rw [← key, h, zero_mul, zero_mul])
  have hC := apply_eq_mul_of_diagonal ho' hS
  have hR := inv_apply_eq_mul_of_diagonal hstar' hdet hS
  have hloo : l o o = 1 := mul_right_cancel₀ (hne o) (by rw [← hC, one_mul])
  have hrow : ∀ a x y, ∑ w, (N a x w : ℂ) * S w y = l a y * S x y := fun a x y => by
    have h := congrFun (congrFun (hS a) x) y
    rwa [Matrix.mul_apply, mul_diagonal, mul_comm (S x y)] at h
  -- the eigenvalues at the vacuum
  have hle : ∀ a, ‖l a o‖ ≤ d a := fun a =>
    norm_le_of_eigenvector hd (hN a) (v := fun x => S x o) (hne o) fun x => hrow a x o
  have hlo : ∀ a, l a o * l (star a) o = d a ^ 2 := fun a => by
    have h := eq_of_norm_le_of_sum_eq (s := Finset.univ) (z := fun a => l a o * l (star a) o)
      (r := fun a => d a ^ 2) (fun a _ => by
        rw [norm_mul, sq]
        exact mul_le_mul (hle a) ((hle _).trans_eq (hds a)) (norm_nonneg _) (hd a).le) (by
        have h := sum_mul_apply_mul_inv_apply hinv ho' hstar' hdet hS o
        have h1 := key o
        rw [hd1, Complex.ofReal_one, one_pow] at h1
        refine mul_right_cancel₀ (left_ne_zero_of_mul_eq_one h1) ?_
        rw [h, ← h1, mul_comm]) (Finset.mem_univ a)
    rw [h, Complex.ofReal_pow]
  -- their quotients by the dimensions are multiplicative
  obtain ⟨B, hBl, hB⟩ : ∃ B : Λ → ℂ, (∀ x, B x * l x o = d x) ∧
      ∀ a x w, (N a x w : ℂ) * B w = N a x w * (B a * B x) := by
    have hB1 : ∀ x, l (star x) o / d x * l x o = d x := fun x => by
      rw [div_mul_eq_mul_div, mul_comm, hlo, sq, mul_div_cancel_right₀ _ (hdo x)]
    refine ⟨fun x => l (star x) o / d x, hB1, fun a x w => ?_⟩
    have hB2 : ∀ x, ‖l (star x) o / d x‖ ≤ 1 := fun x => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hd x).le, div_le_one (hd x), ← hds]
      exact hle _
    have h1 : ∑ w, (N a x w : ℂ) * l w o = l a o * l x o := by
      refine mul_right_cancel₀ (hne o) ?_
      rw [mul_assoc, ← hC x, ← hrow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by rw [hC w, mul_assoc]
    have h := eq_of_norm_le_of_sum_eq (s := Finset.univ) (i := w)
      (z := fun w => (N a x w : ℂ) * (l (star a) o / d a * (l (star x) o / d x) * l w o))
      (r := fun w => N a x w * d w) (fun w _ => by
        rw [norm_mul, Complex.norm_natCast, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (mul_le_one₀ (hB2 a) (norm_nonneg _) (hB2 x))).trans (hle w)) (by
        simp only [mul_left_comm (N a x _ : ℂ), ← Finset.mul_sum, h1, hN]
        rw [mul_mul_mul_comm, hB1, hB1, Complex.ofReal_mul]) (Finset.mem_univ w)
    have h2 : l w o ≠ 0 := right_ne_zero_of_mul (hB1 w ▸ hdo w)
    refine mul_right_cancel₀ h2 ?_
    rw [mul_assoc, mul_assoc, h, hB1, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hB0 : ∀ x, B x ≠ 0 := fun x => left_ne_zero_of_mul (hBl x ▸ hdo x)
  have hBo : B o = 1 := by
    have h := hBl o
    rwa [hloo, mul_one, hd1, Complex.ofReal_one] at h
  -- the row at the vacuum
  have hSo : ∀ y, S o y = B y * d y * S o o := fun y => by
    have h1 : ∀ y, S o y = (S * S) o o * S⁻¹ o y := fun y => by
      have h : (S * S * S⁻¹) o y = S o y := by
        rw [Matrix.mul_assoc, mul_nonsing_inv S hdet, Matrix.mul_one]
      rw [← h, Matrix.mul_apply, Finset.sum_eq_single o]
      · exact fun z _ hz => by
          rw [hSS z o fun h => hz (by rw [← hinv z, ← h, hso]), zero_mul]
      · simp
    have h2 := hR (star y) o
    rw [hinv] at h2
    rw [h1, h2, h1 o]
    refine mul_left_cancel₀ (right_ne_zero_of_mul (hBl y ▸ hdo y)) ?_
    linear_combination (S * S) o o * S⁻¹ o o * (hlo y - d y * hBl y)
  -- the matrix is almost symmetric
  have hsymm : ∀ x y, S y x * B y ^ 2 = S x y * B x ^ 2 := fun x y => by
    set m := (S * S) (star x) x
    have h1 : ∀ y, S y x = l x y * S⁻¹ y o * m := fun y => by
      have h : (S⁻¹ * (S * S)) y x = S y x := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul S hdet, Matrix.one_mul]
      rw [← h, Matrix.mul_apply, Finset.sum_eq_single (star x), hR]
      · exact fun z _ hz => by rw [hSS x z hz, mul_zero]
      · simp
    have h2 := key o
    rw [hd1, Complex.ofReal_one, one_pow] at h2
    have h3 : m = S o o ^ 2 * B x ^ 2 * D := by
      have h4 := h1 o
      have h5 : l x o * S⁻¹ o o ≠ 0 := left_ne_zero_of_mul (h4 ▸ hne x)
      refine mul_left_cancel₀ h5 ?_
      rw [← h4, hSo]
      linear_combination -B x * S o o * hBl x - l x o * S o o * B x ^ 2 * h2
    refine mul_right_cancel₀ (mul_ne_zero hD' (hne y)) ?_
    rw [h1, hC x y, h3]
    linear_combination l x y * B x ^ 2 * D * S o o ^ 2 * B y ^ 2 * key y -
      l x y * B x ^ 2 * D * (S o y + B y * d y * S o o) * hSo y
  set T : Matrix Λ Λ ℂ := fun x y => B x * S x y / (B y * S o o)
  have hTdef : ∀ x y, T x y = B x * S x y / (B y * S o o) := fun _ _ => rfl
  have h0 : S o o ≠ 0 := hne o
  have hcomm : ∀ x y, T x y = T y x := fun x y => by
    rw [hTdef, hTdef, div_eq_div_iff (mul_ne_zero (hB0 y) h0) (mul_ne_zero (hB0 x) h0)]
    linear_combination -S o o * hsymm x y
  have hTo : ∀ y, T o y = d y := fun y => by
    rw [hTdef, hBo, hSo, div_eq_iff (mul_ne_zero (hB0 y) h0)]
    ring
  have htw : ∀ x y, θ x * (∑ z, T x z * θ z * T z y) * θ y = c / S o o * T x y := fun x y => by
    have h := hST x y
    rw [Matrix.mul_apply] at h
    simp only [mul_diagonal] at h
    have h1 : ∑ z, T x z * θ z * T z y =
        B x / (B y * S o o ^ 2) * ∑ z, S x z * θ z * S z y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hTdef, hTdef]
      have := hB0 z
      field_simp
    rw [h1, hTdef, mul_left_comm, mul_assoc, h]
    field_simp
  refine ⟨T, .of_twist hcomm hTo hθo (by rw [hd1, Complex.ofReal_one]) htw, fun a x y => ?_⟩
  have h1 : ∑ w, (N a x w : ℂ) * T w y =
      B a * B x / (B y * S o o) * ∑ w, (N a x w : ℂ) * S w y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hTdef, ← mul_div_assoc, ← mul_assoc, hB]
    ring
  rw [h1, hrow, hTdef, hTdef, hC a, hSo y]
  have := hB0 y
  field_simp

end FurtherNotions.FusionRing
