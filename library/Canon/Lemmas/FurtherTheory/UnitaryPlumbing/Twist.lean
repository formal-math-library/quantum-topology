/-
The twist of U(N) against the modular S-matrix.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Chamber
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.GaussSum
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet

/-!
# An unknot of framing `±1` around a strand

Summing over the colours of an unknot of framing `±1` that links one strand turns the strand by
`∓1`, up to a constant phase.

## Main results

* `FurtherTheory.UnitaryPlumbing.sum_unitarySMatrix_twist`
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

/-- The phase `exp (2πi c / 8)` of the central charge `c = 1 + k (N² - 1) / (k + N)` of `U(N)` at
level `k`, the phase of a change of framing by one unit of signature. -/
def unitaryFramingPhase (N k : ℕ) : ℂ :=
  Complex.exp (π * Complex.I / 4 * (1 + (k : ℂ) * ((N : ℂ) ^ 2 - 1) / ((k + N : ℕ) : ℂ)))

/-- The sum of the squares of the exponents `ρ_i`. -/
theorem sum_weylVector_sq_eq (N : ℕ) :
    ∑ i, weylVector N i ^ 2 = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  have h : ∀ n : ℕ, ∀ t : ℝ, ∑ i : Fin n, ((i : ℝ) - t) ^ 2 =
      (n : ℝ) * t ^ 2 - t * n * (n - 1) + (n : ℝ) * (n - 1) * (2 * n - 1) / 6 := by
    intro n t
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring
  simp only [weylVector, h]
  ring

/-- The vacuum is its own dual. -/
theorem weylVector_rev (N : ℕ) (i : Fin N) : weylVector N i.rev = -weylVector N i := by
  rw [weylVector, weylVector, Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The sign of the reversal of `N` places. -/
theorem sign_revPerm (N : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℂ) = (-1) ^ (N * (N - 1) / 2) := by
  have h : ∀ j : Fin N, ∏ i ∈ Iio j,
      (if (Fin.revPerm i : Fin N) < Fin.revPerm j then (1 : ℤˣ) else -1) = (-1) ^ (j : ℕ) :=
    fun j => by
    rw [prod_congr rfl fun i hi => if_neg (by
      simpa using (mem_Iio.1 hi).le), prod_const, Fin.card_Iio]
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, prod_congr rfl fun j _ => h j, prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  push_cast
  rfl

/-- **An unknot of framing `ε = ±1` around a strand of colour `a`** turns the strand by `-ε`. -/
theorem sum_unitarySMatrix_twist {N k : ℕ} (hl : 0 < k + N) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {a : Fin N → ℝ} {D e : ℤ} (ha : ∀ i, ∃ n : ℤ, a i = (D : ℝ) / 2 + n)
    (he : Even (D + e + (k + N : ℕ))) :
    ∑ᶠ b ∈ unitaryChamber N k e, unitarySMatrix N k a b * unitaryTwist N k b ^ ε *
        unitarySMatrix N k (weylVector N) b =
      unitaryFramingPhase N k ^ ε * unitaryTwist N k a ^ (-ε) *
        unitarySMatrix N k (weylVector N) a := by
  set L : ℂ := ((k + N : ℕ) : ℂ) with hL
  have hL0 : L ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  set d := chamberParity N e with hd
  set C : ℂ := Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^ N with hC
  set R : ℂ := ∑ i, (weylVector N i : ℂ) ^ 2 with hR
  set A : Matrix (Fin N) (Fin (k + N)) ℂ := Matrix.of fun i u =>
    Complex.exp (-(2 * π * Complex.I * ((a i : ℂ) * (((u : ℕ) : ℂ) + d / 2))) / L) with hA
  set B : Matrix (Fin (k + N)) (Fin N) ℂ := Matrix.of fun u j =>
    Complex.exp (ε * π * Complex.I * (((u : ℕ) : ℂ) + d / 2) ^ 2 / L) *
      Complex.exp (-(2 * π * Complex.I * ((weylVector N j : ℂ) * (((u : ℕ) : ℂ) + d / 2))) / L)
    with hB
  have hcast : ∀ (u : Fin N → Fin (k + N)) i,
      (residueColour d u i : ℂ) = ((u i : ℕ) : ℂ) + d / 2 := fun u i => by
    rw [residueColour]; push_cast; rfl
  have hterm : ∀ u : Fin N → Fin (k + N), unitarySMatrix N k a (residueColour d u) *
      unitaryTwist N k (residueColour d u) ^ ε *
        unitarySMatrix N k (weylVector N) (residueColour d u) =
      C ^ 2 * Complex.exp (-(ε * π * Complex.I * R) / L) *
        ((A.submatrix id u).det * (B.submatrix u id).det) := fun u => by
    have hBu : (B.submatrix u id).det =
        (∏ i, Complex.exp (ε * π * Complex.I * (((u i : ℕ) : ℂ) + d / 2) ^ 2 / L)) *
          (Matrix.of fun i j : Fin N => Complex.exp (-(2 * π * Complex.I *
            ((weylVector N i : ℂ) * (residueColour d u j : ℂ))) / L)).det := by
      rw [← Matrix.det_transpose (Matrix.of _), ← Matrix.det_mul_column]
      congr 1
      ext i j
      simp only [hB, Matrix.submatrix_apply, Matrix.of_apply, id, Matrix.transpose_apply, hcast]
    have hAu : A.submatrix id u = Matrix.of fun i j : Fin N => Complex.exp (-(2 * π * Complex.I *
        ((a i : ℂ) * (residueColour d u j : ℂ))) / L) := by
      ext i j
      simp only [hA, Matrix.submatrix_apply, Matrix.of_apply, id, hcast]
    have hθ : unitaryTwist N k (residueColour d u) ^ ε =
        Complex.exp (-(ε * π * Complex.I * R) / L) *
          ∏ i, Complex.exp (ε * π * Complex.I * (((u i : ℕ) : ℂ) + d / 2) ^ 2 / L) := by
      rw [unitaryTwist, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_add, ← hL]
      congr 1
      simp only [hcast]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      ring
    rw [hBu, hAu, hθ, unitarySMatrix, unitarySMatrix, ← hC, ← hL]
    ring
  have hsum : ∑ u ∈ ({u : Fin N → Fin (k + N) | StrictMono u}.toFinite).toFinset,
      (A.submatrix id u).det * (B.submatrix u id).det = (A * B).det := by
    have h := GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding A B id id
    rw [Matrix.submatrix_id_id] at h
    rw [h]
    refine Finset.sum_bij' (fun u hu => OrderEmbedding.ofStrictMono u
      ((Set.Finite.mem_toFinset _).1 hu)) (fun f _ => ⇑f) (fun _ _ => Finset.mem_univ _)
      (fun f _ => (Set.Finite.mem_toFinset _).2 f.strictMono) (fun _ _ => rfl)
      (fun f _ => by ext; rfl) fun _ _ => rfl
  have hAB : A * B = Matrix.of fun i j =>
      ((Real.sqrt (k + N : ℕ) : ℂ) * Complex.exp (ε * π * Complex.I / 4) *
        Complex.exp (-(ε * π * Complex.I * (a i : ℂ) ^ 2) / L)) *
      (Complex.exp (-(ε * π * Complex.I * (weylVector N j : ℂ) ^ 2) / L) *
        Complex.exp (-(2 * ε * π * Complex.I * ((a i : ℂ) * (weylVector N j : ℂ))) / L)) := by
    ext i j
    obtain ⟨n, hn⟩ := ha i
    obtain ⟨z, hz⟩ := even_iff_exists_two_mul.1 he
    obtain ⟨r, hr⟩ : ∃ r, (N : ℤ) - 1 + e = d + 2 * r :=
      ⟨((N : ℤ) - 1 + e) / 2, by rw [hd, chamberParity]; omega⟩
    set t : ℤ := d - ε * (D + (2 * j - ((N : ℤ) - 1)) + 2 * n) with ht
    have hat : (ε : ℂ) * ((a i : ℂ) + weylVector N j) = (d : ℂ) / 2 - (t : ℂ) / 2 := by
      rw [hn, ht, weylVector]
      push_cast
      ring
    have hpar : Even (t + (k + N : ℕ)) := by
      rcases hε with rfl | rfl
      · exact ⟨z - D - r - j + N - 1 - n, by rw [ht]; linear_combination hz - hr⟩
      · exact ⟨z - r + j + n, by rw [ht]; linear_combination hz - hr⟩
    have hterm : ∀ u : Fin (k + N), A i u * B u j =
        Complex.exp (-(ε * π * Complex.I * ((a i : ℂ) + weylVector N j) ^ 2) / L) *
          Complex.exp (ε * π * Complex.I * (((u : ℕ) : ℂ) + (t : ℂ) / 2) ^ 2 / L) := fun u => by
      simp only [hA, hB, Matrix.of_apply, ← Complex.exp_add]
      congr 1
      have : (t : ℂ) / 2 = (d : ℂ) / 2 - (ε : ℂ) * ((a i : ℂ) + weylVector N j) := by
        rw [hat]; ring
      rw [this]
      linear_combination (2 * π * Complex.I * ((a i : ℂ) + weylVector N j) *
        (((u : ℕ) : ℂ) + d / 2) / L -
          ε * π * Complex.I * ((a i : ℂ) + weylVector N j) ^ 2 / L) * hε2
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun u _ => hterm u, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun u =>
        Complex.exp (ε * π * Complex.I * ((u : ℂ) + (t : ℂ) / 2) ^ 2 / L)),
      hL, sum_cexp_sign_half_sq hl hε hpar, Matrix.of_apply, ← hL,
      show Complex.exp (-(ε * π * Complex.I * ((a i : ℂ) + weylVector N j) ^ 2) / L) =
        Complex.exp (-(ε * π * Complex.I * (a i : ℂ) ^ 2) / L) *
          (Complex.exp (-(ε * π * Complex.I * (weylVector N j : ℂ) ^ 2) / L) *
            Complex.exp (-(2 * ε * π * Complex.I * ((a i : ℂ) * (weylVector N j : ℂ))) / L)) by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring]
    ring
  set M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => Complex.exp
    (-(2 * ε * π * Complex.I * ((a i : ℂ) * (weylVector N j : ℂ))) / L) with hM
  have hABdet : (A * B).det =
      (∏ i, ((Real.sqrt (k + N : ℕ) : ℂ) * Complex.exp (ε * π * Complex.I / 4) *
        Complex.exp (-(ε * π * Complex.I * (a i : ℂ) ^ 2) / L))) *
      ((∏ j, Complex.exp (-(ε * π * Complex.I * (weylVector N j : ℂ) ^ 2) / L)) * M.det) := by
    rw [← Matrix.det_mul_row, ← Matrix.det_mul_column, hAB]
    rfl
  -- the last factor is an entry of the `S`-matrix
  set S : ℂ := (Matrix.of fun i j : Fin N => Complex.exp
    (-(2 * π * Complex.I * ((weylVector N i : ℂ) * (a j : ℂ))) / L)).det with hS
  have hdet : M.det = ((-1 : ℂ) ^ (N * (N - 1) / 2)) ^ ((1 - ε) / 2) * S := by
    rcases hε with rfl | rfl
    · rw [show ((1 : ℤ) - 1) / 2 = 0 from rfl, zpow_zero, one_mul, hS, ← Matrix.det_transpose]
      congr 1
      ext i j
      simp only [hM, Matrix.transpose_apply, Matrix.of_apply]
      congr 1
      push_cast
      ring
    · rw [show ((1 : ℤ) - -1) / 2 = 1 from rfl, zpow_one, hS, ← sign_revPerm,
        ← Matrix.det_permute, ← Matrix.det_transpose]
      congr 1
      ext i j
      simp only [hM, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, id,
        Fin.revPerm_apply, weylVector_rev]
      congr 1
      push_cast
      ring
  rw [unitaryChamber_eq_image, finsum_mem_image (residueColour_injective _).injOn,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_congr rfl fun u _ => hterm u,
    ← Finset.mul_sum, hsum, hABdet, hdet, unitarySMatrix, ← hC, ← hL, ← hS, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, ← Complex.exp_sum, ← Complex.exp_sum]
  have hR' : R = (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_weylVector_sq_eq N)
    push_cast at h
    exact h
  have hC1 : C * (Real.sqrt (k + N : ℕ) : ℂ) ^ N = Complex.I ^ (N * (N - 1) / 2) :=
    div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (Nat.cast_pos.2 hl)).ne'))
  have hM2 : 2 * ((N * (N - 1) / 2 : ℕ) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℂ)
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd)
    rcases N with _ | m
    · simp
    · rw [Nat.add_sub_cancel] at h ⊢
      push_cast at h ⊢
      linear_combination h
  have hI : Complex.I ^ (N * (N - 1) / 2) * ((-1 : ℂ) ^ (N * (N - 1) / 2)) ^ ((1 - ε) / 2) =
      Complex.exp (ε * (π * Complex.I / 4 * ((N : ℂ) * ((N : ℂ) - 1)))) := by
    have h1 : Complex.exp (π * Complex.I / 4 * ((N : ℂ) * ((N : ℂ) - 1))) =
        Complex.I ^ (N * (N - 1) / 2) := by
      rw [← hM2, show (π : ℂ) * Complex.I / 4 * (2 * ((N * (N - 1) / 2 : ℕ) : ℂ)) =
        ((N * (N - 1) / 2 : ℕ) : ℂ) * (π / 2 * Complex.I) by ring, Complex.exp_nat_mul,
        Complex.exp_pi_div_two_mul_I]
    rcases hε with rfl | rfl
    · rw [show ((1 : ℤ) - 1) / 2 = 0 from rfl, zpow_zero, mul_one, ← h1]
      congr 1
      push_cast
      ring
    · rw [show ((1 : ℤ) - -1) / 2 = 1 from rfl, zpow_one, ← mul_pow, Int.cast_neg, Int.cast_one,
        neg_one_mul, Complex.exp_neg, h1, ← inv_pow, Complex.inv_I, mul_neg_one]
  have hphase : unitaryFramingPhase N k ^ ε * unitaryTwist N k a ^ (-ε) =
      Complex.exp (ε * (π * Complex.I / 4 * ((N : ℂ) * ((N : ℂ) - 1)))) *
        Complex.exp (-(ε * π * Complex.I * R) / L) * Complex.exp (ε * π * Complex.I / 4) ^ N *
        Complex.exp (∑ i, -(ε * π * Complex.I * (a i : ℂ) ^ 2) / L) *
        Complex.exp (∑ j, -(ε * π * Complex.I * (weylVector N j : ℂ) ^ 2) / L) := by
    rw [unitaryFramingPhase, unitaryTwist, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      ← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hR, hR', ← hL]
    have hk : (k : ℂ) = L - N := by rw [hL]; push_cast; ring
    rw [hk]
    push_cast
    field_simp
    ring
  rw [hphase, ← hI]
  linear_combination (C * Complex.exp (-(ε * π * Complex.I * R) / L) *
    Complex.exp (ε * π * Complex.I / 4) ^ N *
    Complex.exp (∑ i, -(ε * π * Complex.I * (a i : ℂ) ^ 2) / L) *
    Complex.exp (∑ j, -(ε * π * Complex.I * (weylVector N j : ℂ) ^ 2) / L) *
    ((-1 : ℂ) ^ (N * (N - 1) / 2)) ^ ((1 - ε) / 2) * S) * hC1

end FurtherTheory.UnitaryPlumbing

end
