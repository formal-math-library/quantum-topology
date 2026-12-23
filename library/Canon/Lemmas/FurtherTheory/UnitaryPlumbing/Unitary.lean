/-
The modular S-matrix of U(N) is unitary.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Unknot

/-!
# Unitarity of the modular S-matrix

By the formula of Cauchy and Binet the sum over a chamber of the products of entries of two rows is
the determinant of the matrix of a finite Fourier transform.

## Main results

* `FurtherTheory.UnitaryPlumbing.sum_unitarySMatrix_conj`: the sum as a determinant.
* `FurtherTheory.UnitaryPlumbing.sum_unitarySMatrix_conj_self`: a row has norm `1`.
* `FurtherTheory.UnitaryPlumbing.sum_unitaryDimension_sq`: the sum of the squares of the quantum
  dimensions over a chamber is `S_{ρρ}^(-2)`.
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

/-- The sum over a chamber of the products of two rows, one conjugated, is a determinant of finite
Fourier sums. -/
theorem sum_unitarySMatrix_conj (hl : 0 < k + N) (e : ℤ) (a b : Fin N → ℝ) :
    ∑ᶠ x ∈ unitaryChamber N k e, unitarySMatrix N k a x *
        (starRingEnd ℂ) (unitarySMatrix N k b x) =
      (Matrix.of fun i j : Fin N => ((k + N : ℕ) : ℂ)⁻¹ * ∑ u : Fin (k + N),
        Complex.exp (-(2 * π * Complex.I * ((a i : ℂ) - b j) *
          (((u : ℕ) : ℂ) + chamberParity N e / 2)) / ((k + N : ℕ) : ℂ))).det := by
  set L : ℂ := ((k + N : ℕ) : ℂ) with hL
  have hL0 : L ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  set d := chamberParity N e
  set C : ℂ := Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^ N with hC
  set A : Matrix (Fin N) (Fin (k + N)) ℂ := Matrix.of fun i u => Complex.exp
    (-(2 * π * Complex.I * ((a i : ℂ) * (((u : ℕ) : ℂ) + d / 2))) / L) with hA
  set B : Matrix (Fin (k + N)) (Fin N) ℂ := Matrix.of fun u j => Complex.exp
    (2 * π * Complex.I * ((b j : ℂ) * (((u : ℕ) : ℂ) + d / 2)) / L) with hB
  have hterm : ∀ u : Fin N → Fin (k + N),
      unitarySMatrix N k a (residueColour d u) *
        (starRingEnd ℂ) (unitarySMatrix N k b (residueColour d u)) =
        C * (starRingEnd ℂ) C * ((A.submatrix id u).det * (B.submatrix u id).det) := fun u => by
    simp only [unitarySMatrix, ← hC, map_mul, RingHom.map_det, ← hL]
    rw [← Matrix.det_transpose (B.submatrix u id)]
    have hA' : (Matrix.of fun i j : Fin N => Complex.exp (-(2 * π * Complex.I *
        ((a i : ℂ) * (residueColour d u j : ℂ))) / L)) = A.submatrix id u := by
      ext i j
      simp only [hA, Matrix.of_apply, Matrix.submatrix_apply, id, residueColour]
      push_cast
      rfl
    have hB' : (starRingEnd ℂ).mapMatrix (Matrix.of fun i j : Fin N => Complex.exp
        (-(2 * π * Complex.I * ((b i : ℂ) * (residueColour d u j : ℂ))) / L)) =
        (B.submatrix u id).transpose := by
      ext i j
      simp only [hB, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.submatrix_apply, id, residueColour, ← Complex.exp_conj,
        map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, hL, map_natCast]
      push_cast
      congr 1
      ring
    rw [hA', hB']
    ring
  rw [unitaryChamber_eq_image, finsum_mem_image (residueColour_injective _).injOn,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_congr rfl fun u _ => hterm u,
    ← Finset.mul_sum]
  have hsum : ∑ u ∈ ({u : Fin N → Fin (k + N) | StrictMono u}.toFinite).toFinset,
      (A.submatrix id u).det * (B.submatrix u id).det = (A * B).det := by
    have h := GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding A B id id
    rw [Matrix.submatrix_id_id] at h
    rw [h]
    refine Finset.sum_bij' (fun u hu => OrderEmbedding.ofStrictMono u
      ((Set.Finite.mem_toFinset _).1 hu)) (fun f _ => ⇑f) (fun _ _ => Finset.mem_univ _)
      (fun f _ => (Set.Finite.mem_toFinset _).2 f.strictMono) (fun _ _ => rfl)
      (fun f _ => by ext; rfl) fun _ _ => rfl
  have hCC : C * (starRingEnd ℂ) C = (L⁻¹) ^ N := by
    rw [Complex.mul_conj, hC, map_div₀, map_pow, map_pow, Complex.normSq_I, one_pow,
      Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), hL]
    push_cast
    rw [inv_pow, one_div]
  rw [hsum, hCC]
  have hfac : (L⁻¹) ^ N * (A * B).det = (L⁻¹ • (A * B)).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hfac]
  congr 1
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hA, hB, Matrix.of_apply, ← Complex.exp_add]
  congr 1
  ring

/-- A finite Fourier sum vanishes off the multiples of `l`. -/
theorem fourier_sum_eq_zero {l : ℕ} (hl : 0 < l) {x : ℝ} {m d : ℤ} (hx : x = m)
    (hm : ¬ (l : ℤ) ∣ m) :
    ∑ u : Fin l, Complex.exp (-(2 * π * Complex.I * (x : ℂ) * (((u : ℕ) : ℂ) + d / 2)) / (l : ℂ)) =
      0 := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  set z : ℂ := Complex.exp (-(2 * π * Complex.I * (m : ℂ)) / l) with hz
  have hu : ∀ u : Fin l, Complex.exp (-(2 * π * Complex.I * (x : ℂ) * (((u : ℕ) : ℂ) + d / 2)) /
      (l : ℂ)) = Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (d / 2)) / l) * z ^ (u : ℕ) :=
    fun u => by
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_add, hx]
      congr 1
      push_cast
      ring
  rw [Finset.sum_congr rfl fun u _ => hu u, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun u => z ^ u)]
  have hz1 : z ≠ 1 := fun h1 => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have hn' : (m : ℂ) = -n * l := by
      field_simp at hn
      linear_combination -hn
    exact hm ⟨-n, by rw [mul_comm]; exact_mod_cast hn'⟩
  have hzl : z ^ l = 1 := by
    rw [hz, ← Complex.exp_nat_mul,
      show (l : ℂ) * (-(2 * π * Complex.I * (m : ℂ)) / l) = ((-m : ℤ) : ℂ) * (2 * π * Complex.I) by
        push_cast; field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [geom_sum_eq hz1, hzl, sub_self, zero_div, mul_zero]

/-- A row of distinct classes mod `l` has norm `1` on every chamber. -/
theorem sum_unitarySMatrix_conj_self (hl : 0 < k + N) (e : ℤ) {a : Fin N → ℝ}
    (ha : ∀ i j, i ≠ j → ∃ m : ℤ, a i - a j = m ∧ ¬ ((k + N : ℕ) : ℤ) ∣ m) :
    ∑ᶠ x ∈ unitaryChamber N k e, unitarySMatrix N k a x *
      (starRingEnd ℂ) (unitarySMatrix N k a x) = 1 := by
  have hL0 : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  rw [sum_unitarySMatrix_conj hl, ← Matrix.det_one (n := Fin N)]
  congr 1
  ext i j
  rw [Matrix.of_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [sub_self, mul_zero, zero_mul, neg_zero, zero_div, Complex.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Matrix.one_apply_eq]
    exact inv_mul_cancel₀ hL0
  · obtain ⟨m, hm, hdvd⟩ := ha i j hij
    have h := fourier_sum_eq_zero (d := chamberParity N e) hl hm hdvd
    push_cast at h ⊢
    rw [Matrix.one_apply_ne hij, h, mul_zero]

/-- **The total dimension**: over each chamber the squares of the quantum dimensions add up to
`S_{ρρ}^(-2)`. -/
theorem sum_unitaryDimension_sq (hl : 0 < k + N) (e : ℤ) :
    ∑ᶠ a ∈ unitaryChamber N k e, unitaryDimension N k a ^ 2 =
      (unitarySMatrix N k (weylVector N) (weylVector N) ^ 2)⁻¹ := by
  have hfin : (unitaryChamber N k e).Finite := by
    rw [unitaryChamber_eq_image]
    exact (Set.toFinite _).image _
  have h := sum_unitarySMatrix_conj_self hl e (a := weylVector N) fun i j hij =>
    ⟨(i : ℤ) - (j : ℤ), by rw [weylVector, weylVector]; push_cast; ring, fun hdvd =>
      hij (Fin.ext (by
        have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
        omega))⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h ⊢
  have hreal : ∀ x, (starRingEnd ℂ) (unitarySMatrix N k (weylVector N) x) =
      unitarySMatrix N k (weylVector N) x := fun x => by
    rw [vacuum_entry_eq_prod, Complex.conj_ofReal]
  simp only [hreal, ← sq] at h
  simp only [unitaryDimension, div_pow]
  rw [← Finset.sum_div, h, one_div]

end FurtherTheory.UnitaryPlumbing

end
