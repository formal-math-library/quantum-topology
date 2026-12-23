import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Two skew-Hermitian matrices of size two that do not commute

A set of complex matrices of size two that is stable under sums, real multiples and the bracket
`X * Y - Y * X`, and contains two skew-Hermitian matrices `X`, `Y` with `X * Y ≠ Y * X`,
contains every traceless skew-Hermitian matrix (`mem_of_bracket_mem_of_card_eq_two`).

For the traceless parts `P`, `Q` of `X`, `Y` and `W = [P, Q] = [X, Y]`, the double brackets
`[P, W]` and `[Q, W]` are combinations of `P` and `Q` (`bracket_bracket_of_card_eq_two`), with
the determinant `tr(P P) tr(Q Q) - tr(P Q) ^ 2` up to a factor. This number is `-tr(W W) / 2`
(`trace_bracket_mul_self_of_card_eq_two`) and does not vanish, and times a traceless matrix `Z`
it is a combination of `P`, `Q` and `W` (`smul_eq_of_card_eq_two`). The coefficients are traces
of products of skew-Hermitian matrices, hence real.
-/

namespace JonesRep

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates for matrices of size two: the two indices, the product and the trace. -/
theorem exists_pair_of_card_eq_two (h2 : Fintype.card ι = 2) :
    ∃ x y : ι, (∀ a : ι, a = x ∨ a = y) ∧
      (∀ (M N : Matrix ι ι ℂ) (a b : ι), (M * N) a b = M a x * N x b + M a y * N y b) ∧
      ∀ M : Matrix ι ι ℂ, M.trace = M x x + M y y := by
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h2)
  refine ⟨x, y, fun a => ?_, fun M N a b => ?_, fun M => ?_⟩
  · have := Finset.mem_univ a
    rw [huniv] at this
    simpa using this
  · rw [Matrix.mul_apply, huniv, Finset.sum_pair hxy]
  · rw [Matrix.trace, huniv, Finset.sum_pair hxy]
    rfl

/-- The double bracket of traceless matrices of size two:
`[P, [Q, R]] = 2 tr(P Q) R - 2 tr(P R) Q`. -/
theorem bracket_bracket_of_card_eq_two (h2 : Fintype.card ι = 2) {P Q R : Matrix ι ι ℂ}
    (hP : P.trace = 0) (hQ : Q.trace = 0) (hR : R.trace = 0) :
    P * (Q * R - R * Q) - (Q * R - R * Q) * P =
      (2 * (P * Q).trace) • R - (2 * (P * R).trace) • Q := by
  obtain ⟨x, y, hc, hm, ht⟩ := exists_pair_of_card_eq_two h2
  have hPy : P y y = -P x x := by rw [ht] at hP; linear_combination hP
  have hQy : Q y y = -Q x x := by rw [ht] at hQ; linear_combination hQ
  have hRy : R y y = -R x x := by rw [ht] at hR; linear_combination hR
  ext a b
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hm, ht, hPy, hQy, hRy] <;> ring

/-- The trace of the square of the bracket of two traceless matrices of size two is
`-2 (tr(P P) tr(Q Q) - tr(P Q) ^ 2)`. -/
theorem trace_bracket_mul_self_of_card_eq_two (h2 : Fintype.card ι = 2) {P Q : Matrix ι ι ℂ}
    (hP : P.trace = 0) (hQ : Q.trace = 0) :
    ((P * Q - Q * P) * (P * Q - Q * P)).trace =
      -2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) := by
  obtain ⟨x, y, hc, hm, ht⟩ := exists_pair_of_card_eq_two h2
  have hPy : P y y = -P x x := by rw [ht] at hP; linear_combination hP
  have hQy : Q y y = -Q x x := by rw [ht] at hQ; linear_combination hQ
  simp only [Matrix.sub_apply, hm, ht, hPy, hQy]
  ring

/-- A traceless matrix `Z` of size two in terms of two traceless matrices `P`, `Q` and their
bracket: `(tr(P P) tr(Q Q) - tr(P Q) ^ 2) Z` is a combination of `P`, `Q` and `[P, Q]`. -/
theorem smul_eq_of_card_eq_two (h2 : Fintype.card ι = 2) {P Q Z : Matrix ι ι ℂ}
    (hP : P.trace = 0) (hQ : Q.trace = 0) (hZ : Z.trace = 0) :
    ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) • Z =
      ((Z * P).trace * (Q * Q).trace - (Z * Q).trace * (P * Q).trace) • P +
        ((Z * Q).trace * (P * P).trace - (Z * P).trace * (P * Q).trace) • Q -
          ((Z * (P * Q - Q * P)).trace / 2) • (P * Q - Q * P) := by
  obtain ⟨x, y, hc, hm, ht⟩ := exists_pair_of_card_eq_two h2
  have hPy : P y y = -P x x := by rw [ht] at hP; linear_combination hP
  have hQy : Q y y = -Q x x := by rw [ht] at hQ; linear_combination hQ
  have hZy : Z y y = -Z x x := by rw [ht] at hZ; linear_combination hZ
  ext a b
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hm, ht, hPy,
      hQy, hZy] <;> ring

omit [DecidableEq ι] in
/-- The trace of the product of two skew-Hermitian matrices is real. -/
theorem star_trace_mul_of_skew {P Q : Matrix ι ι ℂ} (hP : Pᴴ = -P) (hQ : Qᴴ = -Q) :
    star (P * Q).trace = (P * Q).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hP, hQ, neg_mul_neg, trace_mul_comm]

open scoped ComplexOrder in
/-- A real Lie algebra of complex matrices of size two that contains two skew-Hermitian matrices
which do not commute contains every traceless skew-Hermitian matrix. -/
theorem mem_of_bracket_mem_of_card_eq_two (h2 : Fintype.card ι = 2) {N : Set (Matrix ι ι ℂ)}
    (hadd : ∀ X ∈ N, ∀ Y ∈ N, X + Y ∈ N) (hsmul : ∀ (c : ℝ), ∀ X ∈ N, c • X ∈ N)
    (hbr : ∀ X ∈ N, ∀ Y ∈ N, X * Y - Y * X ∈ N) {X Y : Matrix ι ι ℂ} (hX : X ∈ N) (hY : Y ∈ N)
    (hXs : Xᴴ = -X) (hYs : Yᴴ = -Y) (hXY : X * Y ≠ Y * X) {Z : Matrix ι ι ℂ} (hZs : Zᴴ = -Z)
    (hZt : Z.trace = 0) : Z ∈ N := by
  -- `N` is stable under the complex scalars that are real
  have hreal : ∀ c : ℂ, star c = c → ∀ M ∈ N, c • M ∈ N := by
    intro c hc M hM
    have : c • M = c.re • M := by
      conv_lhs => rw [← Complex.conj_eq_iff_re.1 hc]
      rw [Complex.coe_smul]
    rw [this]
    exact hsmul _ _ hM
  have hsub : ∀ X ∈ N, ∀ Y ∈ N, X - Y ∈ N := by
    intro X hX Y hY
    have := hadd X hX _ (hsmul (-1) Y hY)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  -- the traceless parts of `X` and `Y`
  have htr : ∀ M : Matrix ι ι ℂ, (M - (M.trace / 2) • (1 : Matrix ι ι ℂ)).trace = 0 := by
    intro M
    rw [trace_sub, trace_smul, trace_one, h2, smul_eq_mul]
    push_cast
    ring
  have hskew : ∀ M : Matrix ι ι ℂ, Mᴴ = -M →
      (M - (M.trace / 2) • (1 : Matrix ι ι ℂ))ᴴ = -(M - (M.trace / 2) • (1 : Matrix ι ι ℂ)) := by
    intro M hM
    have h : star (M.trace / 2) = -(M.trace / 2) := by
      rw [star_div₀, ← trace_conjTranspose, hM, trace_neg]
      simp [neg_div]
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hM, h]
    module
  have hcomm : ∀ M M' : Matrix ι ι ℂ,
      (M - (M.trace / 2) • (1 : Matrix ι ι ℂ)) * (M' - (M'.trace / 2) • (1 : Matrix ι ι ℂ)) -
        (M' - (M'.trace / 2) • (1 : Matrix ι ι ℂ)) * (M - (M.trace / 2) • (1 : Matrix ι ι ℂ)) =
      M * M' - M' * M := by
    intro M M'
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub]
    rw [smul_comm (M.trace / 2) (M'.trace / 2) (1 : Matrix ι ι ℂ)]
    abel
  have hcomm' : ∀ M W : Matrix ι ι ℂ,
      (M - (M.trace / 2) • (1 : Matrix ι ι ℂ)) * W - W * (M - (M.trace / 2) • (1 : Matrix ι ι ℂ)) =
      M * W - W * M := by
    intro M W
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    abel
  set P : Matrix ι ι ℂ := X - (X.trace / 2) • (1 : Matrix ι ι ℂ) with hPdef
  set Q : Matrix ι ι ℂ := Y - (Y.trace / 2) • (1 : Matrix ι ι ℂ) with hQdef
  have hPt : P.trace = 0 := htr X
  have hQt : Q.trace = 0 := htr Y
  have hPs : Pᴴ = -P := hskew X hXs
  have hQs : Qᴴ = -Q := hskew Y hYs
  have hW : P * Q - Q * P = X * Y - Y * X := hcomm X Y
  -- three elements of `N`
  have hWN : P * Q - Q * P ∈ N := by rw [hW]; exact hbr _ hX _ hY
  have hU₁ : P * (P * Q - Q * P) - (P * Q - Q * P) * P ∈ N := by
    rw [hPdef, hcomm' X]
    exact hbr _ hX _ hWN
  have hU₂ : Q * (P * Q - Q * P) - (P * Q - Q * P) * Q ∈ N := by
    rw [hQdef, hcomm' Y]
    exact hbr _ hY _ hWN
  have hWs : (P * Q - Q * P)ᴴ = -(P * Q - Q * P) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hPs, hQs]
    noncomm_ring
  -- the traces are real
  have hp := star_trace_mul_of_skew hPs hPs
  have hq := star_trace_mul_of_skew hPs hQs
  have hs := star_trace_mul_of_skew hQs hQs
  have hzp := star_trace_mul_of_skew hZs hPs
  have hzq := star_trace_mul_of_skew hZs hQs
  have hzw := star_trace_mul_of_skew hZs hWs
  -- the discriminant does not vanish
  have hΔ : (P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2 ≠ 0 := by
    intro h
    have h1 := trace_bracket_mul_self_of_card_eq_two h2 hPt hQt
    rw [h, mul_zero] at h1
    have h2' : ((P * Q - Q * P) * (P * Q - Q * P)ᴴ).trace = 0 := by
      rw [hWs, mul_neg, trace_neg, h1, neg_zero]
    rw [trace_mul_conjTranspose_self_eq_zero_iff, hW] at h2'
    exact hXY (sub_eq_zero.1 h2')
  -- `Z` as a combination of the three elements
  have h1 := bracket_bracket_of_card_eq_two h2 hPt hPt hQt
  have h2' := bracket_bracket_of_card_eq_two h2 hQt hPt hQt
  rw [trace_mul_comm Q P] at h2'
  have h3 := smul_eq_of_card_eq_two h2 hPt hQt hZt
  have key : (2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) ^ 2) • Z =
      (((Z * P).trace * (Q * Q).trace - (Z * Q).trace * (P * Q).trace) * (P * Q).trace +
        ((Z * Q).trace * (P * P).trace - (Z * P).trace * (P * Q).trace) * (Q * Q).trace) •
          (P * (P * Q - Q * P) - (P * Q - Q * P) * P) -
      (((Z * P).trace * (Q * Q).trace - (Z * Q).trace * (P * Q).trace) * (P * P).trace +
        ((Z * Q).trace * (P * P).trace - (Z * P).trace * (P * Q).trace) * (P * Q).trace) •
          (Q * (P * Q - Q * P) - (P * Q - Q * P) * Q) -
      ((Z * (P * Q - Q * P)).trace *
        ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2)) • (P * Q - Q * P) := by
    rw [h1, h2', show (2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) ^ 2) • Z =
      (2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2)) •
        (((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) • Z) by rw [smul_smul]; ring_nf, h3]
    module
  have hmem : (2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) ^ 2) • Z ∈ N := by
    rw [key]
    refine hsub _ (hsub _ (hreal _ ?_ _ hU₁) _ (hreal _ ?_ _ hU₂)) _ (hreal _ ?_ _ hWN)
    · simp only [star_add, star_sub, star_mul', hp, hq, hs, hzp, hzq]
    · simp only [star_add, star_sub, star_mul', hp, hq, hs, hzp, hzq]
    · simp only [star_sub, star_mul', star_pow, hp, hq, hs, hzw]
  have hne : (2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 hΔ)
  have hfin := hreal (2 * ((P * P).trace * (Q * Q).trace - (P * Q).trace ^ 2) ^ 2)⁻¹ ?_ _ hmem
  · rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hfin
  · simp only [star_inv₀, star_mul', star_sub, star_pow, hp, hq, hs, star_ofNat]

end JonesRep
