/-
The determinant of an algebraically slice knot is a square.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Mathlib.Algebra.Group.Even
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The determinant of an algebraically slice knot

A Seifert matrix that vanishes on a direct summand of half the rank has, in an adapted basis, a
symmetrisation with a vanishing corner block, so its determinant is a square up to sign.  All
Seifert matrices of a knot give the same Laurent polynomial `det (s S - s⁻¹ Sᵀ)`, the
Conway-normalised Alexander polynomial, so the square shows up in every Seifert matrix of an
algebraically slice knot.  For the twist matrices `-1, 1; 0, n` it makes `4 n + 1` a square,
which means that `n = k (k + 1)` for a natural number `k`.

## Main results

* `Knot.natAbs_det_add_transpose_eq_of_isSphereSeifertMatrix`: any two Seifert matrices of a knot
  of the 3-sphere give the same `|det (S + Sᵀ)|`.
* `Knot.IsAlgebraicallySlice.exists_natAbs_det_eq_sq`: for an algebraically slice knot this
  number is a square.
* `Knot.IsAlgebraicallySlice.isSquare_four_mul_add_one`: the twist matrices.
* `Int.isSquare_four_mul_add_one_iff`: the squares of the form `4 n + 1`.
-/

open scoped Manifold Matrix
open Metric

/-- A number `4 n + 1` is a square exactly when `n = k (k + 1)` for a natural number `k`. -/
theorem Int.isSquare_four_mul_add_one_iff (n : ℤ) :
    IsSquare (4 * n + 1) ↔ ∃ k : ℕ, n = (k : ℤ) * (k + 1) := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨j, hj | hj⟩ := Int.even_or_odd' r
    · exfalso
      subst hj
      ring_nf at hr
      omega
    subst hj
    have hn : n = j * (j + 1) := by nlinarith
    rcases le_or_gt 0 j with h | h
    · exact ⟨j.toNat, by rw [Int.toNat_of_nonneg h]; exact hn⟩
    · exact ⟨(-j - 1).toNat, by rw [Int.toNat_of_nonneg (by omega), hn]; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k + 1, by ring⟩

/-- A symmetric integer matrix whose corner block, of half the size, vanishes has determinant a
square up to sign. -/
theorem Matrix.exists_natAbs_det_fromBlocks_zero_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B D : Matrix ι ι ℤ) : ∃ d : ℕ, (Matrix.fromBlocks 0 B Bᵀ D).det.natAbs = d ^ 2 := by
  refine ⟨B.det.natAbs, ?_⟩
  have h : Matrix.fromBlocks 0 B Bᵀ D * Matrix.fromBlocks 0 1 1 0 =
      Matrix.fromBlocks B 0 D Bᵀ := by simp [Matrix.fromBlocks_multiply]
  have hswap : IsUnit
      (Matrix.fromBlocks (0 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ) 0).det :=
    IsUnit.of_mul_eq_one
      (Matrix.fromBlocks (0 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ) 0).det <| by
      rw [← Matrix.det_mul, Matrix.fromBlocks_multiply]
      simp
  have key := congrArg (fun A => (Matrix.det A).natAbs) h
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Int.natAbs_mul,
    Int.isUnit_iff_natAbs_eq.1 hswap, mul_one] at key
  rw [key, sq]

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every Seifert matrix of a knot of the 3-sphere is congruent to one that computes the
Conway-normalised Alexander polynomial, and hence computes it itself. -/
theorem exists_det_seifert_eq_mapDomain {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix K S) :
    (∃ Δ : LaurentPolynomial ℤ, Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧
        Alexander.IsConwayNormalized Δ) ∧
      ∀ Δ : LaurentPolynomial ℤ, Alexander.IsAlexanderPolynomial ↥K.complement Δ →
        Alexander.IsConwayNormalized Δ →
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
            (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
              S.transpose.map LaurentPolynomial.C).det := by
  obtain ⟨k, F, ν, hk, ⟨hF, hν, hunit, ho⟩, a, S₀, P, hsm, hb, hS₀, hP, rfl⟩ := hS
  have h := Alexander.conwayNormalized_eq_det_of_isSeifertMatrix K k hk.symm S₀
    (isSeifertMatrix_of_curves hF hν hunit ho hsm hb hS₀)
  have hsq : P.transpose.det ^ 2 = 1 := by
    rw [Matrix.det_transpose, ← Int.natAbs_sq, Int.isUnit_iff_natAbs_eq.1 hP]
    norm_num
  have key := Matrix.det_seifert_congr P.transpose S₀
  rw [Matrix.transpose_transpose, hsq, map_one, one_mul] at key
  rw [key]
  exact h

/-- Any two Seifert matrices of a knot of the 3-sphere give the same `|det (S + Sᵀ)|`. -/
theorem natAbs_det_add_transpose_eq_of_isSphereSeifertMatrix {r r' : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSphereSeifertMatrix K S) (hS' : IsSphereSeifertMatrix K S') :
    (S + Sᵀ).det.natAbs = (S' + S'ᵀ).det.natAbs := by
  obtain ⟨⟨Δ, hΔ, hn⟩, h⟩ := exists_det_seifert_eq_mapDomain hS
  have e := (h Δ hΔ hn).symm.trans ((exists_det_seifert_eq_mapDomain hS').2 Δ hΔ hn)
  have eval : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ),
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero)
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • A.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            Aᵀ.map LaurentPolynomial.C).det‖ = ((A + Aᵀ).det.natAbs : ℝ) := by
    intro m A
    have hmat : (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 Complex.I Complex.I_ne_zero)).mapMatrix
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • A.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • Aᵀ.map LaurentPolynomial.C) =
        Complex.I • (A + Aᵀ).map (Int.castRingHom ℂ) := by
      ext i j
      simp
      ring
    rw [RingHom.map_det, hmat, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, eq_intCast, Complex.norm_intCast,
      Nat.cast_natAbs, Int.cast_abs]
  have := congrArg (fun p => ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 Complex.I Complex.I_ne_zero) p‖) e
  simp only [eval] at this
  exact_mod_cast this

/-- **The determinant of an algebraically slice knot is a square.**  For every Seifert matrix
`S` of an algebraically slice knot, `|det (S + Sᵀ)|` is a square. -/
theorem IsAlgebraicallySlice.exists_natAbs_det_eq_sq (h : IsAlgebraicallySlice K) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix K S) :
    ∃ d : ℕ, (S + Sᵀ).det.natAbs = d ^ 2 := by
  obtain ⟨g, V, hV, M, N, hMN, hM, hzero⟩ := h
  rw [natAbs_det_add_transpose_eq_of_isSphereSeifertMatrix hS hV]
  have hN : Module.finrank ℤ N = g := by
    have h := (Submodule.prodEquivOfIsCompl M N hMN).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h
    omega
  let b : Module.Basis (Fin g ⊕ Fin g) ℤ (Fin (2 * g) → ℤ) :=
    ((Module.finBasisOfFinrankEq ℤ M hM).prod (Module.finBasisOfFinrankEq ℤ N hN)).map
      (Submodule.prodEquivOfIsCompl M N hMN)
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  let Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    ((Pi.basisFun ℤ (Fin (2 * g))).toMatrix b).submatrix e id
  have hQ : Q.det.natAbs = 1 := by
    have hb : (Pi.basisFun ℤ (Fin (2 * g))).toMatrix (b.reindex e) *
        (b.reindex e).toMatrix (Pi.basisFun ℤ (Fin (2 * g))) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip _ _
    have hu := Int.isUnit_iff_natAbs_eq.1 (Matrix.isUnit_det_of_right_inverse hb)
    rw [← Matrix.det_submatrix_equiv_self e] at hu
    convert hu using 3
    ext i j
    simp [Q, Module.Basis.toMatrix_apply]
  set W := Qᵀ * ((V + Vᵀ).submatrix e e) * Q with hW
  have hdet : W.det.natAbs = (V + Vᵀ).det.natAbs := by
    simp [hW, Int.natAbs_mul, hQ, Matrix.det_submatrix_equiv_self]
  have hsym : Wᵀ = W := by
    simp only [hW, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_submatrix,
      Matrix.transpose_add, add_comm Vᵀ V, Matrix.mul_assoc]
  have hentry : ∀ i j, W i j = b i ⬝ᵥ V *ᵥ b j + b j ⬝ᵥ V *ᵥ b i := by
    intro i j
    have h1 : W i j = b i ⬝ᵥ (V + Vᵀ) *ᵥ b j := by
      simp only [hW, Q, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        Module.Basis.toMatrix_apply, Pi.basisFun_repr, id, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
      ring
    rw [h1, Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose,
      dotProduct_comm (b i) (b j ᵥ* V), ← Matrix.dotProduct_mulVec]
  have hmem : ∀ i, b (Sum.inl i) ∈ M := fun i => by simp [b]
  have h11 : W.toBlocks₁₁ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₁, hentry, hzero _ (hmem i) _ (hmem j), hzero _ (hmem j) _ (hmem i)]
  have h21 : W.toBlocks₂₁ = W.toBlocks₁₂ᵀ := by
    ext i j
    exact (congrFun₂ hsym (Sum.inr i) (Sum.inl j)).symm
  obtain ⟨d, hd⟩ :=
    Matrix.exists_natAbs_det_fromBlocks_zero_eq_sq W.toBlocks₁₂ W.toBlocks₂₂
  refine ⟨d, ?_⟩
  rw [← hdet, ← hd, ← h21, ← h11, Matrix.fromBlocks_toBlocks]

/-- An algebraically slice knot with the Seifert matrix `-1, 1; 0, n` has `4 n + 1` a square. -/
theorem IsAlgebraicallySlice.isSquare_four_mul_add_one (h : IsAlgebraicallySlice K) {n : ℤ}
    (hS : IsSphereSeifertMatrix K !![-1, 1; 0, n]) : IsSquare (4 * n + 1) := by
  obtain ⟨d, hd⟩ := h.exists_natAbs_det_eq_sq hS
  have e : (!![-1, 1; 0, n] + (!![-1, 1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det =
      -(4 * n + 1) := by
    simp [Matrix.det_fin_two]
    ring
  rw [e, Int.natAbs_neg] at hd
  rcases Int.natAbs_eq (4 * n + 1) with h1 | h1 <;> rw [hd] at h1 <;> push_cast at h1
  · exact ⟨d, by rw [h1, sq]⟩
  · exfalso
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' d <;> subst hj <;> push_cast at h1 <;> ring_nf at h1 <;>
      omega

/-- A knot with the Seifert matrix `-1, 1; 0, n`, where `4 n + 1` is a square, is algebraically
slice: with `n = k (k + 1)` the vector `(k + 1, 1)` spans a metabolizer. -/
theorem isAlgebraicallySlice_of_isSquare_four_mul_add_one {n : ℤ}
    (hS : IsSphereSeifertMatrix K !![-1, 1; 0, n]) (hn : IsSquare (4 * n + 1)) :
    IsAlgebraicallySlice K := by
  obtain ⟨k, rfl⟩ := (Int.isSquare_four_mul_add_one_iff n).1 hn
  let v : Fin (2 * 1) → ℤ := ![(k : ℤ) + 1, 1]
  let w : Fin (2 * 1) → ℤ := ![1, 0]
  refine ⟨1, !![-1, 1; 0, (k : ℤ) * (k + 1)], hS, ℤ ∙ v, ℤ ∙ w, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx'
    have h1 := congrFun hc 1
    simp [v, w] at h1
    simp [← h1]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have e : x 1 • v + (x 0 - x 1 * ((k : ℤ) + 1)) • w = x := by
      ext i
      fin_cases i
      · simp [v, w]
      · simp [v, w]
    exact e ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  · have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h 1
    exact ((LinearEquiv.toSpanNonzeroSingleton ℤ _ v hv).symm.finrank_eq).trans
      (Module.finrank_self ℤ)
  · rintro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

end Knot
