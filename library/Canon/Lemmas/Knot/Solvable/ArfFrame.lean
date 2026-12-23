/-
Symplectic frames of integer matrices with Arf invariant zero.
-/
import Canon.Knot.Arf
import Canon.Lemmas.AlgebraicConcordance.Integral
import Canon.Lemmas.AlgebraicConcordance.SymplecticPairs
import Canon.Lemmas.LinearAlgebra.IntSymplecticBasis
import Canon.Lemmas.LinearAlgebra.ValueMatrixBasis
import Canon.Lemmas.QuadraticForm.ArfSignedCount
import Canon.Lemmas.QuadraticForm.SignedCountDeterminant

/-!
# Symplectic frames and the Arf invariant

The skew part of an integer matrix `S`, when it is unimodular, has a symplectic frame, and the Arf
invariant of `S` modulo `2` is the sum of the products of the two squares of each pair.  If it
vanishes, `S` is algebraically concordant to a matrix with a frame whose second half has no squares.

## Main results

* `Matrix.exists_symplecticFrame`: the frame.
* `Matrix.isUnit_det_sub_transpose_of_frame`: its existence is equivalent to unimodularity.
* `Knot.IsArfInvariant.seifertMatrixArf_eq_sum_of_frame`: the Arf invariant in a frame.
* `Knot.IsArfInvariant.exists_frame_of_seifertMatrixArf_eq_zero`: the matrix without squares.
-/

open LinearMap.BilinForm Matrix QuadraticForm

namespace Matrix

variable {g r : ℕ}

/-- The standard symplectic matrix is unimodular. -/
private theorem isUnit_det_fromBlocks :
    IsUnit (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).det :=
  isUnit_det_of_right_inverse (B := fromBlocks 0 (-1) 1 0)
    (by simp [fromBlocks_multiply, fromBlocks_one])

/-- **A symplectic frame.**  A unimodular skew part `S - Sᵀ` is standard symplectic in a frame. -/
theorem exists_symplecticFrame {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsUnit (S - Sᵀ).det) :
    ∃ (g : ℕ) (R : Matrix (Fin r) (Fin g ⊕ Fin g) ℤ), r = 2 * g ∧
      Rᵀ * (S - Sᵀ) * R = fromBlocks 0 1 (-1) 0 := by
  have hskew : (S - Sᵀ)ᵀ = -(S - Sᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]
  obtain ⟨g, hg⟩ := (exists_transpose_mul_mul_eq_pairsMatrix_int (S - Sᵀ) hskew hS).1.two_dvd
  let f : Fin g ⊕ Fin g ≃ Fin r := finSumFinEquiv.trans (finCongr (by omega))
  let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 0 1 (-1) 0
  have hJ : Jᵀ = -J := by simp [J, fromBlocks_transpose, fromBlocks_neg]
  obtain ⟨P, -, hP⟩ := exists_transpose_mul_mul_eq_of_skew_unimodular
    (S' := J.submatrix f.symm f.symm) hskew (by rw [transpose_submatrix, hJ, submatrix_neg]; rfl) hS
    (by rw [det_submatrix_equiv_self]; exact isUnit_det_fromBlocks)
  refine ⟨g, P.submatrix id f, hg, ?_⟩
  ext i j
  have h := congrFun (congrFun hP (f i)) (f j)
  rw [submatrix_apply, f.symm_apply_apply, f.symm_apply_apply] at h
  exact h

/-- A matrix with a symplectic frame has a unimodular skew part. -/
theorem isUnit_det_sub_transpose_of_frame {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ}
    {R : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ}
    (hR : Rᵀ * (A - Aᵀ) * R = fromBlocks 0 1 (-1) 0) : IsUnit (A - Aᵀ).det := by
  let f : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  have h := congrArg (fun M => (M.submatrix f f).det) hR
  change ((R.submatrix id f)ᵀ * (A - Aᵀ) * R.submatrix id f).det = _ at h
  rw [det_mul, det_mul, det_submatrix_equiv_self] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (h ▸ isUnit_det_fromBlocks))

end Matrix

namespace Knot.IsArfInvariant

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The values of the bilinear form of a matrix on the columns of a frame. -/
private theorem transpose_mul_mul_apply (A : Matrix ι ι ℤ) (R : Matrix ι κ ℤ) (x y : κ) :
    (Rᵀ * A * R) x y = toBilin' A (R.col x) (R.col y) := by
  rw [toBilin'_apply', Matrix.mul_assoc, mul_apply]
  rfl

/-- The values of the skew part of the bilinear form of a matrix on the columns of a frame. -/
private theorem transpose_mul_sub_mul_apply (A : Matrix ι ι ℤ) (R : Matrix ι κ ℤ) (x y : κ) :
    (Rᵀ * (A - Aᵀ) * R) x y =
      toBilin' A (R.col x) (R.col y) - toBilin' A (R.col y) (R.col x) := by
  rw [← transpose_mul_mul_apply, ← transpose_mul_mul_apply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_apply, show Rᵀ * Aᵀ * R = (Rᵀ * A * R)ᵀ by simp [Matrix.mul_assoc], transpose_apply]

variable [Fintype κ] [DecidableEq κ]

/-- **The Arf invariant in a symplectic frame.**  If `S - Sᵀ` is standard symplectic in the frame
`R`, the Arf invariant of `S` is the sum of the products of the two squares of each pair. -/
theorem seifertMatrixArf_eq_sum_of_frame (S : Matrix ι ι ℤ) (R : Matrix ι (κ ⊕ κ) ℤ)
    (hcard : Fintype.card ι = Fintype.card (κ ⊕ κ))
    (hR : Rᵀ * (S - Sᵀ) * R = fromBlocks 0 1 (-1) 0) :
    seifertMatrixArf S = ((∑ i, (((Rᵀ * S * R) (.inl i) (.inl i) *
      (Rᵀ * S * R) (.inr i) (.inr i) : ℤ) : ZMod 2) : ZMod 2) : WithTop (ZMod 2)) := by
  set Q := toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) with hQ
  set w : κ ⊕ κ → ι → ZMod 2 := fun x i => (R i x : ZMod 2) with hw
  have hQw : ∀ x, Q (w x) = ((Rᵀ * S * R) x x : ℤ) := fun x => by
    rw [transpose_mul_mul_apply, toBilin'_apply']
    exact toQuadraticForm'_map_intCast_apply_intCast S (R.col x)
  have hpolar : ∀ x y, QuadraticMap.polar Q (w x) (w y) =
      ((fromBlocks 0 1 (-1) 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) x y : ZMod 2) := fun x y => by
    have h : w x + w y = fun i => ((R.col x + R.col y) i : ZMod 2) := by
      ext i
      simp [hw]
    rw [QuadraticMap.polar, h, toQuadraticForm'_map_intCast_apply_intCast, ← toBilin'_apply', hQw,
      hQw, ← hR, transpose_mul_sub_mul_apply, transpose_mul_mul_apply, transpose_mul_mul_apply]
    simp only [map_add, LinearMap.add_apply]
    push_cast
    linear_combination (toBilin' S (R.col y) (R.col x) : ZMod 2) *
      (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  obtain ⟨b, hb⟩ := (((Pi.basisFun (ZMod 2) ι).reindex
    (Fintype.equivOfCardEq hcard)).exists_coe_eq_of_isUnit (fun x => Q.polarBilin (w x)) w)
      (isUnit_of_toBlocks₁₁_eq_zero (fun i j => by simp [hpolar])
        (fun i j hij => by simp [hpolar, hij]) fun i => by simp [hpolar])
  have hc := signedCount_of_symplecticBasis Q b (fun i j => by simp [hb, hpolar])
    (fun i j => by simp [hb, hpolar]) (fun i j => by simp [hb, hpolar, one_apply])
  rw [seifertMatrixArf, ← hQ, arfInvariant_eq_signClass, hc, hb]
  simp only [hQw, Int.cast_mul]
  exact signClass_pos_mul_zmodTwoSign (by positivity) _

/-- **A matrix without squares.**  An integer matrix with unimodular skew part and Arf invariant
zero is algebraically concordant to one with a symplectic frame whose second half has no
squares. -/
theorem exists_frame_of_seifertMatrixArf_eq_zero {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsUnit (S - Sᵀ).det) (h : seifertMatrixArf S = 0) :
    ∃ (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
      (R : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ),
      (toBilin' S).IsAlgebraicallyConcordant (toBilin' A) ∧
      Rᵀ * (A - Aᵀ) * R = fromBlocks 0 1 (-1) 0 ∧ ∀ i, (Rᵀ * A * R) (.inr i) (.inr i) = 0 := by
  obtain ⟨g, R, hg, hR⟩ := exists_symplecticFrame hS
  have hJ : ∀ x y, toBilin' S (R.col x) (R.col y) - toBilin' S (R.col y) (R.col x) =
      (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y := fun x y => by
    rw [← transpose_mul_sub_mul_apply, hR]
  -- an even number of the products is odd
  have hodd : ∀ c : ℤ, (c : ZMod 2) = if Odd c then 1 else 0 := fun c => by
    split_ifs with hc
    · exact ZMod.intCast_eq_one_iff_odd.2 hc
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).2 (Int.not_odd_iff_even.1 hc).two_dvd
  have hsum := h.symm.trans (seifertMatrixArf_eq_sum_of_frame S R (by simp; omega) hR)
  rw [← WithTop.coe_zero, WithTop.coe_inj] at hsum
  simp only [hodd, Finset.sum_boole, transpose_mul_mul_apply] at hsum
  obtain ⟨n, hn⟩ := (ZMod.natCast_eq_zero_iff _ 2).1 hsum.symm
  obtain ⟨a, b, haa, hbb, hab, heven⟩ := exists_even_pairs (toBilin' S) n
    (fun i => R.col (.inl i)) (fun i => R.col (.inr i))
    (fun i j => sub_eq_zero.1 (by rw [hJ]; simp)) (fun i j => sub_eq_zero.1 (by rw [hJ]; simp))
    (fun i j => by rw [hJ]; simp [one_apply]) hn
  obtain ⟨X, u, v, hX, huu, hvv, huv, hv⟩ := exists_isMetabolic_frame _ a b haa hbb hab heven
  -- the frame in coordinates
  obtain ⟨e⟩ : Nonempty (((Fin r → ℤ) × ((Fin g → ℤ) × (Fin g → ℤ))) ≃ₗ[ℤ]
    (Fin (2 * (2 * g)) → ℤ)) := ⟨LinearEquiv.ofFinrankEq _ _ (by simp [hg]; omega)⟩
  set W := orthogonalSum (toBilin' S) (-X) with hW
  set A := LinearMap.BilinForm.toMatrix' (W.congr e) with hAdef
  have hA : ∀ x y, toBilin' A (e x) (e y) = W x y := fun x y => by simp [hAdef]
  let t : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  refine ⟨2 * g, A, Matrix.of fun i x => e (Sum.elim (u ∘ t) (v ∘ t) x) i, ?_, ?_, fun i => ?_⟩
  · exact (IsMetabolic.sum (IsAlgebraicallyConcordant.refl (toBilin' S)) hX).of_isometry
      ((LinearEquiv.prodAssoc ℤ _ _ _).trans ((LinearEquiv.refl ℤ _).prodCongr e)) fun x y => by
        simp [hA, hW]
        ring
  · ext x y
    refine (transpose_mul_sub_mul_apply _ _ _ _).trans ?_
    change toBilin' A (e _) (e _) - toBilin' A (e _) (e _) = _
    rw [hA, hA]
    rcases x with i | i <;> rcases y with j | j
    · exact sub_eq_zero.2 (huu _ _)
    · exact (huv _ _).trans (by simp [one_apply])
    · rw [← neg_sub]
      exact (congrArg Neg.neg (huv _ _)).trans (by simp [one_apply, eq_comm])
    · exact sub_eq_zero.2 (hvv _ _)
  · exact (transpose_mul_mul_apply _ _ _ _).trans ((hA _ _).trans (hv _))

end Knot.IsArfInvariant
