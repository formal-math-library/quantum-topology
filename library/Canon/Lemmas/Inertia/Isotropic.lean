/-
Nondegenerate symmetric matrices with a large isotropic subspace.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Isotropic subspaces and the signature

A nondegenerate real symmetric matrix with an isotropic subspace of at least half its size has
signature `0`: a definite subspace meets an isotropic one only in `0`.  Applied to `M ⊕ -M'`
this says that two nondegenerate forms have the same signature as soon as some subspace, of at
least half the total dimension, of pairs `(x, y)` satisfies `M x x = M' y y`.

## Main results

* `Matrix.IsHermitian.signature_eq_zero_of_isotropic`.
* `Matrix.signature_eq_of_isotropic_pairs`.
* `Matrix.signature_eq_of_block_projection`: the application to a block matrix.
-/

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The positive inertia of a symmetric matrix is at most the codimension of an isotropic
subspace. -/
theorem IsHermitian.posInertia_add_finrank_le_of_isotropic {B : Matrix n n ℝ}
    (hB : B.IsHermitian) (L : Submodule ℝ (n → ℝ)) (hL : ∀ v ∈ L, v ⬝ᵥ B *ᵥ v = 0) :
    B.posInertia + Module.finrank ℝ L ≤ Fintype.card n := by
  obtain ⟨W, hdim, hW⟩ := hB.exists_finrank_eq_posInertia
  have hdisj : W ⊓ L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvW, hvL⟩
    by_contra hne
    exact (hW v hvW hne).ne' (hL v hvL)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W L
  rw [hdisj, finrank_bot, add_zero, hdim] at h1
  have h2 := (W ⊔ L).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- A symmetric matrix with nonzero determinant that vanishes on a subspace of at least half its
size has signature `0`. -/
theorem IsHermitian.signature_eq_zero_of_isotropic {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hdet : B.det ≠ 0) (L : Submodule ℝ (n → ℝ)) (hL : ∀ v ∈ L, v ⬝ᵥ B *ᵥ v = 0)
    (hhalf : Fintype.card n ≤ 2 * Module.finrank ℝ L) : B.signature = 0 := by
  have hp := hB.posInertia_add_finrank_le_of_isotropic L hL
  have hn := hB.neg.posInertia_add_finrank_le_of_isotropic L fun v hv => by
    rw [neg_mulVec, dotProduct_neg, hL v hv, neg_zero]
  rw [← negInertia_eq_posInertia_neg] at hn
  have hsum := posInertia_add_negInertia_eq_card_of_det_ne_zero hB hdet
  unfold signature
  omega

/-- Two symmetric matrices `A`, `D` with nonzero determinant have the same signature if a
subspace of at least half the total dimension consists of pairs of vectors on which they take
equal values. -/
theorem signature_eq_of_isotropic_pairs {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAdet : A.det ≠ 0) (hDdet : D.det ≠ 0)
    (L : Submodule ℝ (n ⊕ m → ℝ))
    (hL : ∀ v ∈ L, (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) = (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr))
    (hhalf : Fintype.card n + Fintype.card m ≤ 2 * Module.finrank ℝ L) :
    A.signature = D.signature := by
  have hB : (fromBlocks A 0 0 (-D)).IsHermitian := hA.fromBlocks (by simp) hD.neg
  have hdet : (fromBlocks A 0 0 (-D)).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂, det_neg]
    exact mul_ne_zero hAdet (mul_ne_zero (pow_ne_zero _ (by norm_num)) hDdet)
  have h0 := hB.signature_eq_zero_of_isotropic hdet L (fun v hv => by
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y :=
      ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
    have h := hL _ hv
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
    simp [fromBlocks_mulVec, neg_mulVec, h]) (by rwa [Fintype.card_sum])
  unfold signature at h0 ⊢
  rw [posInertia_fromBlocks_zero, negInertia_fromBlocks_zero, ← negInertia_eq_posInertia_neg,
    ← posInertia_eq_negInertia_neg] at h0
  omega

/-- If the block matrix `Q` of `S`, `X`, `Xᵀ`, `S'` admits `Y` with `Q Y = Q` and `Qᵀ Y = 0`,
then `S + Sᵀ` and `S' + S'ᵀ`, when of nonzero determinant, have the same signature: the space is
the sum of the kernels of `Q` and `Qᵀ`, and on each the two quadratic forms agree. -/
theorem signature_eq_of_block_projection (S : Matrix n n ℤ) (S' : Matrix m m ℤ)
    (X : Matrix n m ℤ) (Y : Matrix (n ⊕ m) (n ⊕ m) ℤ)
    (h1 : fromBlocks S X Xᵀ S' * Y = fromBlocks S X Xᵀ S')
    (h2 : (fromBlocks S X Xᵀ S')ᵀ * Y = 0)
    (hd : (S + Sᵀ).det ≠ 0) (hd' : (S' + S'ᵀ).det ≠ 0) :
    ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature =
      ((S' + S'ᵀ).map (Int.cast : ℤ → ℝ)).signature := by
  set A := S.map (Int.cast : ℤ → ℝ)
  set A' := S'.map (Int.cast : ℤ → ℝ)
  set Z := X.map (Int.cast : ℤ → ℝ)
  set R := Y.map (Int.cast : ℤ → ℝ)
  set P := fromBlocks A Z Zᵀ A'
  have hcast : (fromBlocks S X Xᵀ S').map (Int.cast : ℤ → ℝ) = P := by
    simp [P, A, A', Z, fromBlocks_map, transpose_map]
  have hP : P * R = P := by
    rw [← hcast]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (congrArg (fun M => M.map (Int.castRingHom ℝ)) h1)
  have hPt : Pᵀ * R = 0 := by
    rw [← hcast]
    rw [← transpose_map]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans ?_
    rw [h2]
    simp
  have hsum : (S + Sᵀ).map (Int.cast : ℤ → ℝ) = A + Aᵀ := by
    simp [A, Matrix.map_add, transpose_map]
  have hsum' : (S' + S'ᵀ).map (Int.cast : ℤ → ℝ) = A' + A'ᵀ := by
    simp [A', Matrix.map_add, transpose_map]
  have hdet : (A + Aᵀ).det ≠ 0 := by
    rw [← hsum]
    refine fun h0 => hd ?_
    have h1 := (Int.castRingHom ℝ).map_det (S + Sᵀ)
    rw [RingHom.mapMatrix_apply, Int.coe_castRingHom, h0] at h1
    exact Int.cast_eq_zero.1 h1
  have hdet' : (A' + A'ᵀ).det ≠ 0 := by
    rw [← hsum']
    refine fun h0 => hd' ?_
    have h1 := (Int.castRingHom ℝ).map_det (S' + S'ᵀ)
    rw [RingHom.mapMatrix_apply, Int.coe_castRingHom, h0] at h1
    exact Int.cast_eq_zero.1 h1
  rw [hsum, hsum']
  -- the quadratic form of each of the two kernels
  have key : ∀ (M : Matrix (n ⊕ m) (n ⊕ m) ℝ) (B : Matrix n n ℝ) (B' : Matrix m m ℝ),
      M = fromBlocks B Z Zᵀ B' → B + Bᵀ = A + Aᵀ → B' + B'ᵀ = A' + A'ᵀ →
      ∀ v ∈ LinearMap.ker M.mulVecLin, (v ∘ Sum.inl) ⬝ᵥ (A + Aᵀ) *ᵥ (v ∘ Sum.inl) =
        (v ∘ Sum.inr) ⬝ᵥ (A' + A'ᵀ) *ᵥ (v ∘ Sum.inr) := by
    rintro M B B' rfl e e' v hv
    rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec] at hv
    set x := v ∘ Sum.inl
    set y := v ∘ Sum.inr
    have hx : B *ᵥ x + Z *ᵥ y = 0 := funext fun i => congrFun hv (Sum.inl i)
    have hy : Zᵀ *ᵥ x + B' *ᵥ y = 0 := funext fun i => congrFun hv (Sum.inr i)
    have hx' := congrArg (x ⬝ᵥ ·) hx
    have hy' := congrArg (y ⬝ᵥ ·) hy
    simp only [dotProduct_add, dotProduct_zero] at hx' hy'
    have hZ : y ⬝ᵥ Zᵀ *ᵥ x = x ⬝ᵥ Z *ᵥ y := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    have hB : x ⬝ᵥ Bᵀ *ᵥ x = x ⬝ᵥ B *ᵥ x := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    have hB' : y ⬝ᵥ B'ᵀ *ᵥ y = y ⬝ᵥ B' *ᵥ y := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [← e, ← e', add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hB, hB']
    rw [hZ] at hy'
    linarith
  have hPtb : Pᵀ = fromBlocks Aᵀ Z Zᵀ A'ᵀ := by
    simp [P, fromBlocks_transpose]
  -- the whole space is the sum of the two kernels
  have hcover : LinearMap.ker P.mulVecLin ⊔ LinearMap.ker Pᵀ.mulVecLin = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup.2
      ⟨v - R *ᵥ v, ?_, R *ᵥ v, ?_, sub_add_cancel _ _⟩
    · rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hP, sub_self]
    · rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hPt, zero_mulVec]
  have hdim := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.ker P.mulVecLin)
    (LinearMap.ker Pᵀ.mulVecLin)
  rw [hcover, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hdim
  have hA := isHermitian_add_transpose_self A
  have hA' := isHermitian_add_transpose_self A'
  rcases le_total (Module.finrank ℝ (LinearMap.ker P.mulVecLin))
      (Module.finrank ℝ (LinearMap.ker Pᵀ.mulVecLin)) with hle | hle
  · exact signature_eq_of_isotropic_pairs hA hA' hdet hdet' _
      (key _ Aᵀ A'ᵀ hPtb (by rw [transpose_transpose, add_comm])
        (by rw [transpose_transpose, add_comm])) (by omega)
  · exact signature_eq_of_isotropic_pairs hA hA' hdet hdet' (LinearMap.ker P.mulVecLin)
      (key _ A A' rfl rfl rfl) (by omega)

end Matrix
