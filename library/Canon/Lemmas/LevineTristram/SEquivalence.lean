/-
The Levine-Tristram form under S-equivalence.
-/
import Canon.Knot.LevineTristram
import Canon.Lemmas.LevineTristram.Realification
import Canon.LinearAlgebra.Matrix.SEquivalence
import Mathlib.Analysis.Complex.Norm

/-!
# The hermitian form `(1 - ω) V + (1 - conj ω) Vᵀ`

For an integer matrix `V` and a unit complex number `ω ≠ 1` the form is hermitian, it is
nonsingular exactly if `det (V - ω Vᵀ) ≠ 0`, and both this condition and the signature of the
form only depend on the S-equivalence class of `V`.

## Main results

* `Matrix.det_ltForm_ne_zero_iff`: nonsingularity.
* `Matrix.IsSEquivalent.det_ltForm_ne_zero_iff`, `Matrix.IsSEquivalent.signature_ltForm_eq`:
  invariance under S-equivalence.
-/

open Complex ComplexConjugate

namespace Matrix

variable {m n : Type*}

/-- The form is hermitian. -/
theorem isHermitian_ltForm (ω : ℂ) (V : Matrix n n ℤ) : (levineTristramForm ω V).IsHermitian := by
  ext i j
  simp [levineTristramForm, add_comm]

/-- Transposing `V` conjugates `ω`. -/
theorem ltForm_transpose (ω : ℂ) (V : Matrix n n ℤ) :
    levineTristramForm ω Vᵀ = levineTristramForm (conj ω) V := by
  ext i j
  simp [levineTristramForm, add_comm]

/-- The form of the negative is the negative of the form. -/
theorem ltForm_neg (ω : ℂ) (V : Matrix n n ℤ) :
    levineTristramForm ω (-V) = -levineTristramForm ω V := by
  ext i j
  simp [levineTristramForm]
  ring

/-- The form of a renamed matrix is the renamed form. -/
theorem ltForm_submatrix (ω : ℂ) (V : Matrix n n ℤ) (e : m → n) :
    levineTristramForm ω (V.submatrix e e) = (levineTristramForm ω V).submatrix e e := by
  ext i j
  simp [levineTristramForm]

/-- The form of an integral congruence is the congruence of the form. -/
theorem ltForm_congr [Fintype n] (ω : ℂ) (V : Matrix n n ℤ) (P : Matrix n m ℤ) :
    levineTristramForm ω (Pᵀ * V * P) =
      (P.map (Int.cast : ℤ → ℂ))ᴴ * levineTristramForm ω V * P.map (Int.cast : ℤ → ℂ) := by
  have hP : (P.map (Int.cast : ℤ → ℂ))ᴴ = Pᵀ.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp
  have hmul : ∀ W : Matrix n n ℤ, (Pᵀ * W * P).map (Int.cast : ℤ → ℂ) =
      Pᵀ.map (Int.cast : ℤ → ℂ) * W.map (Int.cast : ℤ → ℂ) * P.map (Int.cast : ℤ → ℂ) := by
    intro W
    ext i j
    simp [mul_apply]
  have ht : (Pᵀ * V * P)ᵀ = Pᵀ * Vᵀ * P := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [levineTristramForm, levineTristramForm, hP, ht, hmul, hmul, Matrix.mul_add, Matrix.add_mul]
  simp

/-- The form of a block diagonal matrix is block diagonal. -/
theorem ltForm_fromBlocks_zero (ω : ℂ) (V : Matrix m m ℤ) (W : Matrix n n ℤ) :
    levineTristramForm ω (fromBlocks V 0 0 W) =
        fromBlocks (levineTristramForm ω V) 0 0 (levineTristramForm ω W) := by
  ext (i | i) (j | j) <;> simp [levineTristramForm]

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- For `|ω| = 1` the form is `1 - ω` times `V - conj ω Vᵀ`. -/
theorem ltForm_eq_smul {ω : ℂ} (h1 : ‖ω‖ = 1) (V : Matrix n n ℤ) :
    levineTristramForm ω V =
      (1 - ω) • (V.map (Int.cast : ℤ → ℂ) - conj ω • Vᵀ.map (Int.cast : ℤ → ℂ)) := by
  have hω : ω * conj ω = 1 := by rw [Complex.mul_conj', h1]; simp
  ext i j
  simp [levineTristramForm]
  linear_combination -((V j i : ℂ)) * hω

/-- **Nonsingularity of the form.**  For `|ω| = 1`, `ω ≠ 1`, it is nonsingular exactly if
`det (V - ω Vᵀ) ≠ 0`. -/
theorem det_ltForm_ne_zero_iff {ω : ℂ} (h1 : ‖ω‖ = 1) (h : ω ≠ 1) (V : Matrix n n ℤ) :
    (levineTristramForm ω V).det ≠ 0 ↔
      (V.map (Int.cast : ℤ → ℂ) - ω • Vᵀ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  have hconj : (V.map (Int.cast : ℤ → ℂ) - conj ω • Vᵀ.map (Int.cast : ℤ → ℂ)) =
      (starRingEnd ℂ).mapMatrix (V.map (Int.cast : ℤ → ℂ) - ω • Vᵀ.map (Int.cast : ℤ → ℂ)) := by
    ext i j
    simp
  rw [ltForm_eq_smul h1, det_smul, hconj, ← RingHom.map_det, mul_ne_zero_iff, map_ne_zero]
  exact and_iff_right (pow_ne_zero _ (sub_ne_zero.2 h.symm))

/-- The block `[[0, a], [conj a, 0]]` has signature zero. -/
theorem signature_realification_offDiag {a : ℂ} (ha : a ≠ 0) :
    (!![0, a; conj a, 0] : Matrix (Fin 2) (Fin 2) ℂ).realification.signature = 0 := by
  have hh : (!![0, a; conj a, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hd : (!![0, a; conj a, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    simp [det_fin_two, ha]
  refine hh.realification.signature_eq_zero_of_isotropic (det_realification_ne_zero hd)
    (LinearMap.ker ((LinearMap.proj (Sum.inl (1 : Fin 2))).prod (LinearMap.proj (Sum.inr 1))))
    (fun v hv => ?_) ?_
  · have h1 : v (Sum.inl 1) = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hv)
    have h2 : v (Sum.inr 1) = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hv)
    simp [realification, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, h1, h2]
  · set f : (Fin 2 ⊕ Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
      (LinearMap.proj (Sum.inl (1 : Fin 2))).prod (LinearMap.proj (Sum.inr 1))
    have := f.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℝ (LinearMap.range f) ≤ 2 := by
      refine (Submodule.finrank_le _).trans ?_
      simp [Module.finrank_prod]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this ⊢
    omega

/-- An enlargement of `V` by a column keeps nonsingularity of the form and its signature. -/
theorem ltForm_column {ω : ℂ} (h : ω ≠ 1) {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    let W := (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).reindex
      finSumFinEquiv finSumFinEquiv
    ((levineTristramForm ω W).det ≠ 0 ↔ (levineTristramForm ω V).det ≠ 0) ∧
      (levineTristramForm ω W).realification.signature =
          (levineTristramForm ω V).realification.signature := by
  intro W
  have ha : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.2 h.symm
  set D : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 - ω; conj (1 - ω), 0] with hD
  set B : Matrix (Fin n) (Fin 2) ℂ := of fun i j => ![(1 - ω) * (ξ i : ℂ), 0] j with hB
  have hDh : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD]
  have hW : levineTristramForm ω W =
      (fromBlocks (levineTristramForm ω V) B Bᴴ D).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
    have hW' : W = (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    rw [hW', ltForm_submatrix]
    congr 1
    ext (i | i) (j | j)
    · simp [levineTristramForm]
    · fin_cases j <;> simp [levineTristramForm, hB]
    · fin_cases i <;> simp [levineTristramForm, hB]
    · fin_cases i <;> fin_cases j <;> simp [levineTristramForm, hD]
  have hc : (1 : ℂ) - conj ω ≠ 0 := by
    rw [← map_one conj, ← map_sub]
    exact (map_ne_zero _).2 ha
  have hDdet : D.det ≠ 0 := by simp [hD, det_fin_two, ha, hc]
  let : Invertible D := invertibleOfIsUnitDet D hDdet.isUnit
  have hinv : ⅟D = !![0, (conj (1 - ω))⁻¹; (1 - ω)⁻¹, 0] := by
    refine invOf_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hD, mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha, mul_inv_cancel₀ hc]
  have hschur : B * ⅟D * Bᴴ = 0 := by
    rw [hinv]
    ext i j
    simp [hB, mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hW, det_submatrix_equiv_self, det_fromBlocks₂₂, hschur, sub_zero]
    exact ⟨fun h' => (mul_ne_zero_iff.1 h').2, fun h' => mul_ne_zero hDdet h'⟩
  · rw [hW, signature_realification_submatrix_equiv,
      signature_realification_fromBlocks_schur B (isHermitian_ltForm ω V) hDh, hschur, sub_zero,
      hD, signature_realification_offDiag ha, add_zero]

/-- A move of S-equivalence keeps nonsingularity of the form and its signature. -/
theorem IsSEquivalent.Move.ltForm_invariant {ω : ℂ} (h : ω ≠ 1)
    {a b : Σ n, Matrix (Fin n) (Fin n) ℤ} (hab : IsSEquivalent.Move a b) :
    ((levineTristramForm ω b.2).det ≠ 0 ↔ (levineTristramForm ω a.2).det ≠ 0) ∧
      (levineTristramForm ω b.2).realification.signature =
          (levineTristramForm ω a.2).realification.signature := by
  cases hab with
  | congr V P hP =>
    have hu : IsUnit (P.map (Int.cast : ℤ → ℂ)).det := by
      rw [← Int.cast_det]
      exact (Int.castRingHom ℂ).isUnit_map hP
    refine ⟨?_, ?_⟩
    · rw [ltForm_congr, det_mul, det_mul, det_conjTranspose]
      simp [hu.ne_zero]
    · rw [ltForm_congr, signature_realification_congr (isHermitian_ltForm ω V) hu]
  | column V ξ => exact ltForm_column h V ξ
  | row V ξ =>
    have h' : conj ω ≠ 1 := fun e => h (by simpa using congrArg conj e)
    obtain ⟨h1, h2⟩ := ltForm_column h' Vᵀ ξ
    have ht : ((fromBlocks Vᵀ (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).reindex
        finSumFinEquiv finSumFinEquiv)ᵀ =
        (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).reindex
          finSumFinEquiv finSumFinEquiv := by
      rw [transpose_reindex, fromBlocks_transpose]
      congr 2
      · ext i j
        fin_cases i <;> fin_cases j <;> rfl
    have hV : levineTristramForm (conj ω) Vᵀ =
        levineTristramForm ω V := by rw [ltForm_transpose, Complex.conj_conj]
    rw [hV] at h1 h2
    change ((levineTristramForm ω _).det ≠ 0 ↔
        _) ∧ (levineTristramForm ω _).realification.signature = _
    rw [← ht, ltForm_transpose]
    exact ⟨h1, h2⟩

/-- **S-equivalent matrices have nonsingular forms together.** -/
theorem IsSEquivalent.det_ltForm_ne_zero_iff {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (hVW : V.IsSEquivalent W) {ω : ℂ} (h : ω ≠ 1) :
    (levineTristramForm ω V).det ≠ 0 ↔ (levineTristramForm ω W).det ≠ 0 := by
  suffices ∀ a b : Σ n, Matrix (Fin n) (Fin n) ℤ, Relation.EqvGen IsSEquivalent.Move a b →
      ((levineTristramForm ω a.2).det ≠ 0 ↔
          (levineTristramForm ω b.2).det ≠ 0) from this ⟨n, V⟩ ⟨m, W⟩ hVW
  intro a b hab
  induction hab with
  | rel a b hm => exact (hm.ltForm_invariant h).1.symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **S-equivalent matrices have forms of equal signature.** -/
theorem IsSEquivalent.signature_ltForm_eq {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (hVW : V.IsSEquivalent W) {ω : ℂ} (h : ω ≠ 1) :
    (levineTristramForm ω V).realification.signature =
        (levineTristramForm ω W).realification.signature := by
  suffices ∀ a b : Σ n, Matrix (Fin n) (Fin n) ℤ, Relation.EqvGen IsSEquivalent.Move a b →
      (levineTristramForm ω a.2).realification.signature =
          (levineTristramForm ω b.2).realification.signature from
    this ⟨n, V⟩ ⟨m, W⟩ hVW
  intro a b hab
  induction hab with
  | rel a b hm => exact (hm.ltForm_invariant h).2.symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **Isotropic vectors bound the signature of the form.**  If `V` vanishes on a real subspace of
dimension `d`, a nonsingular form of size `n` has signature at most `n - 2 d` in absolute value,
read on its realification, which doubles it. -/
theorem abs_signature_ltForm_le_of_isotropic {ω : ℂ} {V : Matrix n n ℤ}
    (hdet : (levineTristramForm ω V).det ≠ 0) (L : Submodule ℝ (n → ℝ))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ V.map (Int.cast : ℤ → ℝ) *ᵥ y = 0) :
    |(levineTristramForm ω V).realification.signature| ≤
      2 * (Fintype.card n : ℤ) - 4 * Module.finrank ℝ L := by
  let f : L × L →ₗ[ℝ] (n ⊕ n → ℝ) :=
    { toFun := fun p => Sum.elim p.1 p.2
      map_add' := fun p q => by ext (i | i) <;> simp
      map_smul' := fun c p => by ext (i | i) <;> simp }
  have hf : Function.Injective f := fun p q hpq => by
    have h1 := congrArg (fun v => v ∘ Sum.inl) hpq
    have h2 := congrArg (fun v => v ∘ Sum.inr) hpq
    simp [f] at h1 h2
    exact Prod.ext h1 h2
  have h := abs_signature_realification_le_of_isotropic (isHermitian_ltForm ω V) hdet
    (LinearMap.range f) ?_
  · rw [LinearMap.finrank_range_of_inj hf, Module.finrank_prod] at h
    push_cast at h
    linarith
  · rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    set A : Matrix n n ℝ := V.map (Int.cast : ℤ → ℝ)
    have hre : (levineTristramForm ω V).map Complex.re = (1 - ω.re) • (A + Aᵀ) := by
      ext i j
      simp [levineTristramForm, A]
      ring
    have him : (levineTristramForm ω V).map Complex.im = ω.im • (Aᵀ - A) := by
      ext i j
      simp [levineTristramForm, A]
      ring
    have h0 : ∀ u ∈ L, ∀ v ∈ L, u ⬝ᵥ Aᵀ *ᵥ v = 0 := fun u hu v hv => by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      exact hL v hv u hu
    change Sum.elim x y ⬝ᵥ (levineTristramForm ω V).realification *ᵥ Sum.elim x y = 0
    rw [Matrix.realification, hre, him, fromBlocks_mulVec]
    simp [sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, smul_mulVec,
      neg_mulVec, dotProduct_add, hL x hx x hx, hL x hx y hy, hL y hy x hx,
      hL y hy y hy, h0 x hx x hx, h0 x hx y hy, h0 y hy x hx, h0 y hy y hy]

end Matrix
