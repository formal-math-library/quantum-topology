/-
Frames of the negative directions of a symmetric bilinear form.
-/
import Canon.Lemmas.Links2.FramedFunction.Frame
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Frames of the negative directions of a form

A frame of a symmetric bilinear form is a list of orthogonal vectors on which the form has the value
`-2`. It spans the negative directions exactly if the form is not negative on the vectors orthogonal
to it.

## Main results

* `Published2.Links.CobordismGeneral.sigNeg_eq_iff`: the index of a form with a frame.
* `Published2.Links.CobordismGeneral.exists_minors_pos`: matrices with positive leading minors.
* `Published2.Links.CobordismGeneral.exists_eigenbasis`: eigenvectors in an invariant subspace.
-/

open Module

namespace Published2.Links.CobordismGeneral

open FramedFunction (linearIndependent_of_frame)

section Form

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} {k : ℕ}
  {v : Fin k → V}

/-- The values of a form on a combination of the vectors of a frame. -/
theorem form_sum (hv : ∀ i j, B (v i) (v j) = if i = j then -2 else 0) (c : Fin k → ℝ) (i : Fin k) :
    B (v i) (∑ j, c j • v j) = -2 * c i := by
  simp [map_sum, hv, mul_comm]

variable [FiniteDimensional ℝ V]

/-- A form with a frame of `k` vectors has at least `k` negative directions. -/
theorem le_sigNeg (hv : ∀ i j, B (v i) (v j) = if i = j then -2 else 0) :
    k ≤ sigNeg (LinearMap.BilinMap.toQuadraticMap B.toLinearMap₁₂) := by
  have h1 := finrank_span_eq_card (linearIndependent_of_frame hv)
  rw [Fintype.card_fin] at h1
  refine h1.symm.trans_le (le_sigNeg_of_negDef _ fun x hx => ?_)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 x.2
  have h2 : B x x = -2 * ∑ i, c i ^ 2 := by
    have h (i) : B (v i) x = -2 * c i := hc ▸ form_sum hv c i
    nth_rw 1 [← hc]
    rw [map_sum, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_apply, h, smul_eq_mul]
    ring
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (by simp [← hc, h]))
  have h3 : 0 < ∑ i, c i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, by positivity⟩
  have h4 : 0 < -B x x := by linarith
  simpa using h4

/-- A form with a frame of `k` vectors has the index `k` exactly if it is not negative on the
vectors orthogonal to the frame. -/
theorem sigNeg_eq_iff (hB : ∀ u w, B u w = B w u)
    (hv : ∀ i j, B (v i) (v j) = if i = j then -2 else 0) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap B.toLinearMap₁₂) = k ↔
      ∀ u, (∀ i, B (v i) u = 0) → 0 ≤ B u u := by
  constructor
  · intro hk u hu
    by_contra! h
    have h1 : 0 < 2 / -B u u := div_pos two_pos (neg_pos.2 h)
    have h2 := le_sigNeg (B := B) (v := (Fin.snoc v (√(2 / -B u u) • u) : Fin (k + 1) → V)) <| by
      refine Fin.lastCases (Fin.lastCases ?_ fun j => ?_) fun i => Fin.lastCases ?_ fun j => ?_
      · simp only [Fin.snoc_last, map_smul, smul_apply, smul_eq_mul, if_true]
        rw [← mul_assoc, Real.mul_self_sqrt h1.le]
        have := h.ne
        field_simp
      · simp [hB u, hu, (Fin.castSucc_lt_last j).ne']
      · simp [hu, (Fin.castSucc_lt_last i).ne]
      · simp [hv]
    omega
  · intro h
    refine le_antisymm ?_ (le_sigNeg hv)
    obtain ⟨W, hW, hW'⟩ := exists_finrank_eq_sigNeg_and_negDef
      (LinearMap.BilinMap.toQuadraticMap B.toLinearMap₁₂)
    rw [← hW]
    by_contra! hlt
    let g : W →ₗ[ℝ] Fin k → ℝ := (LinearMap.pi fun i => (B (v i)).toLinearMap) ∘ₗ W.subtype
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := g) (by rwa [finrank_fin_fun]))
    have h1 := h x fun i => congrFun (LinearMap.mem_ker.1 hx) i
    have h2 := hW' x hx0
    simp at h2
    linarith

omit [FiniteDimensional ℝ V] in
/-- A vector on which a form vanishes is in the kernel, if the form is not negative on the vectors
orthogonal to a frame, of which it is one. -/
theorem form_eq_zero (hB : ∀ u w, B u w = B w u)
    (hv : ∀ i j, B (v i) (v j) = if i = j then -2 else 0)
    (h : ∀ u, (∀ i, B (v i) u = 0) → 0 ≤ B u u) {u : V} (hu : ∀ i, B (v i) u = 0)
    (h0 : B u u = 0) (w : V) : B u w = 0 := by
  set w' := w + ∑ i, (B (v i) w / 2) • v i with hw'
  have h1 (i) : B (v i) w' = 0 := by
    rw [hw', map_add, form_sum hv]
    ring
  have h2 : B u w' = B u w := by
    simp [hw', map_sum, hB u (v _), hu]
  have h3 := discrim_le_zero (a := B w' w') (b := 2 * B u w') (c := 0) fun t => by
    have h4 := h (u + t • w') fun i => by simp [hu, h1]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0, hB w' u] at h4
    linarith
  rw [discrim] at h3
  rw [← h2]
  nlinarith

end Form

section Matrix

open Matrix

/-- An invertible matrix has positive leading minors after a permutation of its columns and changes
of their signs. -/
theorem exists_minors_pos : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ), A.det ≠ 0 →
    ∃ (σ : Fin k → Fin k) (t : Fin k → ℝ), Function.Injective σ ∧ (∀ j, t j * t j = 1) ∧
      ∀ (m : ℕ) (h : m ≤ k), 0 < (of fun i j : Fin m =>
        t (j.castLE h) * A (i.castLE h) (σ (j.castLE h))).det
  | 0, A, _ => ⟨id, 1, Function.injective_id, fun j => j.elim0, fun m h => by
      obtain rfl : m = 0 := by omega
      simp⟩
  | k + 1, A, hA => by
    obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), (A.submatrix Fin.castSucc j.succAbove).det ≠ 0 := by
      by_contra! h
      refine hA ?_
      rw [det_succ_row A (Fin.last k)]
      exact Finset.sum_eq_zero fun j _ => by rw [Fin.succAbove_last, h, mul_zero]
    obtain ⟨σ, t, hσ, ht, hm⟩ := exists_minors_pos _ hj
    set τ : Fin (k + 1) → Fin (k + 1) := Fin.snoc (fun i => j.succAbove (σ i)) j
    have h1 : Function.Injective τ := by
      refine Fin.snoc_injective_iff.2 ⟨Fin.succAbove_right_injective.comp hσ, ?_⟩
      rintro ⟨i, hi⟩
      exact Fin.succAbove_ne j _ hi
    have h2 (s : Fin (k + 1) → ℝ) : (of fun i l => s l * A i (τ l)).det =
        (∏ l, s l) * (A.submatrix id τ).det := det_mul_row s (A.submatrix id τ)
    have h3 : (A.submatrix id τ).det ≠ 0 := by
      have h := det_permute' (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 h1)) A
      refine h.trans_ne (mul_ne_zero ?_ hA)
      exact_mod_cast (Units.ne_zero _ : ((Equiv.Perm.sign _ : ℤˣ) : ℤ) ≠ 0)
    have h4 : (∏ l, t l) * (A.submatrix id τ).det ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => left_ne_zero_of_mul_eq_one (ht l)) h3
    obtain ⟨ε, hε, h5⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * ((∏ l, t l) * (A.submatrix id τ).det) := by
      rcases lt_or_gt_of_ne h4 with h | h
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, one_mul 1, by linarith⟩
    refine ⟨τ, Fin.snoc t ε, h1, Fin.lastCases (by simpa using hε) (by simpa using ht),
      fun m hmk => ?_⟩
    rcases hmk.lt_or_eq with h | rfl
    · have e (l : Fin m) : l.castLE hmk = (l.castLE (Nat.lt_succ_iff.1 h)).castSucc := rfl
      simpa only [e, τ, Fin.snoc_castSucc, submatrix_apply] using hm m (Nat.lt_succ_iff.1 h)
    · change 0 < (of fun i l => (Fin.snoc t ε : Fin (k + 1) → ℝ) l * A i (τ l)).det
      rw [h2, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      linarith

/-- A symmetric matrix has an orthonormal basis of eigenvectors in every invariant subspace. -/
theorem exists_eigenbasis {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H)
    {N : Submodule ℝ (Fin n → ℝ)} (hN : ∀ u ∈ N, H *ᵥ u ∈ N) (hk : Module.finrank ℝ N = k) :
    ∃ (e : Fin k → Fin n → ℝ) (μ : Fin k → ℝ), (∀ i, e i ∈ N) ∧
      (∀ u ∈ N, (∀ i, e i ⬝ᵥ u = 0) → u = 0) ∧
      (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧ ∀ i, H *ᵥ e i = μ i • e i := by
  let L := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have h1 : H.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.2 ((conjTranspose_eq_transpose_of_trivial H).trans hH)
  have h2 : ∀ u ∈ N.comap L.toLinearMap, H.toEuclideanLin u ∈ N.comap L.toLinearMap :=
    fun u hu => hN _ hu
  have h3 : Module.finrank ℝ (N.comap L.toLinearMap) = k := by
    rw [← hk]
    exact (L.submoduleMap (N.comap L.toLinearMap)).finrank_eq.trans (by
      rw [Submodule.map_comap_eq_of_surjective L.surjective])
  have h4 := h1.restrict_invariant h2
  refine ⟨fun i => L (h4.eigenvectorBasis h3 i), h4.eigenvalues h3, fun i =>
    (h4.eigenvectorBasis h3 i).2, fun u hu h => ?_, fun i j => ?_, fun i => ?_⟩
  · have h5 := (h4.eigenvectorBasis h3).sum_repr' ⟨L.symm u, hu⟩
    rw [Finset.sum_eq_zero fun i _ => ?_] at h5
    · exact congrArg (fun x => L (Subtype.val x)) h5.symm
    · rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact smul_eq_zero_of_left (h i) _
  · have h := orthonormal_iff_ite.1 (h4.eigenvectorBasis h3).orthonormal i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  · have h := congrArg (fun x => L (Subtype.val x)) (h4.apply_eigenvectorBasis h3 i)
    exact h

/-- The matrix of the values of covectors on vectors, applied to coefficients. -/
theorem of_dotProduct_mulVec {m n : ℕ} (l v : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (i : Fin m) :
    ((of fun i j => l i ⬝ᵥ v j) *ᵥ c) i = l i ⬝ᵥ ∑ j, c j • v j := by
  simp [mulVec_eq_sum, dotProduct_sum]

/-- The last coefficient of the solution of a linear system. -/
theorem det_mul_last {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {c : Fin (k + 1) → ℝ}
    (hc : A *ᵥ c = Pi.single (Fin.last k) 1) :
    A.det * c (Fin.last k) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  have h := congrFun (congrArg (A.adjugate *ᵥ ·) hc) (Fin.last k)
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single_one, col_apply, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last] at h
  rw [h, ← two_mul, pow_mul]
  norm_num

end Matrix

end Published2.Links.CobordismGeneral
