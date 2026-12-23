/-
The fibres of the projective plane over the symmetric matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Plane
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The fibres of the projective plane over the symmetric matrices

The real part of a matrix `z zᴴ`, up to multiples of the identity, determines the vector `z` up to a
phase and complex conjugation.  Every symmetric matrix less zero is such a real part.

## Main definition

* `FurtherProofs.SkeinTriangle.vectorMap`: the double cover in homogeneous coordinates.

## Main results

* `FurtherProofs.SkeinTriangle.coneMap_eq_iff`: the fibres of the double cover.
* `FurtherProofs.SkeinTriangle.exists_coneMap_eq`: all matrices are covered.
* `FurtherProofs.SkeinTriangle.coneMap_mem_cone_iff`: the real points lie over the matrices of
  rank one.
-/

open scoped Manifold ContDiff ComplexConjugate
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing mk mk_eq_mk_iff)
open FurtherProofs.InstantonKnot.Circuit

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The double cover in homogeneous coordinates. -/
def vectorMap (z : Fin 3 → ℂ) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (∑ k, ((‖z k‖ ^ 2 : ℝ) : ℂ) * root k,
    WithLp.toLp 2 fun k => (z (k + 1) * conj (z (k + 2))).re)

/-- A vector has a positive squared length. -/
theorem sum_norm_sq_pos {z : Fin 3 → ℂ} (hz : z ≠ 0) : 0 < ∑ j, ‖z j‖ ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.2 hj) 2⟩

/-- The double cover at the line of a vector. -/
theorem coneMap_mk {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    coneMap (∑ j, ‖z j‖ ^ 2, mk ⟨z, hz⟩) = vectorMap z := by
  have hN := (sum_norm_sq_pos hz).ne'
  have hp (i j : Fin 3) : pairing (mk ⟨z, hz⟩) (i, j) =
      z i * conj (z j) / (∑ j, ‖z j‖ ^ 2 : ℝ) := by
    refine congrArg (z i * conj (z j) / ·) ?_
    push_cast
    exact Finset.sum_congr rfl fun l _ => Complex.mul_conj' _
  refine Prod.ext ?_ (PiLp.ext fun k => ?_)
  · simp only [coneMap, vectorMap, share, hp, Prod.smul_fst, Complex.real_smul, Finset.mul_sum,
      Complex.div_ofReal_re, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hN]
  · simp only [coneMap, vectorMap, hp, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
      Complex.div_ofReal_re]
    exact mul_div_cancel₀ _ hN

/-- Every point comes from a vector. -/
theorem exists_mk_eq {x : ℝ × ProjectivePlane} (hx : 0 < x.1) :
    ∃ (z : Fin 3 → ℂ) (hz : z ≠ 0), (∑ j, ‖z j‖ ^ 2, mk ⟨z, hz⟩) = x := by
  obtain ⟨l, p⟩ := x
  obtain ⟨u, hu, rfl, h⟩ := exists_unit p
  have hl : (√l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hx)
  refine ⟨(√l : ℂ) • u, smul_ne_zero hl hu, Prod.ext ?_ (mk_eq_mk_iff.2 ⟨_, rfl⟩)⟩
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, h, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx.le, mul_one]

/-- The double cover is smooth. -/
theorem contMDiff_coneMap :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞ coneMap := by
  have h1 : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun p => ∑ k, (share k p : ℂ) * root k :=
    contMDiff_finsetSum fun k _ => (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff.comp
      (contMDiff_share k)
  have h2 : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ProjectivePlane =>
      fun k : Fin 3 => (pairing p (k + 1, k + 2)).re :=
    contMDiff_pi_space.2 fun k => Complex.reCLM.contDiff.contMDiff.comp (contMDiff_pairing _ _)
  exact contMDiff_fst.smul ((h1.prodMk_space
    ((PiLp.continuousLinearEquiv 2 ℝ _).symm.contDiff.contMDiff.comp h2)).comp contMDiff_snd)

/-! ### The fibres -/

variable {z w : Fin 3 → ℂ}

private theorem norm_sq_mul_norm_sq (a b : ℂ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 = (a * conj b).re ^ 2 + (a * conj b).im ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The determinant of a matrix of rank two. -/
private theorem det_re_eq_zero (z : Fin 3 → ℂ) : ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 * ‖z 2‖ ^ 2 +
    2 * (z 1 * conj (z 2)).re * (z 2 * conj (z 0)).re * (z 0 * conj (z 1)).re =
    ‖z 0‖ ^ 2 * (z 1 * conj (z 2)).re ^ 2 + ‖z 1‖ ^ 2 * (z 2 * conj (z 0)).re ^ 2 +
    ‖z 2‖ ^ 2 * (z 0 * conj (z 1)).re ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The real part of `z zᴴ` is singular, so no positive multiple of the identity can be added. -/
private theorem le_zero_of_norm_sq_eq_add {c : ℝ} (hz : z ≠ 0) (h : ∀ k, ‖w k‖ ^ 2 = ‖z k‖ ^ 2 + c)
    (h' : ∀ k : Fin 3, (w (k + 1) * conj (w (k + 2))).re = (z (k + 1) * conj (z (k + 2))).re) :
    c ≤ 0 := by
  by_contra! hc
  have h1 := det_re_eq_zero w
  have h3 := sum_norm_sq_pos hz
  rw [Fin.sum_univ_three] at h3
  have e0 : (w 1 * conj (w 2)).re = (z 1 * conj (z 2)).re := h' 0
  have e1 : (w 2 * conj (w 0)).re = (z 2 * conj (z 0)).re := h' 1
  have e2 : (w 0 * conj (w 1)).re = (z 0 * conj (z 1)).re := h' 2
  rw [h, h, h, e0, e1, e2] at h1
  have h4 : c * ((z 1 * conj (z 2)).im ^ 2 + (z 2 * conj (z 0)).im ^ 2 +
      (z 0 * conj (z 1)).im ^ 2) + c ^ 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) + c ^ 3 = 0 := by
    linear_combination h1 - det_re_eq_zero z - c * norm_sq_mul_norm_sq (z 1) (z 2) -
      c * norm_sq_mul_norm_sq (z 2) (z 0) - c * norm_sq_mul_norm_sq (z 0) (z 1)
  exact absurd h4 (by positivity)

/-- The matrix determines the real part of `z zᴴ`. -/
theorem re_eq_of_vectorMap_eq (hz : z ≠ 0) (hw : w ≠ 0) (h : vectorMap z = vectorMap w) :
    (∀ k, ‖z k‖ ^ 2 = ‖w k‖ ^ 2) ∧
      ∀ k : Fin 3, (z (k + 1) * conj (z (k + 2))).re = (w (k + 1) * conj (w (k + 2))).re := by
  have h1 (k : Fin 3) : (z (k + 1) * conj (z (k + 2))).re = (w (k + 1) * conj (w (k + 2))).re :=
    congrArg (fun A : ℂ × EuclideanSpace ℝ (Fin 3) => A.2 k) h
  refine ⟨fun k => ?_, h1⟩
  have h2 (k : Fin 3) := congrArg
    (fun A : ℂ × EuclideanSpace ℝ (Fin 3) => (A.1 * conj (root k : ℂ)).re) h
  simp only [vectorMap, re_sum_mul_conj_root fun j => ‖z j‖ ^ 2,
    re_sum_mul_conj_root fun j => ‖w j‖ ^ 2] at h2
  have h3 := le_zero_of_norm_sq_eq_add (c := (∑ j, ‖w j‖ ^ 2 - ∑ j, ‖z j‖ ^ 2) / 3) hz
    (fun k => by linear_combination -2 / 3 * h2 k) fun k => (h1 k).symm
  have h4 := le_zero_of_norm_sq_eq_add (c := (∑ j, ‖z j‖ ^ 2 - ∑ j, ‖w j‖ ^ 2) / 3) hw
    (fun k => by linear_combination 2 / 3 * h2 k) h1
  have h5 : ∑ j, ‖w j‖ ^ 2 - ∑ j, ‖z j‖ ^ 2 = 0 := by linarith
  linear_combination 2 / 3 * h2 k - 1 / 3 * h5

/-- The products of the imaginary parts of `z zᴴ` are determined by the real parts. -/
private theorem im_mul_im (a b c : ℂ) : (a * conj b).im * (b * conj c).im =
    (a * conj b).re * (b * conj c).re - ‖b‖ ^ 2 * (c * conj a).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem eq_or_eq_neg_of_mul_eq {ι : Type*} {f g : ι → ℝ}
    (h : ∀ i j, f i * f j = g i * g j) : f = g ∨ f = -g := by
  by_cases hg : g = 0
  · exact .inl (funext fun i => by simpa [hg] using h i i)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  refine (mul_self_eq_mul_self_iff.1 (h i i)).imp (fun e => funext fun j => ?_)
    fun e => funext fun j => ?_
  · exact mul_left_cancel₀ hi (by rw [← h, e])
  · exact mul_left_cancel₀ hi (by rw [Pi.neg_apply, mul_neg, ← h, e, neg_mul, neg_neg])

private theorem forall_of_cyclic {P : Fin 3 → Fin 3 → Prop} (h0 : ∀ i, P i i)
    (h1 : ∀ i, P (i + 1) (i + 2)) (hs : ∀ i j, P i j → P j i) (i j : Fin 3) : P i j := by
  fin_cases i <;> fin_cases j
  exacts [h0 0, h1 2, hs _ _ (h1 1), hs _ _ (h1 2), h0 1, h1 0, h1 1, hs _ _ (h1 0), h0 2]

/-- The matrix determines `z zᴴ` up to complex conjugation. -/
theorem mul_conj_eq_or (hz : z ≠ 0) (hw : w ≠ 0) (h : vectorMap z = vectorMap w) :
    (∀ i j, z i * conj (z j) = w i * conj (w j)) ∨
      ∀ i j, z i * conj (z j) = conj (w i) * w j := by
  obtain ⟨h1, h2⟩ := re_eq_of_vectorMap_eq hz hw h
  have h3 : ∀ i j : Fin 3, (z (i + 1) * conj (z (i + 2))).im * (z (j + 1) * conj (z (j + 2))).im =
      (w (i + 1) * conj (w (i + 2))).im * (w (j + 1) * conj (w (j + 2))).im := by
    refine forall_of_cyclic (fun k => ?_) (fun k => ?_) fun i j h => by rw [mul_comm, h, mul_comm]
    · have := norm_sq_mul_norm_sq (z (k + 1)) (z (k + 2))
      rw [h1, h1, h2, norm_sq_mul_norm_sq] at this
      linear_combination -this
    · have e1 : k + 1 + 1 = k + 2 := by decide +revert
      have e2 : k + 1 + 2 = k := by decide +revert
      have e3 : k + 2 + 1 = k := by decide +revert
      have e4 : k + 2 + 2 = k + 1 := by decide +revert
      have h4 := h2 (k + 1)
      have h5 := h2 (k + 2)
      rw [e1, e2] at h4 ⊢
      rw [e3, e4] at h5 ⊢
      rw [im_mul_im, im_mul_im, h4, h5, h2, h1]
  refine (eq_or_eq_neg_of_mul_eq h3).imp (fun e => forall_of_cyclic (fun k => ?_)
    (fun k => Complex.ext (h2 k) (congrFun e k)) fun i j h => ?_)
    fun e => forall_of_cyclic (fun k => ?_) (fun k => Complex.ext ?_ ?_) fun i j h => ?_
  · rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, h1, Complex.ofReal_pow]
  · simpa [mul_comm] using congrArg conj h
  · rw [Complex.mul_conj', Complex.conj_mul', ← Complex.ofReal_pow, h1, Complex.ofReal_pow]
  · rw [h2, ← Complex.conj_re, map_mul, Complex.conj_conj]
  · refine (congrFun e k).trans ?_
    rw [Pi.neg_apply, ← Complex.conj_im, map_mul, Complex.conj_conj]
  · simpa [mul_comm] using congrArg conj h

/-- The line of a vector is determined by the matrix `z zᴴ`. -/
theorem mk_eq_mk_of_mul_conj_eq (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ∀ i j, z i * conj (z j) = w i * conj (w j)) : mk ⟨z, hz⟩ = mk ⟨w, hw⟩ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  have hj' : conj (z j) ≠ 0 := (map_ne_zero _).2 hj
  refine mk_eq_mk_iff.2 ⟨conj (w j) / conj (z j), funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj', h, mul_comm]

/-- Conjugate points have the same image. -/
private theorem coneMap_conjugate (l : ℝ) (p : ProjectivePlane) :
    coneMap (l, conjugate p) = coneMap (l, p) := by
  simp only [coneMap, share_conjugate, pairing_conjugate, Complex.conj_re]

/-- **The fibres of the double cover** are pairs of conjugate points. -/
theorem coneMap_eq_iff {x y : ℝ × ProjectivePlane} (hx : 0 < x.1) (hy : 0 < y.1) :
    coneMap x = coneMap y ↔ x.1 = y.1 ∧ (x.2 = y.2 ∨ x.2 = conjugate y.2) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_mk_eq hx
    obtain ⟨w, hw, rfl⟩ := exists_mk_eq hy
    rw [coneMap_mk, coneMap_mk] at h
    exact ⟨Fintype.sum_congr _ _ (re_eq_of_vectorMap_eq hz hw h).1,
      (mul_conj_eq_or hz hw h).imp (mk_eq_mk_of_mul_conj_eq hz hw) fun h' =>
        mk_eq_mk_of_mul_conj_eq hz (conjugateMap_ne_zero hw) fun i j =>
          (h' i j).trans (congrArg (conj (w i) * ·) (Complex.conj_conj (w j)).symm)⟩
  · obtain ⟨l, p⟩ := x
    obtain ⟨l', p'⟩ := y
    rintro ⟨h, h' | h'⟩
    · exact congrArg coneMap (Prod.ext h h')
    · rw [← coneMap_conjugate l' p']
      exact congrArg coneMap (Prod.ext h h')

/-! ### All matrices are covered -/

/-- A symmetric matrix is, up to a multiple of the identity, the real part of a matrix `z zᴴ`. -/
private theorem exists_re_mul_conj_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    ∃ (z : Fin 3 → ℂ) (c : ℝ), ∀ i j, (z i * conj (z j)).re = A i j - if i = j then c else 0 := by
  obtain ⟨U, l, hU, rfl⟩ : ∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ), U * star U = 1 ∧
      U * Matrix.diagonal l * star U = A :=
    ⟨hA.eigenvectorUnitary, hA.eigenvalues, Unitary.coe_mul_star_self _, hA.spectral_theorem.symm⟩
  obtain ⟨k, hk⟩ := Finite.exists_min l
  have h1 (i j : Fin 3) : (U * Matrix.diagonal l * star U) i j = ∑ m, l m * (U i m * U j m) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h2 (i j : Fin 3) : (if i = j then l k else 0) = ∑ m, l k * (U i m * U j m) := by
    have h3 := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at h3
    rw [← Finset.mul_sum, h3, mul_ite, mul_one, mul_zero]
  refine ⟨fun i => ⟨√(l (k + 1) - l k) * U i (k + 1), √(l (k + 2) - l k) * U i (k + 2)⟩, l k,
    fun i j => ?_⟩
  rw [h1, h2, ← Finset.sum_sub_distrib, sum_eq _ k]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination U i (k + 1) * U j (k + 1) * Real.mul_self_sqrt (sub_nonneg.2 (hk (k + 1))) +
    U i (k + 2) * U j (k + 2) * Real.mul_self_sqrt (sub_nonneg.2 (hk (k + 2)))

/-- All matrices are covered. -/
theorem exists_coneMap_eq {A : ℂ × EuclideanSpace ℝ (Fin 3)} (hA : A ≠ 0) :
    ∃ x : ℝ × ProjectivePlane, 0 < x.1 ∧ coneMap x = A := by
  obtain ⟨z, c, h⟩ := exists_re_mul_conj_eq (A := Matrix.of fun i j : Fin 3 =>
    if i = j then 2 / 3 * (A.1 * conj (root i : ℂ)).re else A.2 (-(i + j))) <|
      Matrix.isHermitian_iff_isSymm.2 <| Matrix.IsSymm.ext fun i j => by
        by_cases h : i = j
        · rw [h]
        · simp only [Matrix.of_apply, if_neg h, if_neg (Ne.symm h), add_comm]
  have h' : vectorMap z = A := by
    refine Prod.ext ?_ (PiLp.ext fun k => ?_)
    · have h1 (k : Fin 3) : ‖z k‖ ^ 2 = 2 / 3 * (A.1 * conj (root k : ℂ)).re - c := by
        have := h k k
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at this
        simpa using this
      simp only [vectorMap, h1, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum, sum_root, sum_re_mul_conj_root_mul]
      norm_num
      rw [← mul_assoc]
      norm_num
    · have e1 : k + 1 ≠ k + 2 := by decide +revert
      have e2 : -(k + 1 + (k + 2)) = k := by decide +revert
      refine (h _ _).trans ?_
      rw [Matrix.of_apply, if_neg e1, if_neg e1, e2, sub_zero]
  have hz : z ≠ 0 := by
    rintro rfl
    refine hA (h'.symm.trans ?_)
    simp [vectorMap]
    rfl
  exact ⟨_, sum_norm_sq_pos hz, (coneMap_mk hz).trans h'⟩

/-! ### The branch set -/

/-- The real points lie over the matrices of rank one. -/
theorem coneMap_mem_cone_iff {x : ℝ × ProjectivePlane} (hx : 0 < x.1) :
    coneMap x ∈ cone ↔ conjugate x.2 = x.2 := by
  obtain ⟨z, hz, rfl⟩ := exists_mk_eq hx
  rw [coneMap_mk]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, hwv⟩ : ∃ w : Fin 3 → ℂ, w ≠ 0 ∧ ∀ i, w i = v i := ⟨fun i => v i, fun h0 => hv
      (PiLp.ext fun i => Complex.ofReal_eq_zero.1 (congrFun h0 i)), fun _ => rfl⟩
    have hc (i) : conj (w i) = w i := by rw [hwv, Complex.conj_ofReal]
    have h' : vectorMap z = vectorMap w := by
      rw [h]
      simp [vectorMap, hwv]
    have h1 (i j) : z i * conj (z j) = w i * w j := by
      rcases mul_conj_eq_or hz hw h' with h | h <;> rw [h, hc]
    refine mk_eq_mk_of_mul_conj_eq (conjugateMap_ne_zero hz) hz fun i j => ?_
    have h2 := congrArg conj (h1 i j)
    rw [map_mul, map_mul, hc, hc, ← h1] at h2
    exact h2
  · obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 ((conjugate_mk hz).symm.trans h)
    have hc (i) : conj (z i) = a * z i := (congrFun ha i).symm
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    have h1 (i) : (((z i * conj (z j)).re : ℝ) : ℂ) = z i * conj (z j) :=
      Complex.conj_eq_iff_re.1 (by rw [map_mul, Complex.conj_conj, hc, hc]; ring)
    obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, ∀ i k, ((v i * v k : ℝ) : ℂ) = z i * conj (z k) := by
      refine ⟨fun i => (z i * conj (z j)).re / ‖z j‖, fun i k => ?_⟩
      have hj' : (‖z j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hj)
      push_cast
      rw [h1, h1, div_mul_div_comm, div_eq_iff (mul_ne_zero hj' hj'), ← sq, ← Complex.mul_conj',
        hc, hc]
      ring
    refine ⟨WithLp.toLp 2 v, fun h0 => hj ?_, Prod.ext ?_ (PiLp.ext fun k => ?_)⟩
    · have h3 := hv j j
      rw [show v j = 0 from congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0, mul_zero,
        Complex.ofReal_zero, Complex.mul_conj', eq_comm, sq_eq_zero_iff, Complex.ofReal_eq_zero,
        norm_eq_zero] at h3
      exact h3
    · have h3 (k) : ((‖z k‖ ^ 2 : ℝ) : ℂ) = (v k : ℂ) ^ 2 := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← hv, Complex.ofReal_mul, sq]
      simp only [vectorMap, h3]
    · exact congrArg Complex.re (hv (k + 1) (k + 2)).symm

end FurtherProofs.SkeinTriangle
