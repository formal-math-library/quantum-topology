/-
The points over the slice lie on the trinion of `SL₃`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Model
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.SliceValue

/-!
# The chart of the trinion over the slice

Where `N` has three roots, an eigenbasis `h` of determinant one moves a point of the plane to the
point with coordinates `γ` and `N` over the slice.  These `N` are dense, so all these points lie on
the trinion.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.sliceVar γ N`: the coordinates of the point over the slice.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.aeval_sliceVar_eq_zero`: the point lies on the trinion.
-/

noncomputable section

open Matrix MvPolynomial

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The coordinates of the point over the slice with coordinates `γ` and `N`. -/
def sliceVar (γ N : Matrix (Fin 3) (Fin 3) R) : Var → R
  | .moment l i j => sliceMoment γ N l i j
  | .tensor u => sliceTensor γ N (u 2) (u 0) (u 1)
  | .cotensor u => sliceDual γ N (u 2) (u 0) (u 1)

/-- The coordinates commute with maps. -/
theorem map_sliceVar (f : R →ₐ[ℂ] S) (γ N : Matrix (Fin 3) (Fin 3) R) (x : Var) :
    f (sliceVar γ N x) = sliceVar (γ.map f) (N.map f) x := by
  cases x <;>
    simp only [sliceVar, ← map_sliceMoment, ← map_sliceTensor, ← map_sliceDual, Matrix.map_apply]

/-- Three numbers with given elementary symmetric functions, distinct off the discriminant. -/
theorem exists_roots (p q : ℂ) (h : (32 : ℂ) * p ^ 3 - 27 * q ^ 2 ≠ 0) :
    ∃ s : Fin 3 → ℂ, ∑ m, s m = 0 ∧ s 0 * s 1 + s 1 * s 2 + s 2 * s 0 = -(2 * p) ∧
      s 0 * s 1 * s 2 = q ∧ (s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2) ≠ 0 := by
  let P : Polynomial ℂ :=
    Polynomial.X ^ 3 + (-Polynomial.C (2 * p) * Polynomial.X - Polynomial.C q)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;>
      rw [Polynomial.degree_X_pow] <;>
      [decide; refine lt_of_le_of_lt (b := 1) (by compute_degree) (by decide)])
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3 * x ^ 2 + 8 * p) (n := 2) (by norm_num)
  simp [P] at hx
  refine ⟨![x, (-x + d) / 2, (-x - d) / 2], ?_, ?_, ?_, fun hz ↦ h ?_⟩
  · simp [Fin.sum_univ_three]
    ring
  · simp
    linear_combination (-1 / 4 : ℂ) * hd
  · simp
    linear_combination (-x / 4) * hd + hx
  · simp at hz
    have hsq : ((x - (-x + d) / 2) * ((-x + d) / 2 - (-x - d) / 2) * (x - (-x - d) / 2)) ^ 2 =
        0 := by
      rcases hz with (hz | hz) | hz <;> rw [hz] <;> ring
    have hq : q = x ^ 3 - 2 * p * x := by linear_combination -hx
    subst hq
    have key : ((x - (-x + d) / 2) * ((-x + d) / 2 - (-x - d) / 2) * (x - (-x - d) / 2)) ^ 2 =
        d ^ 2 * (9 * x ^ 2 - d ^ 2) ^ 2 / 16 := by ring
    rw [key, hd] at hsq
    linear_combination hsq

section Eigen

variable {s : Fin 3 → ℂ} {c : ℂ}

/-- An eigenbasis of the slice matrix with roots `s`, scaled by `c`. -/
def rootFrame (s : Fin 3 → ℂ) (c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  c • Matrix.of fun i m ↦
    ![s m ^ 2 + (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) / 2, s m, 1] i

/-- The diagonal that turns the frame into the tensor of the plane. -/
def rootWeight (s : Fin 3 → ℂ) (c : ℂ) (m : Fin 3) : ℂ :=
  c * (s (m + 1) - s m)

variable (hs : ∑ m, s m = 0) (hc : c ^ 3 * ((s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2)) = 1)
include hs hc

omit hs in
/-- The frame has determinant one. -/
theorem det_rootFrame : (rootFrame s c).det = 1 := by
  simp [rootFrame, Matrix.det_fin_three]
  linear_combination hc

omit hs in
/-- The weights have product one. -/
theorem prod_rootWeight : ∏ m, rootWeight s c m = 1 := by
  simp [rootWeight, Fin.prod_univ_three]
  linear_combination hc

omit hc in
/-- The frame diagonalises the slice matrix. -/
theorem sliceMatrix_mul_rootFrame :
    sliceMatrix (-(s 0 * s 1 + s 1 * s 2 + s 2 * s 0) / 2) (s 0 * s 1 * s 2) * rootFrame s c =
      rootFrame s c * Matrix.diagonal s := by
  have h2 : s 2 = -s 0 - s 1 := by rw [Fin.sum_univ_three] at hs; linear_combination hs
  ext i m
  fin_cases i <;> fin_cases m <;>
    simp [rootFrame, sliceMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, h2] <;>
    ring

/-- The inverse of the frame, against the weights and the cotensor of the plane. -/
theorem adjugate_rootFrame_mul (m j : Fin 3) :
    rootWeight s c m * (s m - s (m + 2)) * (rootFrame s c).adjugate m j =
      -![1, s m, s m ^ 2 + (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) / 2] j := by
  have h2 : s 2 = -s 0 - s 1 := by rw [Fin.sum_univ_three] at hs; linear_combination hs
  rw [h2] at hc
  fin_cases m <;> fin_cases j <;>
    simp [rootFrame, rootWeight, Matrix.adjugate_fin_three, h2]
  · linear_combination (-1 : ℂ) * hc
  · linear_combination (-(s 0)) * hc
  · linear_combination
      (-(s 0 ^ 2 + (s 0 * s 1 + s 1 * (-s 0 - s 1) + (-s 0 - s 1) * s 0) / 2)) * hc
  · linear_combination (-1 : ℂ) * hc
  · linear_combination (-(s 1)) * hc
  · linear_combination
      (-(s 1 ^ 2 + (s 0 * s 1 + s 1 * (-s 0 - s 1) + (-s 0 - s 1) * s 0) / 2)) * hc
  · linear_combination (-1 : ℂ) * hc
  · linear_combination (-(-s 0 - s 1)) * hc
  · linear_combination
      (-((-s 0 - s 1) ^ 2 + (s 0 * s 1 + s 1 * (-s 0 - s 1) + (-s 0 - s 1) * s 0) / 2)) * hc

end Eigen

/-- A scale for the frame of three distinct roots. -/
theorem exists_frameScale {s : Fin 3 → ℂ} (hd : (s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2) ≠ 0) :
    ∃ c : ℂ, c ^ 3 * ((s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2)) = 1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    ((s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2))⁻¹ (n := 3) (by norm_num)
  exact ⟨c, by rw [hc, inv_mul_cancel₀ hd]⟩

/-- A tensor coordinate of a translate of the plane, as a product of matrices. -/
theorem orbitPoint_tensor (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (u : Fin 3 → Fin 3) : orbitPoint g s (.tensor u) =
      ((g 0).1 * diagonal (fun m ↦ (s (m + 1) - s m) * (g 2).1 (u 2) m) * (g 1).1ᵀ)
        (u 0) (u 1) := by
  simp [orbitPoint, Matrix.mul_apply, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.diagonal]
  ring

/-- A cotensor coordinate of a translate of the plane, as a product of matrices. -/
theorem orbitPoint_cotensor (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (u : Fin 3 → Fin 3) : orbitPoint g s (.cotensor u) =
      ((g 0).1.adjugateᵀ * diagonal (fun m ↦ (s m - s (m + 2)) * (g 2).1.adjugate m (u 2)) *
        (g 1).1.adjugate) (u 0) (u 1) := by
  simp only [orbitPoint, SpecialLinearGroup.coe_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.diagonal]
  ring

/-- **A diagonalisable point over the slice is a translate of the plane.** -/
theorem exists_orbitPoint_eq_sliceVar {γ h : Matrix (Fin 3) (Fin 3) ℂ} (hγ : γ.det = 1)
    (hh : h.det = 1) {s : Fin 3 → ℂ} (hs : ∑ m, s m = 0)
    (hd : (s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2) ≠ 0) :
    ∃ g, orbitPoint g s = sliceVar γ (h * diagonal s * h.adjugate) := by
  obtain ⟨c, hc⟩ := exists_frameScale hd
  set p := -(s 0 * s 1 + s 1 * s 2 + s 2 * s 0) / 2 with hp
  set q := s 0 * s 1 * s 2
  set N := h * diagonal s * h.adjugate
  have hh1 : h * h.adjugate = 1 := by rw [mul_adjugate, hh, one_smul]
  have hh2 : h.adjugate * h = 1 := by rw [adjugate_mul, hh, one_smul]
  have hpN : sliceParam N = p := by
    have : N * N = h * (diagonal s * (h.adjugate * h) * diagonal s) * h.adjugate := by
      simp only [N, Matrix.mul_assoc]
    rw [sliceParam, this, hh2, mul_one, trace_mul_cycle, hh2, one_mul]
    simp [Matrix.diagonal_mul_diagonal, hp, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hs
    linear_combination ((s 0 + s 1 + s 2) / 4) * hs
  have hqN : N.det = q := by
    simp [N, Matrix.det_mul, Matrix.det_adjugate, hh, Fin.prod_univ_three, q]
  have hw := prod_rootWeight (s := s) hc
  have hw0 : ∀ m, rootWeight s c m ≠ 0 := fun m hm ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm] at hw
    exact zero_ne_one hw
  let E : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun m ↦ (rootWeight s c m)⁻¹
  have hE : E.det = 1 := by simp [E, Finset.prod_inv_distrib, hw]
  have hE' : E.adjugate = diagonal (rootWeight s c) := by
    have h1 : E * diagonal (rootWeight s c) = 1 := by
      simp [E, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hw0 _)]
    calc E.adjugate = E.adjugate * (E * diagonal (rootWeight s c)) := by rw [h1, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, hE, one_smul, one_mul]
  let g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ :=
    ![⟨γ * h * E, by rw [det_mul, det_mul, hγ, hh, hE]; norm_num⟩,
      ⟨h.adjugateᵀ, by simp [det_adjugate, hh]⟩, ⟨rootFrame s c, det_rootFrame hc⟩]
  have hk : rootFrame s c * diagonal s * (rootFrame s c).adjugate = sliceMatrix p q := by
    rw [← sliceMatrix_mul_rootFrame hs, Matrix.mul_assoc, mul_adjugate, det_rootFrame hc,
      one_smul, mul_one]
  refine ⟨g, funext fun x ↦ ?_⟩
  cases x with
  | moment l i j =>
    rw [orbitPoint_moment]
    fin_cases l
    · change ((γ * h * E) * diagonal s * (γ * h * E).adjugate) i j = (γ * N * γ.adjugate) i j
      rw [adjugate_mul_distrib, adjugate_mul_distrib, hE',
        show γ * h * E * diagonal s * (diagonal (rootWeight s c) * (h.adjugate * γ.adjugate)) =
          γ * (h * (E * diagonal s * diagonal (rootWeight s c)) * h.adjugate) * γ.adjugate by
          simp only [Matrix.mul_assoc]]
      rw [show E * diagonal s * diagonal (rootWeight s c) = diagonal s by
        simp only [E, diagonal_mul_diagonal]
        exact congrArg diagonal (funext fun m ↦ by field_simp [hw0 m])]
    · change (h.adjugateᵀ * diagonal s * h.adjugateᵀ.adjugate) i j = Nᵀ i j
      rw [← adjugate_transpose, adjugate_adjugate h (by simp), hh, one_pow, one_smul]
      simp only [N, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    · change (rootFrame s c * diagonal s * (rootFrame s c).adjugate) i j =
        sliceMatrix (sliceParam N) N.det i j
      rw [hk, hpN, hqN]
  | tensor u =>
    rw [orbitPoint_tensor]
    have key : ∀ k, γ * h * E * diagonal (fun m ↦ (s (m + 1) - s m) * rootFrame s c k m) *
        h.adjugateᵀᵀ = sliceTensor γ N k := fun k ↦ by
      have hd : E * diagonal (fun m ↦ (s (m + 1) - s m) * rootFrame s c k m) =
          diagonal fun m ↦ ![s m ^ 2 - p, s m, 1] k := by
        simp only [E, diagonal_mul_diagonal]
        refine congrArg diagonal (funext fun m ↦ ?_)
        rw [inv_mul_eq_iff_eq_mul₀ (hw0 m)]
        fin_cases k <;> simp [rootFrame, rootWeight, hp] <;> ring
      rw [Matrix.transpose_transpose, Matrix.mul_assoc (γ * h) E, hd, Matrix.mul_assoc γ h,
        Matrix.mul_assoc γ]
      fin_cases k
      · change γ * (h * diagonal (fun m ↦ s m ^ 2 - p) * h.adjugate) =
          γ * (N * N - sliceParam N • 1)
        rw [hpN, show N * N = h * (diagonal s * (h.adjugate * h) * diagonal s) * h.adjugate by
          simp only [N, Matrix.mul_assoc], hh2, mul_one, diagonal_mul_diagonal,
          ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.smul_one_eq_diagonal,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hh1]
        simp only [sq]
      · rfl
      · change γ * (h * diagonal (fun _ ↦ (1 : ℂ)) * h.adjugate) = γ
        rw [diagonal_one, mul_one, hh1, mul_one]
    exact congrFun (congrFun (key (u 2)) (u 0)) (u 1)
  | cotensor u =>
    rw [orbitPoint_cotensor]
    have key : ∀ k, (γ * h * E).adjugateᵀ *
        diagonal (fun m ↦ (s m - s (m + 2)) * (rootFrame s c).adjugate m k) *
          h.adjugateᵀ.adjugate = sliceDual γ N k := fun k ↦ by
      rw [adjugate_mul_distrib, adjugate_mul_distrib, hE', transpose_mul, diagonal_transpose,
        Matrix.mul_assoc _ (diagonal (rootWeight s c)), diagonal_mul_diagonal,
        transpose_mul, ← adjugate_transpose h.adjugate, adjugate_adjugate h (by simp), hh,
        one_pow, one_smul]
      simp only [← mul_assoc, adjugate_rootFrame_mul hs hc]
      simp only [Matrix.mul_assoc]
      rw [show (fun m ↦ -![1, s m, s m ^ 2 + (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) / 2] k) =
          -fun m ↦ ![1, s m, s m ^ 2 - p] k from funext fun m ↦ by
        (fin_cases k <;> simp [hp]); ring,
        show ∀ v : Fin 3 → ℂ, diagonal (-v) = -diagonal v from fun v ↦ (diagonal_neg v).symm]
      have hT : h.adjugateᵀ * hᵀ = 1 := by rw [← transpose_mul, hh1, transpose_one]
      fin_cases k
      · change γ.adjugateᵀ * (h.adjugateᵀ * (-diagonal (fun _ ↦ (1 : ℂ)) * hᵀ)) = -γ.adjugateᵀ
        rw [diagonal_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, hT, Matrix.mul_neg,
          Matrix.mul_one]
      · change γ.adjugateᵀ * (h.adjugateᵀ * (-diagonal s * hᵀ)) = -(γ.adjugateᵀ * Nᵀ)
        simp only [N, transpose_mul, diagonal_transpose, Matrix.neg_mul, Matrix.mul_neg]
      · change γ.adjugateᵀ * (h.adjugateᵀ * (-diagonal (fun m ↦ s m ^ 2 - p) * hᵀ)) =
          -(γ.adjugateᵀ * (Nᵀ * Nᵀ - sliceParam N • 1))
        rw [hpN, show Nᵀ * Nᵀ = h.adjugateᵀ * (diagonal s * (hᵀ * h.adjugateᵀ) * diagonal s) * hᵀ by
          simp only [N, transpose_mul, diagonal_transpose, Matrix.mul_assoc],
          ← transpose_mul, hh2, transpose_one, mul_one, diagonal_mul_diagonal, ← diagonal_sub,
          ← Matrix.smul_one_eq_diagonal]
        simp only [sq, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hT, Matrix.mul_assoc]
    exact congrFun (congrFun (key (u 2)) (u 0)) (u 1)

/-- **The points over the slice lie on the trinion.** -/
theorem aeval_sliceVar_eq_zero {f : VarPolynomial} (hf : f ∈ pantsIdeal)
    {γ N : Matrix (Fin 3) (Fin 3) ℂ} (hγ : γ.det = 1) (hN : N.trace = 0) :
    aeval (sliceVar γ N) f = 0 := by
  obtain ⟨L, hL, hL1, hinf⟩ := exists_cyclicLine hN
  let F : Polynomial ℂ := aeval (sliceVar (γ.map Polynomial.C) L) f
  have hF : ∀ t, Polynomial.aeval t F =
      aeval (sliceVar γ (L.map (Polynomial.aeval t))) f := fun t ↦ by
    rw [comp_aeval_apply]
    refine congrArg (fun v ↦ aeval v f) (funext fun x ↦ ?_)
    rw [map_sliceVar, Matrix.map_map]
    exact congrArg (fun A ↦ sliceVar A _ x) (Matrix.ext fun i j ↦ by simp)
  have h0 : F = 0 := Polynomial.eq_zero_of_infinite_isRoot F (hinf.mono fun t ht ↦ by
    change Polynomial.eval t F = 0
    rw [← Polynomial.coe_aeval_eq_eval, hF]
    set M := L.map (Polynomial.aeval t) with hM
    have hMtr : M.trace = 0 := by
      rw [Matrix.trace_fin_three] at hL ⊢
      simpa [hM] using congrArg (Polynomial.aeval t) hL
    obtain ⟨k, hk, hMk⟩ := exists_cyclicConjugate hMtr ht.1
    obtain ⟨s, hs, hs2, hs3, hd⟩ := exists_roots (sliceParam M) M.det (by
      simpa [rootDiscr, hM] using ht.2)
    obtain ⟨c, hc⟩ := exists_frameScale hd
    have hS : sliceMatrix (sliceParam M) M.det * rootFrame s c =
        rootFrame s c * diagonal s := by
      rw [← sliceMatrix_mul_rootFrame hs, hs2, hs3]
      ring_nf
    have hh : (k * rootFrame s c).det = 1 := by rw [det_mul, hk, det_rootFrame hc, mul_one]
    obtain ⟨g, hg⟩ := exists_orbitPoint_eq_sliceVar hγ hh hs hd
    have hMh : k * rootFrame s c * diagonal s * (k * rootFrame s c).adjugate = M := by
      rw [Matrix.mul_assoc k, ← hS, ← Matrix.mul_assoc k, ← hMk, Matrix.mul_assoc M,
        Matrix.mul_assoc, mul_adjugate, hh, one_smul, mul_one]
    rw [hMh] at hg
    rw [← hg]
    exact mem_pantsIdeal.1 hf g s hs)
  rw [← hL1, ← hF, h0, map_zero]

end GarsideBaxter.MooreTachikawa.SlThree

end
