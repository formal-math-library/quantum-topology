/-
Smooth families of rotations of four-space as pairs of unit quaternions.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyUnitary
import Canon.Lemmas.Quaternion.KleinTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Rotations of four-space as pairs of quaternions

Every rotation of four-space is `x ↦ u * x * star v` with unit quaternions `u` and `v`, which are
unique up to a common sign.  For a smooth family of rotations over a vector space they can be chosen
as smooth functions.

## Main definitions

* `FurtherProofs.PropertyP.matrixColumn Q k`: the columns of a matrix as quaternions.

## Main results

* `FurtherProofs.PropertyP.exists_pairTurn_eq`: the functions `u` and `v`.
* `FurtherProofs.PropertyP.eq_or_eq_neg_of_pairTurn_eq`: they are unique up to the sign.
* `FurtherProofs.PropertyP.eq_or_eq_neg_of_forall_conj`: so are unit quaternions with a given
  conjugation.
-/

open scoped ContDiff Manifold Topology Quaternion Matrix
open Set Metric Filter Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  calc (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ]))
      = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
        rw [star_mul_sphere, mul_one, mul_assoc (p : ℍ[ℝ]) a b]

/-- A quaternion whose squared norm is `1` has norm `1`. -/
private theorem norm_eq_one_of_normSq_eq_one {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) :
    ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

/-- The columns of a matrix as quaternions. -/
@[simps]
def matrixColumn (Q : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) : ℍ[ℝ] := ⟨Q 0 k, Q 1 k, Q 2 k, Q 3 k⟩

theorem matrixColumn_pairTurn (u v : ℍ[ℝ]) (k : Fin 4) : matrixColumn (pairTurn u v) k =
    u * matrixColumn 1 k * star v := by
  fin_cases k <;> ext <;>
    simp [pairTurn, leftMatrix, rightMatrix] <;> ring

theorem matrixColumn_one : matrixColumn 1 0 = 1 ∧ matrixColumn 1 1 = ⟨0, 1, 0, 0⟩ ∧
    matrixColumn 1 2 = ⟨0, 0, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [matrixColumn]

theorem re_star_mul_matrixColumn (Q : Matrix (Fin 4) (Fin 4) ℝ) (i k : Fin 4) :
    (star (matrixColumn Q i) * matrixColumn Q k).re = (Qᵀ * Q) i k := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]

section Rotation

variable {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
include hQ

theorem re_star_mul_matrixColumn_of_mem (i k : Fin 4) :
    (star (matrixColumn Q i) * matrixColumn Q k).re = if i = k then 1 else 0 := by
  have h : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hQ).1
  rw [re_star_mul_matrixColumn, h, Matrix.one_apply]

theorem norm_matrixColumn (k : Fin 4) : ‖matrixColumn Q k‖ = 1 := by
  have h := re_star_mul_matrixColumn_of_mem hQ k k
  rw [if_pos rfl, Quaternion.star_mul_self, Quaternion.re_coe] at h
  exact norm_eq_one_of_normSq_eq_one h

/-- A rotation gives two anticommuting square roots of `-1`. -/
theorem matrixColumn_mem : (star (matrixColumn Q 0) * matrixColumn Q 1,
    star (matrixColumn Q 0) * matrixColumn Q 2) ∈ ImPairs := by
  have h0 := norm_matrixColumn hQ
  have h1 (k) (hk : 0 ≠ k) : star (star (matrixColumn Q 0) * matrixColumn Q k) =
      -(star (matrixColumn Q 0) * matrixColumn Q k) := by
    have h := Quaternion.self_add_star (star (matrixColumn Q 0) * matrixColumn Q k)
    rw [re_star_mul_matrixColumn_of_mem hQ, if_neg hk] at h
    exact eq_neg_of_add_eq_zero_right (by simpa using h)
  have h2 (k) (hk : 0 ≠ k) : star (matrixColumn Q 0) * matrixColumn Q k *
      (star (matrixColumn Q 0) * matrixColumn Q k) = -1 := by
    have h := star_mul_self_of_norm_eq_one (u := star (matrixColumn Q 0) * matrixColumn Q k)
      (by rw [norm_mul, norm_star, h0, h0, one_mul])
    rw [h1 k hk, neg_mul] at h
    exact neg_eq_iff_eq_neg.1 h
  have h3 : (star (star (matrixColumn Q 0) * matrixColumn Q 1) *
      (star (matrixColumn Q 0) * matrixColumn Q 2)).re = 0 := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (matrixColumn Q 0),
      self_mul_star_of_norm_eq_one (h0 0), one_mul, re_star_mul_matrixColumn_of_mem hQ,
      if_neg (by decide)]
  refine ⟨h2 1 (by decide), h2 2 (by decide), ?_⟩
  have h4 := h1 1 (by decide)
  have h5 := h1 2 (by decide)
  generalize star (matrixColumn Q 0) * matrixColumn Q 1 = a at h3 h4 ⊢
  generalize star (matrixColumn Q 0) * matrixColumn Q 2 = b at h3 h5 ⊢
  have h := Quaternion.self_add_star (star a * b)
  rw [h3, star_mul, star_star, h4, h5, neg_mul, neg_mul, ← neg_add, Quaternion.coe_zero, mul_zero,
    neg_eq_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A rotation is determined by its first three columns. -/
theorem eq_of_matrixColumn_eq {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ k, k ≠ 3 → matrixColumn Q k = matrixColumn R k) : Q = R := by
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have h2 : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have h3 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hQ).1
  have h4 (i k) (hk : k ≠ 3) : Q i k = R i k := by
    have h5 := h k hk
    fin_cases i
    exacts [congrArg QuaternionAlgebra.re h5, congrArg QuaternionAlgebra.imI h5,
      congrArg QuaternionAlgebra.imJ h5, congrArg QuaternionAlgebra.imK h5]
  have h5 (i k) (hk : k ≠ 3) : (Rᵀ * Q) i k = (1 : Matrix (Fin 4) (Fin 4) ℝ) i k := by
    rw [← h1, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [h4 j k hk]
  have h6 : (Rᵀ * Q)ᵀ * (Rᵀ * Q) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc, ← mul_assoc R, h2, one_mul, h3]
  have h7 (i) (hi : i ≠ 3) : (Rᵀ * Q) i 3 = 0 := by
    have h8 := congrFun (congrFun h6 i) 3
    rw [Matrix.mul_apply, Matrix.one_apply_ne hi] at h8
    simpa [Matrix.transpose_apply, h5 _ i hi, Matrix.one_apply] using h8
  have h8 : (Rᵀ * Q).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 hQ).2, one_mul]
  have h9 : Rᵀ * Q = 1 := by
    generalize Rᵀ * Q = N at h5 h7 h8
    have h10 : N = Matrix.diagonal fun i => if i = 3 then N 3 3 else 1 := by
      ext i k
      by_cases hk : k = 3
      · subst hk
        by_cases hi : i = 3
        · simp [hi]
        · simp [h7 i hi, hi]
      · rw [h5 i k hk, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h h' <;> simp_all
    rw [h10, Matrix.det_diagonal] at h8
    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at h8
    rw [h10, h8]
    simp
  rw [← one_mul Q, ← h2, mul_assoc, h9, mul_one]

/-- The two quaternions of a rotation. -/
theorem pairTurn_eq {p : sphere (0 : ℍ[ℝ]) 1} (hp : adPair p =
    (star (matrixColumn Q 0) * matrixColumn Q 1, star (matrixColumn Q 0) * matrixColumn Q 2)) :
    pairTurn (matrixColumn Q 0 * p) p = Q := by
  have h0 := norm_matrixColumn hQ 0
  have h1 : ‖(p : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  obtain ⟨e0, e1, e2⟩ := matrixColumn_one
  obtain ⟨h2, h3⟩ := Prod.mk.inj hp
  refine (eq_of_matrixColumn_eq hQ (pairTurn_mem (by rw [norm_mul, h0, h1, one_mul]) h1)
    fun k hk => ?_).symm
  rw [matrixColumn_pairTurn, mul_assoc, mul_assoc, ← mul_assoc (p : ℍ[ℝ])]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  · rw [e0, mul_one, mul_star_sphere, mul_one]
  · rw [e1, h2, ← mul_assoc, self_mul_star_of_norm_eq_one h0, one_mul]
  · rw [e2, h3, ← mul_assoc, self_mul_star_of_norm_eq_one h0, one_mul]

end Rotation

/-- The pair of square roots of the rotation given by `u` and `v`. -/
theorem adPair_eq_of_pairTurn {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (v : sphere (0 : ℍ[ℝ]) 1) : adPair v =
    (star (matrixColumn (pairTurn u v) 0) * matrixColumn (pairTurn u v) 1,
      star (matrixColumn (pairTurn u v) 0) * matrixColumn (pairTurn u v) 2) := by
  obtain ⟨e0, e1, e2⟩ := matrixColumn_one
  have h (e : ℍ[ℝ]) : star (u * 1 * star (v : ℍ[ℝ])) * (u * e * star (v : ℍ[ℝ])) =
      v * e * star (v : ℍ[ℝ]) := by
    rw [mul_one, star_mul, star_star, mul_assoc, mul_assoc u, ← mul_assoc (star u),
      star_mul_self_of_norm_eq_one hu, one_mul, mul_assoc]
  rw [matrixColumn_pairTurn, matrixColumn_pairTurn, matrixColumn_pairTurn, e0, e1, e2]
  exact Prod.ext (h _).symm (h _).symm

/-- The two quaternions of a rotation are unique up to a common sign. -/
theorem eq_or_eq_neg_of_pairTurn_eq {u u' : ℍ[ℝ]} {v v' : sphere (0 : ℍ[ℝ]) 1} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) (h : pairTurn u' v' = pairTurn u v) :
    u' = u ∧ v' = v ∨ u' = -u ∧ v' = -v := by
  have h1 := adPair_eq_of_pairTurn hu' v'
  rw [h, ← adPair_eq_of_pairTurn hu v] at h1
  have h2 := congrArg (matrixColumn · 0) h
  simp only [matrixColumn_pairTurn, matrixColumn_one.1, mul_one] at h2
  have h3 : u' = u * star (v : ℍ[ℝ]) * v' := by
    rw [← h2, mul_assoc, star_mul_sphere, mul_one]
  rcases adPair_eq_iff.1 h1.symm with rfl | rfl
  · exact Or.inl ⟨by rw [h3, mul_assoc, star_mul_sphere, mul_one], rfl⟩
  · exact Or.inr ⟨by rw [h3, coe_neg_sphere, mul_neg, mul_assoc, star_mul_sphere, mul_one], rfl⟩

/-- The real part of a quaternion as a sum over the units. -/
theorem sub_conj_eq_re {i j : ℍ[ℝ]} (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩) (y : ℍ[ℝ]) :
    y - i * y * i - j * y * j - i * j * y * (i * j) = ((4 * y.re : ℝ) : ℍ[ℝ]) := by
  have h0 : i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 := by simp [hi]
  have h1 : j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 := by simp [hj]
  ext
  all_goals simp [h0, h1]
  ring

/-- The real part of a quaternion as a sum over conjugations. -/
theorem sub_conj_eq (r y : ℍ[ℝ]) :
    r * y - r * unitI * y * unitI - r * unitJ * y * unitJ -
      r * (unitI * unitJ) * y * (unitI * unitJ) = (4 * y.re) • r := by
  have h1 := congrArg (r * ·) (sub_conj_eq_re (i := unitI) (j := unitJ) rfl rfl y)
  simp only [mul_sub, Quaternion.mul_coe_eq_smul] at h1
  rw [← h1]
  simp only [mul_assoc]

/-- Unit quaternions with the same conjugation are equal up to sign. -/
theorem eq_or_eq_neg_of_forall_conj {p r : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (h : ∀ v, p * v * p⁻¹ = r * v * r⁻¹) : p = r ∨ p = -r := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have h1 := sub_conj_eq r (r⁻¹ * p)
  have h2 : ∀ v, r * v * (r⁻¹ * p) = p * v := fun v => by
    rw [← mul_assoc, ← h, inv_mul_cancel_right₀ hp0]
  have h3 : unitI * unitJ * (unitI * unitJ) = -1 := by
    rw [mul_assoc, ← mul_assoc unitJ, unitJ_mul_unitI, neg_mul, mul_assoc unitI, unitJ_mul_self,
      mul_neg_one, neg_neg, unitI_mul_self]
  rw [h2, h2, h2, mul_inv_cancel_left₀ hr0, mul_assoc p, mul_assoc p, mul_assoc p, unitI_mul_self,
    unitJ_mul_self, h3, mul_smul] at h1
  have h4 : p = (r⁻¹ * p).re • r := by
    refine smul_right_injective ℍ[ℝ] (four_ne_zero (α := ℝ)) (Eq.trans ?_ h1)
    simp only [mul_neg_one]
    module
  have h5 := congrArg norm h4
  rw [norm_smul, hp, hr, mul_one, Real.norm_eq_abs, eq_comm, abs_eq zero_le_one] at h5
  rcases h5 with h5 | h5 <;> rw [h5] at h4
  exacts [.inl (h4.trans (one_smul _ _)), .inr (h4.trans (neg_one_smul _ _))]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous unit function is smooth if its pair is. -/
theorem contMDiff_of_adPair {p : M → sphere (0 : ℍ[ℝ]) 1} (hp : Continuous p)
    (h : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × ℍ[ℝ]) ∞ fun x => adPair (p x)) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (p x : ℍ[ℝ]) := by
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  intro x₀
  let S : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun y => (p x₀ : ℍ[ℝ]) - y.1 * p x₀ * i - y.2 * p x₀ * j -
    y.1 * y.2 * p x₀ * (i * j)
  have hS (x) : S (adPair (p x)) = (4 * (star (p x : ℍ[ℝ]) * p x₀).re) • (p x : ℍ[ℝ]) := by
    have h1 := sub_conj_eq_re hi hj (star (p x : ℍ[ℝ]) * p x₀)
    have h2 := conj_mul_conj (p x) i j
    rw [← mul_coe_eq_smul, ← h1]
    simp only [S, adPair, ← hi, ← hj, h2]
    simp only [mul_sub, ← mul_assoc, mul_star_sphere, one_mul]
  have h1 : ContDiff ℝ ∞ S := by fun_prop
  have h2 : Continuous fun x => (star (p x : ℍ[ℝ]) * p x₀).re :=
    Quaternion.continuous_re.comp (by fun_prop)
  have h3 : (star (p x₀ : ℍ[ℝ]) * p x₀).re = 1 := by rw [star_mul_sphere, re_one]
  have h4 : S (adPair (p x₀)) ≠ 0 := by
    rw [hS, h3]
    exact smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere _)
  have h6 : ContDiffAt ℝ ∞ (fun y => ‖S y‖⁻¹ • S y) (adPair (p x₀)) :=
    ((h1.contDiffAt.norm ℝ h4).inv (norm_ne_zero_iff.2 h4)).smul h1.contDiffAt
  refine (ContDiffAt.comp_contMDiffAt (f := fun x => adPair (p x)) h6
    (h x₀)).congr_of_eventuallyEq ?_
  filter_upwards [(h2.tendsto' x₀ 1 h3).eventually_const_lt (zero_lt_one' ℝ)] with x hx
  have h5 : 0 < 4 * (star (p x : ℍ[ℝ]) * p x₀).re := mul_pos four_pos hx
  rw [Function.comp_apply, hS, norm_smul, Real.norm_of_nonneg h5.le, norm_eq_of_mem_sphere, mul_one,
    smul_smul, inv_mul_cancel₀ h5.ne', one_smul]

variable {Q : M → Matrix (Fin 4) (Fin 4) ℝ} (hQ : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => Q x i j)
include hQ

/-- The columns of a smooth family of matrices are smooth. -/
theorem contMDiff_matrixColumn (k : Fin 4) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => matrixColumn (Q x) k := by
  have h (x) : matrixColumn (Q x) k = ∑ i, Q x i k • matrixColumn 1 i := by
    ext <;> simp [Fin.sum_univ_four]
  simp only [h]
  exact contMDiff_finsetSum fun i _ => (hQ i k).smul contMDiff_const

/-- The pair of square roots of a smooth family of matrices is smooth. -/
theorem contMDiff_columnPair :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × ℍ[ℝ]) ∞ fun x => (star (matrixColumn (Q x) 0) * matrixColumn (Q x) 1,
      star (matrixColumn (Q x) 0) * matrixColumn (Q x) 2) := by
  have h (k) := contMDiff_matrixColumn hQ k
  have h1 : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] => (star p.1 * p.2.1, star p.1 * p.2.2) := by
    have h2 := LinearTransport.contDiff_quaternion_star.comp
      (contDiff_fst (𝕜 := ℝ) (E := ℍ[ℝ]) (F := ℍ[ℝ] × ℍ[ℝ]) (n := ∞))
    exact (h2.mul (contDiff_fst.comp contDiff_snd)).prodMk (h2.mul (contDiff_snd.comp contDiff_snd))
  exact h1.comp_contMDiff ((h 0).prodMk_space ((h 1).prodMk_space (h 2)))

end Smooth

/-- **Rotations as pairs of quaternions.**  A smooth family of rotations of four-space over a vector
space consists of the rotations `x ↦ u * x * star v` with smooth unit functions `u` and `v`. -/
theorem exists_pairTurn_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V → Matrix (Fin 4) (Fin 4) ℝ} (hQ : ∀ i j, ContDiff ℝ ∞ fun x => Q x i j)
    (hQ1 : ∀ x, Q x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ (u : V → ℍ[ℝ]) (v : V → sphere (0 : ℍ[ℝ]) 1), ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ (fun x => (v x : ℍ[ℝ])) ∧ (∀ x, ‖u x‖ = 1) ∧
        ∀ x, pairTurn (u x) (v x) = Q x := by
  have hQ' (i j) := (hQ i j).contMDiff
  have h1 := contMDiff_columnPair hQ'
  obtain ⟨p₀, hp₀⟩ := exists_adPair_eq (matrixColumn_mem (hQ1 0))
  obtain ⟨v, ⟨-, hv⟩, -⟩ := isCoveringMap_adPairCover.existsUnique_continuousMap_lifts
    ⟨fun x => (⟨_, matrixColumn_mem (hQ1 x)⟩ : ImPairs), h1.continuous.subtype_mk _⟩ 0 p₀
    (Subtype.ext hp₀)
  have h2 (x) : adPair (v x) = (star (matrixColumn (Q x) 0) * matrixColumn (Q x) 1,
      star (matrixColumn (Q x) 0) * matrixColumn (Q x) 2) := congrArg Subtype.val (congrFun hv x)
  have h3 : ContDiff ℝ ∞ fun x => (v x : ℍ[ℝ]) :=
    (contMDiff_of_adPair v.continuous (by simpa only [h2] using h1)).contDiff
  exact ⟨fun x => matrixColumn (Q x) 0 * v x, v, (contMDiff_matrixColumn hQ' 0).contDiff.mul h3, h3,
    fun x => by rw [norm_mul, norm_matrixColumn (hQ1 x), norm_eq_of_mem_sphere, one_mul],
    fun x => pairTurn_eq (hQ1 x) (h2 x)⟩

/-- Two such pairs of functions differ by one sign. -/
theorem forall_eq_or_forall_eq_neg_of_pairTurn_eq {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A]
    {u u' : A → ℍ[ℝ]} {v v' : A → sphere (0 : ℍ[ℝ]) 1} (hu : ∀ x, ‖u x‖ = 1)
    (hu' : ∀ x, ‖u' x‖ = 1) (hv : Continuous v) (hv' : Continuous v')
    (h : ∀ x, pairTurn (u' x) (v' x) = pairTurn (u x) (v x)) :
    (∀ x, u' x = u x ∧ v' x = v x) ∨ ∀ x, u' x = -u x ∧ v' x = -v x := by
  have h1 (x) := eq_or_eq_neg_of_pairTurn_eq (hu x) (hu' x) (h x)
  have h2 (x) : v x ≠ -v x := ne_neg_of_mem_unit_sphere ℝ (v x)
  have h3 : IsClopen {x | v' x = v x} := by
    refine ⟨isClosed_eq hv' hv, ?_⟩
    have h4 : {x | v' x = v x} = {x | v' x = -v x}ᶜ := by
      ext x
      refine ⟨fun h4 h5 => h2 x (h4.symm.trans h5), fun h4 => ?_⟩
      exact (h1 x).elim And.right fun h5 => absurd h5.2 h4
    rw [h4]
    exact (isClosed_eq hv' hv.neg).isOpen_compl
  rcases isClopen_iff.1 h3 with h4 | h4
  · exact Or.inr fun x => (h1 x).resolve_left fun h5 => (h4 ▸ h5.2 : x ∈ (∅ : Set A))
  · exact Or.inl fun x => (h1 x).resolve_right fun h5 =>
      h2 x ((h4 ▸ mem_univ x : x ∈ {x | v' x = v x}).symm.trans h5.2)

end FurtherProofs.PropertyP
