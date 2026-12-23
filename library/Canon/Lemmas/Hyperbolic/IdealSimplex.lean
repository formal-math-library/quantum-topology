/-
Ideal simplices of hyperbolic 3-space: the normal position and the action of `SL(2, ℂ)`.
-/
import Canon.Hyperbolic.IdealSimplex
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ideal simplices in normal position

Lemmas on `Hyperbolic.idealSimplex`: the simplex with one vertex at `∞` is the region over the
triangle of the other three vertices and above the hemisphere through them.
-/

noncomputable section

namespace Hyperbolic

open ComplexConjugate

open scoped OnePoint

/-- The null matrix of the point `∞`. -/
@[simp]
theorem idealPointMatrix_infty : idealPointMatrix ∞ = !![1, 0; 0, 0] :=
  rfl

/-- The null matrix of a point of the boundary plane. -/
@[simp]
theorem idealPointMatrix_coe (v : ℂ) :
    idealPointMatrix (v : OnePoint ℂ) = !![(Complex.normSq v : ℂ), v; conj v, 1] :=
  rfl

/-- The combination of the null matrices of `∞` and of three points of the boundary plane. -/
theorem sum_smul_idealPointMatrix_infty (a b c : ℂ) (k : Fin 4 → ℝ) :
    ∑ i, k i • idealPointMatrix
        (![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] i) =
      !![((k 0 + k 1 * Complex.normSq a + k 2 * Complex.normSq b + k 3 * Complex.normSq c : ℝ) : ℂ),
        k 1 * a + k 2 * b + k 3 * c;
        k 1 * conj a + k 2 * conj b + k 3 * conj c, ((k 1 + k 2 + k 3 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply]

/-- **Normal position.**  A point `(z, t)` lies in the ideal simplex with vertices `∞`, `a`, `b`,
`c` exactly when `z` is a convex combination `w₀ a + w₁ b + w₂ c` of the three vertices in the
boundary plane, and `|z|² + t² ≥ w₀ |a|² + w₁ |b|² + w₂ |c|²`. -/
theorem mem_idealSimplex_infty_iff (a b c : ℂ) (p : UpperHalfSpace) :
    p ∈ idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] ↔
      ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        p.z = w 0 • a + w 1 • b + w 2 • c ∧
        w 0 * Complex.normSq a + w 1 * Complex.normSq b + w 2 * Complex.normSq c ≤
          Complex.normSq p.z + p.t ^ 2 := by
  have ht := p.t_pos
  have htc : (p.t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  constructor
  · rintro ⟨k, hk, h⟩
    rw [sum_smul_idealPointMatrix_infty] at h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp only [HalfSpaceAux.herm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h11
    have h11' : 1 / p.t = k 1 + k 2 + k 3 := by exact_mod_cast h11
    have h00' : (Complex.normSq p.z + p.t ^ 2) / p.t =
        k 0 + k 1 * Complex.normSq a + k 2 * Complex.normSq b + k 3 * Complex.normSq c := by
      exact_mod_cast h00
    refine ⟨![p.t * k 1, p.t * k 2, p.t * k 3], ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact mul_nonneg ht.le (hk 1)
      · exact mul_nonneg ht.le (hk 2)
      · exact mul_nonneg ht.le (hk 3)
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← mul_add, ← mul_add, ← h11']
      field_simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.real_smul]
      rw [div_eq_iff htc] at h01
      rw [h01]
      push_cast
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [div_eq_iff ht.ne'] at h00'
      rw [h00']
      nlinarith [mul_nonneg ht.le (hk 0)]
  · rintro ⟨w, hw, hw1, hz, hle⟩
    rw [Fin.sum_univ_three] at hw1
    refine ⟨![(Complex.normSq p.z + p.t ^ 2 -
        (w 0 * Complex.normSq a + w 1 * Complex.normSq b + w 2 * Complex.normSq c)) / p.t,
        w 0 / p.t, w 1 / p.t, w 2 / p.t], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact div_nonneg (sub_nonneg.2 hle) ht.le
      · exact div_nonneg (hw 0) ht.le
      · exact div_nonneg (hw 1) ht.le
      · exact div_nonneg (hw 2) ht.le
    · rw [sum_smul_idealPointMatrix_infty]
      simp only [HalfSpaceAux.herm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hz' : conj p.z = w 0 * conj a + w 1 * conj b + w 2 * conj c := by
        rw [hz]
        simp [Complex.real_smul]
      have hw1' : (w 0 : ℂ) + w 1 + w 2 = 1 := by exact_mod_cast hw1
      ext i j
      fin_cases i <;> fin_cases j
      · simp
        field_simp
        ring
      · simp
        rw [hz]
        simp only [Complex.real_smul]
        field_simp
      · simp
        rw [hz']
        field_simp
      · simp
        field_simp
        exact hw1'.symm

/-- The closed triangle with vertices `a`, `b`, `c` in the plane consists of the convex
combinations `w₀ a + w₁ b + w₂ c` with nonnegative weights of sum one. -/
theorem mem_convexHull_triple_iff (a b c x : ℂ) :
    x ∈ convexHull ℝ {a, b, c} ↔
      ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ x = w 0 • a + w 1 • b + w 2 • c := by
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      x = w 0 • a + w 1 • b + w 2 • c}) ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · exact ⟨![1, 0, 0], by intro i; fin_cases i <;> simp, by simp [Fin.sum_univ_three],
          by simp⟩
      · exact ⟨![0, 1, 0], by intro i; fin_cases i <;> simp, by simp [Fin.sum_univ_three],
          by simp⟩
      · exact ⟨![0, 0, 1], by intro i; fin_cases i <;> simp, by simp [Fin.sum_univ_three],
          by simp⟩
    · rintro _ ⟨w, hw, hw1, rfl⟩ _ ⟨w', hw', hw1', rfl⟩ s t hs ht hst
      refine ⟨fun i => s * w i + t * w' i,
        fun i => add_nonneg (mul_nonneg hs (hw i)) (mul_nonneg ht (hw' i)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw1', mul_one,
          mul_one, hst]
      · simp only [smul_add, smul_smul, add_smul]
        abel
  · rintro ⟨w, hw, hw1, rfl⟩
    refine mem_convexHull_of_exists_fintype w ![a, b, c] hw hw1 ?_ ?_
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_three]

/-- **Normal position, with the hemisphere.**  If the three points `a`, `b`, `c` of the boundary
plane lie on the circle of centre `m` and radius `R`, then the ideal simplex with vertices `∞`,
`a`, `b`, `c` is the set of the points `(z, t)` with `z` in the closed triangle `a`, `b`, `c`
that lie on or above the hemisphere of centre `m` and radius `R`: `|z - m|² + t² ≥ R²`. -/
theorem mem_idealSimplex_infty_iff_of_circumcenter {a b c m : ℂ} {R : ℝ}
    (ha : Complex.normSq (a - m) = R ^ 2) (hb : Complex.normSq (b - m) = R ^ 2)
    (hc : Complex.normSq (c - m) = R ^ 2) (p : UpperHalfSpace) :
    p ∈ idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] ↔
      p.z ∈ convexHull ℝ {a, b, c} ∧ R ^ 2 ≤ Complex.normSq (p.z - m) + p.t ^ 2 := by
  rw [mem_idealSimplex_infty_iff, mem_convexHull_triple_iff]
  have key : ∀ w : Fin 3 → ℝ, ∑ i, w i = 1 → p.z = w 0 • a + w 1 • b + w 2 • c →
      (w 0 * Complex.normSq a + w 1 * Complex.normSq b + w 2 * Complex.normSq c ≤
        Complex.normSq p.z + p.t ^ 2 ↔ R ^ 2 ≤ Complex.normSq (p.z - m) + p.t ^ 2) := by
    intro w hw1 hz
    rw [Fin.sum_univ_three] at hw1
    have hre : p.z.re = w 0 * a.re + w 1 * b.re + w 2 * c.re := by
      rw [hz]; simp [Complex.real_smul]
    have him : p.z.im = w 0 * a.im + w 1 * b.im + w 2 * c.im := by
      rw [hz]; simp [Complex.real_smul]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at ha hb hc ⊢
    have e : w 0 * (a.re * a.re + a.im * a.im) + w 1 * (b.re * b.re + b.im * b.im) +
        w 2 * (c.re * c.re + c.im * c.im) =
        R ^ 2 - (m.re * m.re + m.im * m.im) + 2 * (p.z.re * m.re + p.z.im * m.im) := by
      rw [hre, him]
      linear_combination w 0 * ha + w 1 * hb + w 2 * hc + R ^ 2 * hw1 -
        (m.re * m.re + m.im * m.im) * hw1
    rw [e]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨w, hw, hw1, hz, hle⟩
    exact ⟨⟨w, hw, hw1, hz⟩, (key w hw1 hz).1 hle⟩
  · rintro ⟨⟨w, hw, hw1, hz⟩, hle⟩
    exact ⟨w, hw, hw1, hz, (key w hw1 hz).2 hle⟩

/-- The ideal simplex does not depend on the order in which its vertices are listed. -/
theorem idealSimplex_comp_equiv (v : Fin 4 → OnePoint ℂ) (σ : Equiv.Perm (Fin 4)) :
    idealSimplex (v ∘ σ) = idealSimplex v := by
  ext p
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c ∘ σ.symm, fun i => hc _, ?_⟩
    rw [h]
    exact Fintype.sum_equiv σ _ _ (fun i => by simp)
  · rintro ⟨c, hc, h⟩
    refine ⟨c ∘ σ, fun i => hc _, ?_⟩
    rw [h]
    exact (Fintype.sum_equiv σ _ _ (fun i => by simp)).symm

/-- The Hermitian matrix of the image of a point under the Poincaré extension of a matrix `g` of
`SL(2, ℂ)` is the congruent matrix `g H g*`. -/
theorem herm_smul_point (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    HalfSpaceAux.herm (g • p).z (g • p).t =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * HalfSpaceAux.herm p.z p.t *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose :=
  HalfSpaceAux.herm_mob g p.z p.t_pos

/-- The rank one Hermitian matrix of a vector `(n, e)` with `e ≠ 0` is `|e|²` times the null
matrix of the point `n / e` of the boundary plane. -/
theorem rankOne_eq_smul_idealPointMatrix_coe (n : ℂ) {e : ℂ} (he : e ≠ 0) :
    !![n * conj n, n * conj e; e * conj n, e * conj e] =
      Complex.normSq e • idealPointMatrix ((n / e : ℂ) : OnePoint ℂ) := by
  have he' : conj e ≠ 0 := (map_ne_zero _).2 he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [idealPointMatrix_coe, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Complex.real_smul, Complex.normSq_eq_conj_mul_self, map_div₀,
      Complex.ofReal_div] <;>
    field_simp

/-- The rank one Hermitian matrix of a vector `(n, 0)` is `|n|²` times the null matrix of the
point `∞`. -/
theorem rankOne_eq_smul_idealPointMatrix_infty (n : ℂ) :
    !![n * conj n, n * conj 0; 0 * conj n, 0 * conj 0] =
      Complex.normSq n • idealPointMatrix ∞ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.mul_conj]

/-- The null matrix of the image of a point at infinity under the Möbius transformation of a
matrix `g` of `SL(2, ℂ)` is a positive multiple of the congruent matrix `g M g*`. -/
theorem exists_smul_idealPointMatrix (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : OnePoint ℂ) :
    ∃ κ : ℝ, 0 < κ ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) * idealPointMatrix x *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      κ • idealPointMatrix (Matrix.SpecialLinearGroup.toGL g • x) := by
  have hdet := HalfSpaceAux.det_entries g
  induction x using OnePoint.rec with
  | infty =>
    have key : (g : Matrix (Fin 2) (Fin 2) ℂ) * idealPointMatrix ∞ *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        !![g 0 0 * conj (g 0 0), g 0 0 * conj (g 1 0);
          g 1 0 * conj (g 0 0), g 1 0 * conj (g 1 0)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [OnePoint.smul_infty_eq_ite, key]
    by_cases hc : g 1 0 = 0
    · have hc' : (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hc
      rw [if_pos hc', hc]
      have ha : g 0 0 ≠ 0 := by
        rintro h0
        rw [h0, hc] at hdet
        simp at hdet
      exact ⟨Complex.normSq (g 0 0), Complex.normSq_pos.2 ha,
        rankOne_eq_smul_idealPointMatrix_infty _⟩
    · have hc' : ¬ (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hc
      rw [if_neg hc']
      exact ⟨Complex.normSq (g 1 0), Complex.normSq_pos.2 hc,
        rankOne_eq_smul_idealPointMatrix_coe _ hc⟩
  | coe k =>
    have key : (g : Matrix (Fin 2) (Fin 2) ℂ) * idealPointMatrix (k : OnePoint ℂ) *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        !![(g 0 0 * k + g 0 1) * conj (g 0 0 * k + g 0 1),
          (g 0 0 * k + g 0 1) * conj (g 1 0 * k + g 1 1);
          (g 1 0 * k + g 1 1) * conj (g 0 0 * k + g 0 1),
          (g 1 0 * k + g 1 1) * conj (g 1 0 * k + g 1 1)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Complex.normSq_eq_conj_mul_self] <;> ring
    rw [OnePoint.smul_some_eq_ite, key]
    by_cases he : g 1 0 * k + g 1 1 = 0
    · have he' : (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * k +
          (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := he
      rw [if_pos he', he]
      have hn : g 0 0 * k + g 0 1 ≠ 0 := by
        intro h0
        have : (1 : ℂ) = 0 := by
          rw [← hdet]
          linear_combination g 0 0 * he - g 1 0 * h0
        exact one_ne_zero this
      exact ⟨Complex.normSq (g 0 0 * k + g 0 1), Complex.normSq_pos.2 hn,
        rankOne_eq_smul_idealPointMatrix_infty _⟩
    · have he' : ¬ (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * k +
          (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := he
      rw [if_neg he']
      exact ⟨Complex.normSq (g 1 0 * k + g 1 1), Complex.normSq_pos.2 he,
        rankOne_eq_smul_idealPointMatrix_coe _ he⟩

/-- The Poincaré extension of a matrix `g` of `SL(2, ℂ)` maps a point of the ideal simplex with
vertices `v i` into the ideal simplex with vertices `g • v i`. -/
theorem smul_mem_idealSimplex (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → OnePoint ℂ)
    {p : UpperHalfSpace} (hp : p ∈ idealSimplex v) :
    g • p ∈ idealSimplex fun i => Matrix.SpecialLinearGroup.toGL g • v i := by
  obtain ⟨c, hc, h⟩ := hp
  choose κ hκ hM using fun i => exists_smul_idealPointMatrix g (v i)
  refine ⟨fun i => c i * κ i, fun i => mul_nonneg (hc i) (hκ i).le, ?_⟩
  rw [herm_smul_point, h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM, smul_smul]

open Pointwise in
/-- **Isometry invariance.**  The Poincaré extension of a matrix `g` of `SL(2, ℂ)` maps the ideal
simplex with vertices `v i` onto the ideal simplex with vertices `g • v i`, the images of the
vertices under the Möbius transformation of `g`. -/
theorem smul_idealSimplex (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → OnePoint ℂ) :
    g • idealSimplex v = idealSimplex fun i => Matrix.SpecialLinearGroup.toGL g • v i := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact smul_mem_idealSimplex g v hp
  · intro hq
    refine ⟨g⁻¹ • q, ?_, smul_inv_smul g q⟩
    have := smul_mem_idealSimplex g⁻¹ _ hq
    simpa only [map_inv, inv_smul_smul] using this

/-- The null matrices of the images of four points at infinity under a Möbius transformation are
linearly independent if those of the four points are. -/
theorem linearIndependent_idealPointMatrix_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {v : Fin 4 → OnePoint ℂ} (h : LinearIndependent ℝ fun i => idealPointMatrix (v i)) :
    LinearIndependent ℝ fun i =>
      idealPointMatrix (Matrix.SpecialLinearGroup.toGL g • v i) := by
  choose κ hκ hM using fun i => exists_smul_idealPointMatrix g (v i)
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  have hG : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hG' : (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        1 := by
    rw [← Matrix.conjTranspose_mul, hG, Matrix.conjTranspose_one]
  have key : ∀ i, idealPointMatrix (v i) =
      κ i • (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        idealPointMatrix (Matrix.SpecialLinearGroup.toGL g • v i) *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) := by
    intro i
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hM i]
    simp only [Matrix.mul_assoc]
    rw [hG', Matrix.mul_one, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  have h1 : ∑ i, (c i / κ i) • idealPointMatrix (v i) = 0 := by
    calc ∑ i, (c i / κ i) • idealPointMatrix (v i)
        = ∑ i, ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (c i • idealPointMatrix (Matrix.SpecialLinearGroup.toGL g • v i)) *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [key i]
          rw [smul_smul, div_mul_cancel₀ _ (hκ i).ne', Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hc, Matrix.mul_zero, Matrix.zero_mul]
  have h2 := h _ h1 i
  rw [div_eq_zero_iff] at h2
  exact h2.resolve_right (hκ i).ne'

open Pointwise in
/-- **Isometry invariance.**  The image of an ideal tetrahedron under the Poincaré extension of a
matrix of `SL(2, ℂ)` is an ideal tetrahedron. -/
theorem IsIdealTetrahedron.smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {T : Set UpperHalfSpace} (hT : IsIdealTetrahedron T) : IsIdealTetrahedron (g • T) := by
  obtain ⟨v, hv, rfl⟩ := hT
  exact ⟨_, linearIndependent_idealPointMatrix_smul g hv, smul_idealSimplex g v⟩

/-- The null matrices of `∞` and of three points `a`, `b`, `c` of the boundary plane which are
not on a line are linearly independent over `ℝ`. -/
theorem linearIndependent_idealPointMatrix_infty {a b c : ℂ}
    (h : ((b - a) * conj (c - a)).im ≠ 0) :
    LinearIndependent ℝ fun i => idealPointMatrix
      (![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] i) := by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  rw [sum_smul_idealPointMatrix_infty] at hk
  have h00 := congrFun (congrFun hk 0) 0
  have h01 := congrFun (congrFun hk 0) 1
  have h11 := congrFun (congrFun hk 1) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.zero_apply] at h00 h01 h11
  have h11' : k 1 + k 2 + k 3 = 0 := by exact_mod_cast h11
  have h00' : k 0 + k 1 * Complex.normSq a + k 2 * Complex.normSq b + k 3 * Complex.normSq c =
      0 := by exact_mod_cast h00
  have hre := congrArg Complex.re h01
  have him := congrArg Complex.im h01
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im] at hre him
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    at h
  have hD2 : k 2 * ((b.re - a.re) * -(c.im - a.im) + (b.im - a.im) * (c.re - a.re)) = 0 := by
    linear_combination (-(c.im - a.im)) * hre + (c.re - a.re) * him +
      (a.re * (c.im - a.im) - a.im * (c.re - a.re)) * h11'
  have hD3 : k 3 * ((b.re - a.re) * -(c.im - a.im) + (b.im - a.im) * (c.re - a.re)) = 0 := by
    linear_combination (b.im - a.im) * hre - (b.re - a.re) * him +
      (a.im * (b.re - a.re) - a.re * (b.im - a.im)) * h11'
  have h2 : k 2 = 0 := (mul_eq_zero.1 hD2).resolve_right h
  have h3 : k 3 = 0 := (mul_eq_zero.1 hD3).resolve_right h
  have h1 : k 1 = 0 := by rw [h2, h3] at h11'; linarith
  have h0 : k 0 = 0 := by rw [h1, h2, h3] at h00'; linarith
  intro i
  fin_cases i <;> assumption

/-- The null matrices of `∞` and of three points `a`, `b`, `c` of the boundary plane are linearly
independent over `ℝ` exactly when the three points are not on a line. -/
theorem linearIndependent_idealPointMatrix_infty_iff {a b c : ℂ} :
    (LinearIndependent ℝ fun i => idealPointMatrix
      (![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] i)) ↔
      ((b - a) * conj (c - a)).im ≠ 0 := by
  refine ⟨fun h h0 => ?_, linearIndependent_idealPointMatrix_infty⟩
  rw [Fintype.linearIndependent_iff] at h
  -- a real number `r` with `b - a = r (c - a)`, or `c = a`
  by_cases hca : c = a
  · have := h ![0, 1, 0, -1] (by
      rw [sum_smul_idealPointMatrix_infty, hca]
      ext i j
      fin_cases i <;> fin_cases j <;> simp) 1
    simp at this
  · have hn : Complex.normSq (c - a) ≠ 0 := fun e =>
      hca (sub_eq_zero.1 (Complex.normSq_eq_zero.1 e))
    set r : ℝ := ((b - a) * conj (c - a)).re / Complex.normSq (c - a) with hr
    have hb : b - a = r * (c - a) := by
      have h1 : (b - a) * conj (c - a) = (((b - a) * conj (c - a)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using h0)
      have h2 : (Complex.normSq (c - a) : ℂ) ≠ 0 := by exact_mod_cast hn
      have h3 : (c - a) * conj (c - a) = (Complex.normSq (c - a) : ℂ) := Complex.mul_conj _
      rw [hr]
      push_cast
      rw [← h1, ← h3]
      have h4 : conj (c - a) ≠ 0 := fun e => by
        rw [e, mul_zero] at h3
        exact h2 h3.symm
      have h5 : c - a ≠ 0 := sub_ne_zero.2 hca
      field_simp
    have := h ![-((r - 1) * Complex.normSq a + Complex.normSq b + -r * Complex.normSq c),
      r - 1, 1, -r] (by
        rw [sum_smul_idealPointMatrix_infty]
        have hb' : conj b - conj a = r * (conj c - conj a) := by
          have := congrArg conj hb
          simpa using this
        ext i j
        fin_cases i <;> fin_cases j
        · simp
          ring
        · simp
          linear_combination hb
        · simp
          linear_combination hb'
        · simp) 2
    simp at this

/-- An ideal simplex whose first two vertices are distinct is not empty: it contains a point of
the geodesic line joining them. -/
theorem idealSimplex_nonempty {v : Fin 4 → OnePoint ℂ} (h : v 0 ≠ v 1) :
    (idealSimplex v).Nonempty := by
  have two : ∀ (p : UpperHalfSpace) (r : ℝ), 0 ≤ r →
      HalfSpaceAux.herm p.z p.t = r • idealPointMatrix (v 0) + r • idealPointMatrix (v 1) →
      (idealSimplex v).Nonempty := by
    intro p r hr hp
    refine ⟨p, ![r, r, 0, 0], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hr]
    · rw [hp]
      simp [Fin.sum_univ_four]
  rcases hv0 : v 0 with _ | x <;> rcases hv1 : v 1 with _ | y
  · exact absurd (hv0.trans hv1.symm) h
  · refine two (UpperHalfSpace.mk y 1 one_pos) 1 zero_le_one ?_
    rw [hv0, hv1]
    change HalfSpaceAux.herm y 1 = (1 : ℝ) • idealPointMatrix ∞ + (1 : ℝ) • idealPointMatrix y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm, add_comm]
  · refine two (UpperHalfSpace.mk x 1 one_pos) 1 zero_le_one ?_
    rw [hv0, hv1]
    change HalfSpaceAux.herm x 1 = (1 : ℝ) • idealPointMatrix x + (1 : ℝ) • idealPointMatrix ∞
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm]
  · have hxy : x ≠ y := fun e => h (by rw [hv0, hv1, e])
    have ht : 0 < ‖x - y‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      positivity
    refine two (UpperHalfSpace.mk ((x + y) / 2) (‖x - y‖ / 2) ht) (1 / ‖x - y‖)
      (by positivity) ?_
    rw [hv0, hv1]
    change HalfSpaceAux.herm ((x + y) / 2) (‖x - y‖ / 2) =
      (1 / ‖x - y‖) • idealPointMatrix x + (1 / ‖x - y‖) • idealPointMatrix y
    have hn : (‖x - y‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.2 (sub_ne_zero.2 hxy)).ne'
    have hsq : ((‖x - y‖ : ℝ) : ℂ) ^ 2 = (x - y) * conj (x - y) := by
      rw [Complex.mul_conj, ← Complex.sq_norm]
      push_cast
      rfl
    ext i j
    fin_cases i <;> fin_cases j
    · simp [HalfSpaceAux.herm]
      rw [div_pow, hsq]
      simp only [Complex.normSq_eq_conj_mul_self, map_add, map_sub]
      field_simp
      ring
    · simp [HalfSpaceAux.herm]
      field_simp
    · simp [HalfSpaceAux.herm]
      field_simp
      rw [Complex.conj_ofNat]
    · simp [HalfSpaceAux.herm]
      field_simp
      ring

/-- An ideal tetrahedron is not empty. -/
theorem IsIdealTetrahedron.nonempty {T : Set UpperHalfSpace} (hT : IsIdealTetrahedron T) :
    T.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := hT
  refine idealSimplex_nonempty fun h => ?_
  have := hv.injective (a₁ := 0) (a₂ := 1) (by simp only [h])
  exact absurd this (by decide)

/-- A similarity `x ↦ s x + d` of the boundary plane, with `s ≠ 0`, is the Möbius transformation
of a matrix of `SL(2, ℂ)`, which fixes the point `∞`. -/
theorem exists_moebius_similarity {s : ℂ} (hs : s ≠ 0) (d : ℂ) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      Matrix.SpecialLinearGroup.toGL g • (∞ : OnePoint ℂ) = ∞ ∧
        ∀ k : ℂ, Matrix.SpecialLinearGroup.toGL g • (k : OnePoint ℂ) =
          ((s * k + d : ℂ) : OnePoint ℂ) := by
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l ^ 2 = s :=
    ⟨s ^ ((2 : ℕ) : ℂ)⁻¹, Complex.cpow_nat_inv_pow s two_ne_zero⟩
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hs (by rw [← hl]; simp)
  have hdet : (!![l, d / l; 0, l⁻¹] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    ring
  obtain ⟨g, hg⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) = !![l, d / l; 0, l⁻¹] := ⟨⟨_, hdet⟩, rfl⟩
  have e : (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![l, d / l; 0, l⁻¹] := hg
  refine ⟨g, ?_, fun k => ?_⟩
  · rw [OnePoint.smul_infty_eq_ite, e]
    exact if_pos rfl
  · rw [OnePoint.smul_some_eq_ite, e]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    rw [if_neg (inv_ne_zero hl0)]
    congr 1
    rw [← hl]
    field_simp

/-- Every point at infinity is moved to the point `∞` by the Möbius transformation of a matrix
of `SL(2, ℂ)`. -/
theorem exists_moebius_smul_eq_infty (x : OnePoint ℂ) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, Matrix.SpecialLinearGroup.toGL g • x = ∞ := by
  by_cases h0 : x = ∞
  · exact ⟨1, by rw [map_one, one_smul, h0]⟩
  · obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h0
    have hdet : (!![0, -1; 1, -y] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [Matrix.det_fin_two_of]
      ring
    obtain ⟨g, hg⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, -y] := ⟨⟨_, hdet⟩, rfl⟩
    have e : (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, -1; 1, -y] := hg
    refine ⟨g, ?_⟩
    rw [OnePoint.smul_some_eq_ite, e]
    simp

open Pointwise in
/-- **Similar triangles give congruent simplices.**  For a similarity `x ↦ s x + d` of the
boundary plane, with `s ≠ 0`, there is a matrix of `SL(2, ℂ)` whose Poincaré extension maps the
ideal simplex with vertices `∞`, `a`, `b`, `c` onto the one with vertices `∞`, `s a + d`,
`s b + d`, `s c + d`. -/
theorem exists_smul_idealSimplex_similarity {s : ℂ} (hs : s ≠ 0) (d a b c : ℂ) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] =
        idealSimplex ![∞, ((s * a + d : ℂ) : OnePoint ℂ), ((s * b + d : ℂ) : OnePoint ℂ),
          ((s * c + d : ℂ) : OnePoint ℂ)] := by
  obtain ⟨g, hg, hcoe⟩ := exists_moebius_similarity hs d
  refine ⟨g, ?_⟩
  rw [smul_idealSimplex]
  congr 1
  funext i
  fin_cases i
  · exact hg
  · exact hcoe a
  · exact hcoe b
  · exact hcoe c

open Pointwise in
/-- **Moving a vertex to `∞`.**  Every ideal tetrahedron is mapped by the Poincaré extension of a
matrix of `SL(2, ℂ)` onto an ideal simplex with one vertex at `∞` and three vertices `a`, `b`, `c`
in the boundary plane. -/
theorem IsIdealTetrahedron.exists_smul_eq_idealSimplex_infty {T : Set UpperHalfSpace}
    (hT : IsIdealTetrahedron T) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b c : ℂ),
      g • T = idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨g, hg⟩ := exists_moebius_smul_eq_infty (v 0)
  have hv' := linearIndependent_idealPointMatrix_smul g hv
  have hne : ∀ i : Fin 4, i ≠ 0 → ∃ a : ℂ, Matrix.SpecialLinearGroup.toGL g • v i = a := by
    intro i hi
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1
      (fun h : Matrix.SpecialLinearGroup.toGL g • v i = ∞ =>
        hi (hv'.injective (by simp only [h, hg])))
    exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := hne 1 (by decide)
  obtain ⟨b, hb⟩ := hne 2 (by decide)
  obtain ⟨c, hc⟩ := hne 3 (by decide)
  refine ⟨g, a, b, c, ?_⟩
  rw [smul_idealSimplex]
  congr 1
  funext i
  fin_cases i
  · exact hg
  · exact ha
  · exact hb
  · exact hc

/-- The triangle `0`, `1`, `(sin β / sin γ) e^{iα}`: the side from the third vertex to `1` is
`(sin α / sin γ) e^{-iβ}`, when `α + β + γ = π`. -/
theorem one_sub_angleVertex {α β γ : ℝ} (h : α + β + γ = Real.pi) (hγ : Real.sin γ ≠ 0) :
    1 - angleVertex α β γ =
      (Real.sin α / Real.sin γ : ℝ) * Complex.exp (-(β * Complex.I)) := by
  have hs : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [← Real.sin_add, show γ = Real.pi - (α + β) by linarith, Real.sin_pi_sub]
  have e1 : Complex.exp (α * Complex.I) = Real.cos α + Real.sin α * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have e2 : Complex.exp (-(β * Complex.I)) = Real.cos β - Real.sin β * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [angleVertex, e1, e2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.sub_im]
    field_simp
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.sub_re]
    field_simp
    ring

/-! ### The vertices and the points of an ideal simplex -/

/-- On the geodesic line joining two distinct points at infinity `x` and `y` there are points
whose Hermitian matrices are positive multiples of the sums `M(x) + M(y)` and `M(x) + 4 M(y)`
of the null matrices of the two points. -/
theorem exists_herm_eq_smul_add {x y : OnePoint ℂ} (hxy : x ≠ y) :
    ∃ (p₁ p₂ : UpperHalfSpace) (r₁ r₂ : ℝ), 0 < r₁ ∧ 0 < r₂ ∧
      HalfSpaceAux.herm p₁.z p₁.t = r₁ • (idealPointMatrix x + idealPointMatrix y) ∧
      HalfSpaceAux.herm p₂.z p₂.t =
        r₂ • (idealPointMatrix x + (4 : ℝ) • idealPointMatrix y) := by
  rcases x with _ | a <;> rcases y with _ | b
  · exact absurd rfl hxy
  · refine ⟨UpperHalfSpace.mk b 1 one_pos, UpperHalfSpace.mk b (1 / 2) (by norm_num), 1, 1 / 2,
      one_pos, by norm_num, ?_, ?_⟩
    · change HalfSpaceAux.herm b 1 =
        (1 : ℝ) • (idealPointMatrix ∞ + idealPointMatrix (b : OnePoint ℂ))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm, add_comm]
    · change HalfSpaceAux.herm b (1 / 2) =
        (1 / 2 : ℝ) • (idealPointMatrix ∞ + (4 : ℝ) • idealPointMatrix (b : OnePoint ℂ))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm] <;> ring
  · refine ⟨UpperHalfSpace.mk a 1 one_pos, UpperHalfSpace.mk a 2 two_pos, 1, 1 / 2,
      one_pos, by norm_num, ?_, ?_⟩
    · change HalfSpaceAux.herm a 1 =
        (1 : ℝ) • (idealPointMatrix (a : OnePoint ℂ) + idealPointMatrix ∞)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm]
    · change HalfSpaceAux.herm a 2 =
        (1 / 2 : ℝ) • (idealPointMatrix (a : OnePoint ℂ) + (4 : ℝ) • idealPointMatrix ∞)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm] <;> ring
  · have hab : a ≠ b := fun e => hxy (by rw [e])
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    have hn : (‖a - b‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hsq : ((‖a - b‖ : ℝ) : ℂ) ^ 2 = (a - b) * conj (a - b) := by
      rw [Complex.mul_conj, ← Complex.sq_norm]
      push_cast
      rfl
    refine ⟨UpperHalfSpace.mk ((a + b) / 2) (‖a - b‖ / 2) (by positivity),
      UpperHalfSpace.mk ((a + 4 * b) / 5) (2 * ‖a - b‖ / 5) (by positivity),
      1 / ‖a - b‖, 1 / (2 * ‖a - b‖), by positivity, by positivity, ?_, ?_⟩
    · change HalfSpaceAux.herm ((a + b) / 2) (‖a - b‖ / 2) =
        (1 / ‖a - b‖) • (idealPointMatrix (a : OnePoint ℂ) + idealPointMatrix (b : OnePoint ℂ))
      ext i j
      fin_cases i <;> fin_cases j
      · simp [HalfSpaceAux.herm]
        rw [div_pow, hsq]
        simp only [Complex.normSq_eq_conj_mul_self, map_add, map_sub]
        field_simp
        ring
      · simp [HalfSpaceAux.herm]
        field_simp
      · simp [HalfSpaceAux.herm]
        field_simp
        rw [Complex.conj_ofNat]
      · simp [HalfSpaceAux.herm]
        field_simp
        ring
    · change HalfSpaceAux.herm ((a + 4 * b) / 5) (2 * ‖a - b‖ / 5) =
        (1 / (2 * ‖a - b‖)) •
          (idealPointMatrix (a : OnePoint ℂ) + (4 : ℝ) • idealPointMatrix (b : OnePoint ℂ))
      ext i j
      fin_cases i <;> fin_cases j
      · simp [HalfSpaceAux.herm]
        rw [div_pow, mul_pow, hsq]
        simp only [Complex.normSq_eq_conj_mul_self, map_add, map_sub, map_mul,
          Complex.conj_ofNat]
        field_simp
        ring
      · simp [HalfSpaceAux.herm]
        field_simp
      · simp [HalfSpaceAux.herm]
        field_simp
        simp only [Complex.conj_ofNat]
        ring
      · simp [HalfSpaceAux.herm]
        field_simp
        ring

/-- The null matrix of each vertex of an ideal simplex with four distinct vertices is a real
combination of the Hermitian matrices of two points of the simplex, taken on an edge at this
vertex. -/
theorem idealPointMatrix_mem_span_herm {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (i : Fin 4) :
    idealPointMatrix (v i) ∈ Submodule.span ℝ
      ((fun p : UpperHalfSpace => HalfSpaceAux.herm p.z p.t) '' idealSimplex v) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
  obtain ⟨p₁, p₂, r₁, r₂, hr₁, hr₂, h₁, h₂⟩ :=
    exists_herm_eq_smul_add (x := v i) (y := v j) fun e => hj (hv e).symm
  have hsum : ∀ s t : ℝ, ∑ k, (Pi.single i s + Pi.single j t : Fin 4 → ℝ) k •
      idealPointMatrix (v k) = s • idealPointMatrix (v i) + t • idealPointMatrix (v j) := by
    intro s t
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hnn : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ k, 0 ≤ (Pi.single i s + Pi.single j t : Fin 4 → ℝ) k := by
    intro s t hs ht k
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  have hp₁ : p₁ ∈ idealSimplex v :=
    ⟨_, hnn r₁ r₁ hr₁.le hr₁.le, by rw [hsum, h₁, smul_add]⟩
  have hp₂ : p₂ ∈ idealSimplex v :=
    ⟨_, hnn r₂ (r₂ * 4) hr₂.le (by positivity), by rw [hsum, h₂, smul_add, smul_smul]⟩
  have key : idealPointMatrix (v i) = (4 / (3 * r₁)) • HalfSpaceAux.herm p₁.z p₁.t -
      (1 / (3 * r₂)) • HalfSpaceAux.herm p₂.z p₂.t := by
    rw [h₁, h₂, smul_smul, smul_smul, smul_add, smul_add, smul_smul,
      show 4 / (3 * r₁) * r₁ = 4 / 3 by field_simp, show 1 / (3 * r₂) * r₂ = 1 / 3 by field_simp]
    module
  rw [key]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₁, hp₁, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₂, hp₂, rfl⟩))

/-- If the ideal simplex of four points at infinity in general position is the ideal simplex of
four points `u 0, …, u 3`, then these are in general position too. -/
theorem linearIndependent_idealPointMatrix_of_idealSimplex_eq {u v : Fin 4 → OnePoint ℂ}
    (hv : LinearIndependent ℝ fun i => idealPointMatrix (v i))
    (h : idealSimplex u = idealSimplex v) :
    LinearIndependent ℝ fun i => idealPointMatrix (u i) := by
  set W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Submodule.span ℝ (Set.range fun i => idealPointMatrix (u i)) with hW
  have hvinj : Function.Injective v := fun a b e => hv.injective (by simp only [e])
  have hmem : ∀ i, idealPointMatrix (v i) ∈ W := by
    intro i
    refine Submodule.span_le.2 ?_ (idealPointMatrix_mem_span_herm hvinj i)
    rintro _ ⟨p, hp, rfl⟩
    rw [← h] at hp
    obtain ⟨c, -, hc⟩ := hp
    change HalfSpaceAux.herm p.z p.t ∈ W
    rw [hc]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hli : LinearIndependent ℝ fun i => (⟨idealPointMatrix (v i), hmem i⟩ : W) :=
    LinearIndependent.of_comp W.subtype hv
  have h4 : Fintype.card (Fin 4) ≤ Module.finrank ℝ W := hli.fintype_card_le_finrank
  exact linearIndependent_iff_card_le_finrank_span.2 h4

end Hyperbolic
