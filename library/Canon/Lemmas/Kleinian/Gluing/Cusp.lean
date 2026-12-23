/-
Parabolic elements of the hyperbolic plane and the inequality of Shimizu.
-/
import Canon.Lemmas.Geometry.Hyperbolic.PlaneIsometry
import Canon.Lemmas.Hyperbolic.Jorgensen
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Parabolic elements of the plane

In coordinates in which a parabolic element is triangular it is a translation, a parabolic element
that does not fix `∞` moves high points far, and in a discrete group with a translation by `b` the
lower left entries that are not zero are at least `1 / |b|` in absolute value.

## Main results

* `Kleinian.Gluing.sinh_half_dist_smul_eq`: the displacement of a point.
* `Kleinian.Gluing.one_le_abs_mul_apply_one_zero`: the inequality of Shimizu.
* `Kleinian.Gluing.exists_conj_apply_one_zero_eq_zero`: triangular coordinates.
* `Kleinian.Gluing.finite_setOf_dist_le`: bounded displacements are finitely many.
-/

open Matrix UpperHalfPlane Set Filter Topology
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The displacement of a point, through the quadratic of the fixed points. -/
theorem sinh_half_dist_smul_eq (g : SL(2, ℝ)) (z : ℍ) :
    Real.sinh (dist z (g • z) / 2) = ‖fixQuadratic g z‖ / (2 * z.im) := by
  have h := cosh_dist_smul g z
  rw [show dist z (g • z) = 2 * (dist z (g • z) / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]
    at h
  refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 (by positivity)) (by positivity) two_ne_zero).1 ?_
  rw [div_pow, Complex.sq_norm]
  field_simp at h ⊢
  linarith

/-- The displacement by a triangular matrix with equal eigenvalues. -/
theorem sinh_half_dist_smul_of_eq_zero {g : SL(2, ℝ)} (hc : g 1 0 = 0) (had : g 0 0 = g 1 1)
    (z : ℍ) : Real.sinh (dist z (g • z) / 2) = |g 0 1| / (2 * z.im) := by
  rw [sinh_half_dist_smul_eq, fixQuadratic, hc, had]
  simp

/-- A triangular matrix of trace `±2` has equal eigenvalues `±1`. -/
theorem apply_eq_of_trace_sq {g : SL(2, ℝ)} (hc : g 1 0 = 0) (hg : (g 0 0 + g 1 1) ^ 2 = 4) :
    g 0 0 = g 1 1 ∧ g 0 0 ^ 2 = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [det_fin_two] at h
  rw [hc, mul_zero, sub_zero] at hdet
  have h : g 0 0 = g 1 1 := by nlinarith [sq_nonneg (g 0 0 - g 1 1)]
  exact ⟨h, by rw [h] at hdet; rw [h, sq]; exact hdet⟩

/-- A triangular matrix of trace `±2` other than `±1` is a translation. -/
theorem apply_zero_one_ne_zero {g : SL(2, ℝ)} (hc : g 1 0 = 0) (hg : (g 0 0 + g 1 1) ^ 2 = 4)
    (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 1 ≠ 0 := by
  intro hb
  obtain ⟨had, ha⟩ := apply_eq_of_trace_sq hc hg
  rcases sq_eq_one_iff.1 ha with h | h
  · refine h1 (Subtype.ext (Matrix.ext fun i j => ?_))
    fin_cases i <;> fin_cases j <;> simp [hc, hb, ← had, h]
  · refine h2 (Subtype.ext (Matrix.ext fun i j => ?_))
    fin_cases i <;> fin_cases j <;> simp [hc, hb, ← had, h]

/-- Coordinates taking `∞` to `u`. -/
def poleMatrix (u : ℝ) : SL(2, ℝ) :=
  ⟨!![u, -1; 1, 0], by simp [det_fin_two]⟩

/-- A parabolic element becomes triangular in suitable coordinates. -/
theorem exists_conj_apply_one_zero_eq_zero {g : SL(2, ℝ)} (hg : (g 0 0 + g 1 1) ^ 2 = 4) :
    ∃ M : SL(2, ℝ), (M⁻¹ * g * M) 1 0 = 0 := by
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · exact ⟨1, by simpa using hc⟩
  set u := (g 0 0 - g 1 1) / (2 * g 1 0) with hu
  refine ⟨poleMatrix u, ?_⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [det_fin_two] at h
  have key : ∀ N : SL(2, ℝ), (N⁻¹ * g * N) 1 0 =
      -N 1 0 * (g 0 0 * N 0 0 + g 0 1 * N 1 0) + N 0 0 * (g 1 0 * N 0 0 + g 1 1 * N 1 0) := by
    intro N
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    ring
  rw [key]
  show -(1 : ℝ) * (g 0 0 * u + g 0 1 * 1) + u * (g 1 0 * u + g 1 1 * 1) = 0
  rw [hu]
  field_simp
  linear_combination -hg + 4 * hdet

/-- **Shimizu's inequality**: in a discrete group with a triangular element of equal eigenvalues
and upper right entry `b`, the lower left entry of every element is zero or at least `1 / |b|`. -/
theorem one_le_abs_mul_apply_one_zero {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    {A h : SL(2, ℝ)} (hA : A ∈ Γ) (hh : h ∈ Γ) (hA0 : A 1 0 = 0)
    (hAt : (A 0 0 + A 1 1) ^ 2 = 4) (hb : A 0 1 ≠ 0) (hc : h 1 0 ≠ 0) :
    1 ≤ |A 0 1 * h 1 0| := by
  by_contra hlt
  set f : SL(2, ℝ) →* SL(2, ℂ) := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)
  have hf : ∀ g i j, f g i j = (g i j : ℂ) := fun g i j => rfl
  have hdisc : DiscreteTopology (Γ.map f) := by
    have hre : Continuous fun x : Γ.map f => fun i j => ((x : SL(2, ℂ)) i j).re :=
      continuous_pi fun i => continuous_pi fun j => Complex.continuous_re.comp
        ((continuous_induced_dom.comp continuous_subtype_val).matrix_elem i j)
    have hmem : ∀ x : Γ.map f, ∃ y : Γ, f y = x := fun x => by
      obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.1 x.2; exact ⟨⟨y, hy⟩, hxy⟩
    choose y hy using hmem
    have hyc : Continuous y := by
      refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
      refine hre.congr fun x => funext fun i => funext fun j => ?_
      simp only [← hy x, hf, Complex.ofReal_re]
      rfl
    exact DiscreteTopology.of_continuous_injective hyc fun a b hab =>
      Subtype.ext (by rw [← hy a, ← hy b, hab])
  obtain ⟨had, ha⟩ := apply_eq_of_trace_sq hA0 hAt
  have hτ : (f A).val.trace ^ 2 = 4 := by
    rw [trace_fin_two, hf, hf, ← Complex.ofReal_add, ← Complex.ofReal_pow, hAt]
    norm_num
  have haC : (A 0 0 : ℂ) ^ 2 = 1 := by exact_mod_cast ha
  have hdetC : (h 0 0 : ℂ) * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have h' := h.det_coe; rw [det_fin_two] at h'; exact_mod_cast h'
  have hγ : (f A * f h * (f A)⁻¹ * (f h)⁻¹ : SL(2, ℂ)).val.trace - 2 =
      ((A 0 1 * h 1 0) ^ 2 : ℝ) := by
    obtain ⟨i00, i01, i10, i11⟩ := Hyperbolic.Jorgensen.inv_apply_two (f A)
    obtain ⟨j00, j01, j10, j11⟩ := Hyperbolic.Jorgensen.inv_apply_two (f h)
    simp only [trace_fin_two, Hyperbolic.Jorgensen.mul_apply_two, i00, i01, i10, i11, j00, j01,
      j10, j11, hf, hA0, ← had]
    push_cast
    linear_combination (2 * (A 0 0 : ℂ) ^ 2) * hdetC + 2 * haC
  have hJ := Hyperbolic.jorgensen_inequality (H := Γ.map f) (Subgroup.mem_map_of_mem f hA)
    (Subgroup.mem_map_of_mem f hh) (by
      rw [hτ, sub_self, norm_zero, zero_add, hγ, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (A 0 1 * h 1 0), not_le.1 hlt])
  rw [hτ, show (4 : ℂ) - 2 = 2 by norm_num, or_self, ← sub_eq_zero, hγ] at hJ
  simp [hb, hc] at hJ

/-- Only finitely many elements of a discrete group move a point at most a given distance. -/
theorem finite_setOf_dist_le (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (p : ℍ) (R : ℝ) :
    {g : SL(2, ℝ) | g ∈ Γ ∧ dist p (g • p) ≤ R}.Finite := by
  have hK := isCompact_closedBall p R
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_singleton (x := p)) hK
  refine (h.image fun x : Γ => (x : SL(2, ℝ))).subset fun g hg => ?_
  refine ⟨(⟨g, hg.1⟩ : Γ), ?_, rfl⟩
  refine ⟨g • p, ⟨p, rfl, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact hg.2

end Kleinian.Gluing

end
