/-
Conical points and orbits near geodesics.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.Kleinian.ConicalNull

/-!
# Conical points and orbits near geodesics

A point of the plane is conical for a group as soon as orbit points of the base point lie within a
bounded distance of points arbitrarily far out on one geodesic that ends at it.  Hence the group
permutes its conical points.

## Main results

* `Kleinian.isConical_of_dist_axis`: the criterion.
* `Kleinian.IsConical.smul`: the images of conical points are conical.
* `Kleinian.countable_of_discrete`: discrete subgroups of `SL(2, ℂ)` are countable.
* `Kleinian.finite_dist_basePoint_le`: they have finitely many elements that move the base point
  by a bounded distance.
-/

open Filter Topology Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The image of a point of the plane under a matrix. -/
theorem toGL_smul_coe (g : SL(2, ℂ)) (z : ℂ) :
    SpecialLinearGroup.toGL g • (z : OnePoint ℂ) = if g 1 0 * z + g 1 1 = 0 then OnePoint.infty
      else (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) :=
  OnePoint.gl_smul_coe_eq_ite _ z

/-- The image of `∞` under a matrix. -/
theorem toGL_smul_infty (g : SL(2, ℂ)) :
    SpecialLinearGroup.toGL g • (OnePoint.infty : OnePoint ℂ) =
      if g 1 0 = 0 then OnePoint.infty else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) :=
  OnePoint.smul_infty_eq_ite _

/-- The matrix `rescale z r` carries the base point to `(z, r)`. -/
theorem rescale_smul_basePoint (z : ℂ) (r : ℝ) (hr : 0 < r) :
    rescale z r hr • basePoint = UpperHalfSpace.mk z r hr := by
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have e : rescale z r hr 0 0 = (Real.sqrt r : ℂ) ∧ rescale z r hr 0 1 = z / Real.sqrt r ∧
      rescale z r hr 1 0 = 0 ∧ rescale z r hr 1 1 = (Real.sqrt r : ℂ)⁻¹ := ⟨rfl, rfl, rfl, rfl⟩
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z, denom, e.1, e.2.1, e.2.2.1, e.2.2.2, basePoint_z, basePoint_t, mk_z]
    simp [Real.mul_self_sqrt hr.le]
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  · rw [smul_t, denom, e.2.2.1, e.2.2.2, basePoint_z, basePoint_t, mk_t]
    simp [Real.mul_self_sqrt hr.le]

/-- A point of the vertical axis is the image of the base point. -/
theorem rescale_zero_smul_basePoint (t : ℝ) (ht : 0 < t) :
    rescale 0 t ht • basePoint = UpperHalfSpace.mk 0 t ht :=
  rescale_smul_basePoint 0 t ht

/-- The entries of a matrix that moves the base point by at most `C` are at most `2 cosh C`. -/
theorem norm_entry_le_of_dist {M : SL(2, ℂ)} {C : ℝ} (h : dist basePoint (M • basePoint) ≤ C)
    (i j : Fin 2) : ‖M i j‖ ≤ 2 * Real.cosh C := by
  have hC : 0 ≤ C := dist_nonneg.trans h
  have h1 : Real.cosh (dist basePoint (M • basePoint)) ≤ Real.cosh C := by
    rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hC]
  have h2 := Real.one_le_cosh C
  have hsum := normSq_entries_eq M
  simp only [normSq_eq_norm_sq] at hsum
  refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]

/-- A matrix with entries at most `C` moves the base point by at most `2 C²`. -/
theorem dist_le_of_norm_entry_le {M : SL(2, ℂ)} {C : ℝ} (h : ∀ i j, ‖M i j‖ ≤ C) :
    dist basePoint (M • basePoint) ≤ 2 * C ^ 2 := by
  have hsum := normSq_entries_eq M
  simp only [normSq_eq_norm_sq] at hsum
  have hd := dist_nonneg (x := basePoint) (y := M • basePoint)
  have h1 : dist basePoint (M • basePoint) ≤ Real.cosh (dist basePoint (M • basePoint)) := by
    rw [Real.cosh_eq]
    linarith [Real.quadratic_le_exp_of_nonneg hd,
      Real.add_one_le_exp (-dist basePoint (M • basePoint)),
      sq_nonneg (dist basePoint (M • basePoint) - 2)]
  nlinarith [norm_nonneg (M 0 0), norm_nonneg (M 0 1), norm_nonneg (M 1 0), norm_nonneg (M 1 1),
    h 0 0, h 0 1, h 1 0, h 1 1]

/-- **Orbit points near a geodesic ray make its end conical**: let `g` carry `0` to `z`.  If for
every `ε > 0` some orbit point of the base point is within `C` of `g • (0, t)` for some `t < ε`,
then `z` is conical. -/
theorem isConical_of_dist_axis {Γ : Subgroup SL(2, ℂ)} {g : SL(2, ℂ)} {z : ℂ} {C : ℝ}
    (hz : SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ))
    (h : ∀ ε > 0, ∃ t, ∃ ht : 0 < t, t < ε ∧ ∃ γ ∈ Γ,
      dist (γ • basePoint) (g • UpperHalfSpace.mk 0 t ht) ≤ C) :
    IsConical Γ z := by
  rw [toGL_smul_coe, mul_zero, mul_zero, zero_add, zero_add] at hz
  have hd : g 1 1 ≠ 0 := fun e => by simp [e] at hz
  rw [if_neg hd, OnePoint.coe_eq_coe, div_eq_iff hd] at hz
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  set K : ℝ := 1 + ‖g 1 0‖ / ‖g 1 1‖ with hK
  refine ⟨2 * (2 * Real.cosh C * K), fun ε hε => ?_⟩
  have hdn : 0 < ‖g 1 1‖ := norm_pos_iff.2 hd
  obtain ⟨t, ht, htε, γ, hγ, hdist⟩ := h (min 1 (ε * ‖g 1 1‖ ^ 2)) (lt_min one_pos (by positivity))
  set r : ℝ := t / ‖g 1 1‖ ^ 2 with hr_def
  have hr : 0 < r := by positivity
  refine ⟨r, hr, ?_, γ⁻¹, inv_mem hγ, ?_⟩
  · rw [hr_def, div_lt_iff₀ (by positivity)]
    exact htε.trans_le (min_le_right _ _)
  set M := γ⁻¹ * g * rescale 0 t ht with hM
  set N := (g * rescale 0 t ht)⁻¹ * rescale z r hr with hN
  have hMb : ∀ i j, ‖M i j‖ ≤ 2 * Real.cosh C := norm_entry_le_of_dist (by
    rw [hM, mul_smul, mul_smul, rescale_zero_smul_basePoint, ← dist_smul γ, smul_inv_smul]
    exact hdist)
  have hsr : Real.sqrt r = Real.sqrt t / ‖g 1 1‖ := by
    rw [hr_def, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hdn.le]
  have hst : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  have hnd : (‖g 1 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdn.ne'
  have hsq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  have hNe : N 0 0 = g 1 1 / ‖g 1 1‖ ∧ N 0 1 = 0 ∧ N 1 0 = -(g 1 0 * t / ‖g 1 1‖) ∧
      N 1 1 = ‖g 1 1‖ / g 1 1 := by
    simp only [hN, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    simp only [rescale, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      hsr, Complex.ofReal_div]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;>
      simp only [mul_zero, zero_mul, zero_add, add_zero, neg_zero]
    · linear_combination -(‖g 1 1‖ : ℂ) * hz
    · linear_combination -(g 1 0) * hsq
    · linear_combination (Real.sqrt t : ℂ) * hdet + (Real.sqrt t : ℂ) * g 1 0 * hz
  have hNb : ∀ i j, ‖N i j‖ ≤ K := fun i j => by
    have hc : 0 ≤ ‖g 1 0‖ / ‖g 1 1‖ := by positivity
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hNe.1, norm_div, Complex.norm_real, Real.norm_of_nonneg hdn.le, div_self hdn.ne', hK]
      linarith
    · rw [hNe.2.1, norm_zero, hK]
      linarith
    · rw [hNe.2.2.1, norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdn.le, Real.norm_of_nonneg ht.le, hK]
      have : ‖g 1 0‖ * t / ‖g 1 1‖ ≤ ‖g 1 0‖ / ‖g 1 1‖ := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (htε.le.trans (min_le_left _ _))) hdn.le
      linarith
    · rw [hNe.2.2.2, norm_div, Complex.norm_real, Real.norm_of_nonneg hdn.le, div_self hdn.ne',
        hK]
      linarith
  intro i j
  rw [show γ⁻¹ * rescale z r hr = M * N by rw [hM, hN]; group, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hNb 0 0)
  nlinarith [mul_le_mul (hMb i 0) (hNb 0 j) (norm_nonneg _) (by linarith [Real.one_le_cosh C]),
    mul_le_mul (hMb i 1) (hNb 1 j) (norm_nonneg _) (by linarith [Real.one_le_cosh C])]

/-- Conical points for a subgroup are conical for the group. -/
theorem IsConical.mono {Γ Γ' : Subgroup SL(2, ℂ)} (hle : Γ ≤ Γ') {z : ℂ} (h : IsConical Γ z) :
    IsConical Γ' z := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨r, hr, hrε, γ, hγ, hb⟩ := hC ε hε
  exact ⟨r, hr, hrε, γ, hle hγ, hb⟩

/-- The group permutes its conical points. -/
theorem IsConical.smul {Γ : Subgroup SL(2, ℂ)} {z z' : ℂ} (h : IsConical Γ z) {γ : SL(2, ℂ)}
    (hγ : γ ∈ Γ)
    (hz' : SpecialLinearGroup.toGL γ • (z : OnePoint ℂ) = (z' : OnePoint ℂ)) :
    IsConical Γ z' := by
  obtain ⟨C, hC⟩ := h
  refine isConical_of_dist_axis (g := γ * rescale z 1 one_pos) (C := 2 * C ^ 2) ?_ fun ε hε => ?_
  · rw [map_mul, mul_smul, rescale_smul, mul_zero, add_zero]
    exact hz'
  · obtain ⟨r, hr, hrε, δ, hδ, hb⟩ := hC ε hε
    refine ⟨r, hr, hrε, γ * δ⁻¹, mul_mem hγ (inv_mem hδ), ?_⟩
    have e : rescale z 1 one_pos • UpperHalfSpace.mk 0 r hr = rescale z r hr • basePoint := by
      rw [← rescale_zero_smul_basePoint r hr, ← mul_smul]
      congr 1
      have e1 : ∀ w u hu, rescale w u hu 0 0 = (Real.sqrt u : ℂ) ∧
          rescale w u hu 0 1 = w / Real.sqrt u ∧ rescale w u hu 1 0 = 0 ∧
          rescale w u hu 1 1 = (Real.sqrt u : ℂ)⁻¹ := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [e1, div_eq_mul_inv]
    rw [mul_smul, mul_smul, dist_smul, e, ← dist_smul δ, smul_inv_smul, ← mul_smul]
    exact dist_le_of_norm_entry_le hb

/-- A discrete subgroup of `SL(2, ℂ)` is countable. -/
theorem countable_of_discrete (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ] :
    (Γ : Set SL(2, ℂ)).Countable := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology SL(2, ℂ) :=
    SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Γ := IsEmbedding.subtypeVal.secondCountableTopology
  exact Set.countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- Only finitely many elements of a discrete subgroup move the base point by a bounded
distance. -/
theorem finite_dist_basePoint_le (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ] (R : ℝ) :
    {γ : SL(2, ℂ) | γ ∈ Γ ∧ dist basePoint (γ • basePoint) ≤ R}.Finite := by
  have hK := (isCompact_setOf_normSq_entries_le (2 * Real.cosh R)).inter_left
    (Subgroup.isClosed_of_discrete (H := Γ))
  refine (hK.finite ?_).subset ?_
  · exact (isDiscrete_iff_discreteTopology.2 ‹DiscreteTopology Γ›).mono Set.inter_subset_left
  · rintro γ ⟨hγ, hd⟩
    refine ⟨hγ, ?_⟩
    rw [Set.mem_ofPred_eq, normSq_entries_eq]
    have hR : 0 ≤ R := dist_nonneg.trans hd
    have : Real.cosh (dist basePoint (γ • basePoint)) ≤ Real.cosh R := by
      rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hR]
    linarith

end Kleinian
