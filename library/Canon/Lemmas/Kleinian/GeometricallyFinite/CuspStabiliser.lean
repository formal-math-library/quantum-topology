/-
Stabilisers of parabolic fixed points of discrete groups.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspFinite

/-!
# Stabilisers of parabolic fixed points

Let a parabolic element of a discrete group fix `x`.  With `x` at `∞` the stabiliser of `x` acts
on the plane by maps `z ↦ a z + b` with `|a| = 1`, and only finitely many of these have `|b|`
bounded.  So in a subgroup without parabolic elements at `x` the stabiliser of `x` is finite, and
`x` is not radial.

## Main results

* `Kleinian.not_isRadialPoint_of_isParabolic`: parabolic fixed points are not radial.
* `Kleinian.finite_stabilizer_of_forall_not_isParabolic`: subgroups without parabolic elements.
-/

noncomputable section

open Set Matrix Complex
open scoped MatrixGroups

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup SL(2, ℂ)} {G δ δ' τ : SL(2, ℂ)} {x : OnePoint ℂ}

/-- A parabolic fixed point of a discrete group is not radial. -/
theorem not_isRadialPoint_of_isParabolic [DiscreteTopology Γ] (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x) :
    ¬ IsRadialPoint Γ x := fun h => by
  obtain ⟨δ, hδ, hmem⟩ := exists_mem_shallowPoints hτ hpar hfix
  exact (h.moebius_mem hδ).notMem_shallowPoints hmem

/-- The factor by which an element fixing `G • ∞` turns the plane in the coordinates of `G`. -/
def cuspRot (G δ : SL(2, ℂ)) : ℂ := (G⁻¹ * δ * G) 0 0 ^ 2

/-- The translation part of an element fixing `G • ∞` in the coordinates of `G`. -/
def cuspShift (G δ : SL(2, ℂ)) : ℂ := (G⁻¹ * δ * G) 0 0 * (G⁻¹ * δ * G) 0 1

/-- The matrix of an element fixing `G • ∞` is upper triangular in the coordinates of `G`. -/
theorem apply_one_zero_eq_zero_of_fixed
    (h : moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty) : (G⁻¹ * δ * G) 1 0 = 0 := by
  rw [← moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, h,
    moebiusAtInfinity_inv_apply]

/-- The entries of a product. -/
theorem entry_mul (A B : SL(2, ℂ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- An element fixing a point fixes it also backwards. -/
theorem moebiusAtInfinity_inv_eq_self (h : moebiusAtInfinity δ x = x) :
    moebiusAtInfinity δ⁻¹ x = x := by
  conv_lhs => rw [← h]
  exact moebiusAtInfinity_inv_apply δ x

/-- The factors multiply. -/
theorem cuspRot_mul
    (h' : moebiusAtInfinity δ' (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty) :
    cuspRot G (δ * δ') = cuspRot G δ * cuspRot G δ' := by
  rw [cuspRot, cuspRot, cuspRot,
    show G⁻¹ * (δ * δ') * G = (G⁻¹ * δ * G) * (G⁻¹ * δ' * G) by group,
    entry_mul (G⁻¹ * δ * G) (G⁻¹ * δ' * G),
    apply_one_zero_eq_zero_of_fixed h', mul_zero, add_zero, mul_pow]

/-- The translation parts compose. -/
theorem cuspShift_mul
    (h' : moebiusAtInfinity δ' (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty) :
    cuspShift G (δ * δ') = cuspRot G δ * cuspShift G δ' + cuspShift G δ := by
  have hd := diag_mul_eq_one_of_lower_left_eq_zero _ (apply_one_zero_eq_zero_of_fixed h')
  rw [cuspShift, cuspShift, cuspShift, cuspRot,
    show G⁻¹ * (δ * δ') * G = (G⁻¹ * δ * G) * (G⁻¹ * δ' * G) by group,
    entry_mul (G⁻¹ * δ * G) (G⁻¹ * δ' * G), entry_mul (G⁻¹ * δ * G) (G⁻¹ * δ' * G),
    apply_one_zero_eq_zero_of_fixed h']
  linear_combination ((G⁻¹ * δ * G) 0 0 * (G⁻¹ * δ * G) 0 1) * hd

/-- An element fixing `G • ∞` that does not turn and is not parabolic does not translate. -/
theorem cuspShift_eq_zero_of_not_isParabolic
    (h : moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty)
    (ha : cuspRot G δ = 1) (hno : ¬ (δ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    cuspShift G δ = 0 := by
  by_contra hb
  refine hno ((isParabolic_conj_iff' G δ).1
    ((isParabolic_iff_fixed_infty (apply_one_zero_eq_zero_of_fixed h)).2 ?_))
  have hz : ∀ z : ℂ, moebiusAtInfinity (G⁻¹ * δ * G) (z : OnePoint ℂ) =
      ((z + cuspShift G δ : ℂ) : OnePoint ℂ) := fun z => by
    rw [moebiusAtInfinity_coe_of_upper (apply_one_zero_eq_zero_of_fixed h)]
    show ((cuspRot G δ * z + cuspShift G δ : ℂ) : OnePoint ℂ) = _
    rw [ha, one_mul]
  exact ⟨⟨((0 : ℂ) : OnePoint ℂ), fun e => hb (by simpa [hz] using e)⟩,
    fun z e => hb (by simpa [hz] using e)⟩

/-- Only finitely many elements fixing a parabolic fixed point of a discrete group have bounded
translation parts. -/
theorem finite_cuspShift_le [DiscreteTopology Γ] (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hτG : moebiusAtInfinity τ (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty) (B : ℝ) :
    {δ | δ ∈ Γ ∧ moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty ∧ ‖cuspShift G δ‖ ≤ B}.Finite := by
  refine (finite_dist_basePoint_le Γ
    (2 * dist basePoint (G • basePoint) + 2 * (max B 1) ^ 2)).subset ?_
  rintro δ ⟨hδ, hfix, hB⟩
  refine ⟨hδ, ?_⟩
  have h10 := apply_one_zero_eq_zero_of_fixed hfix
  have h00 := norm_apply_zero_zero_eq_one hτ hδ hpar hτG hfix
  have h11 : ‖(G⁻¹ * δ * G) 1 1‖ = 1 := by
    have := congrArg norm (diag_mul_eq_one_of_lower_left_eq_zero _ h10)
    rwa [norm_mul, h00, one_mul, norm_one] at this
  have h01 : ‖(G⁻¹ * δ * G) 0 1‖ ≤ B := by
    rwa [cuspShift, norm_mul, h00, one_mul] at hB
  have hd : dist basePoint ((G⁻¹ * δ * G) • basePoint) ≤ 2 * (max B 1) ^ 2 := by
    refine dist_le_of_norm_entry_le fun i j => ?_
    have := le_max_right B 1
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, h00, h11, h10, norm_zero]
    exacts [le_max_right _ _, h01.trans (le_max_left _ _), by linarith, le_max_right _ _]
  rw [mul_smul, mul_smul, ← dist_smul G, smul_inv_smul] at hd
  have h1 := dist_triangle4 basePoint (G • basePoint) (δ • G • basePoint) (δ • basePoint)
  rw [dist_smul δ, dist_comm (G • basePoint) basePoint] at h1
  linarith

/-- **In a subgroup without parabolic elements at a parabolic fixed point of a discrete group the
stabiliser of the point is finite.** -/
theorem finite_stabilizer_of_forall_not_isParabolic [DiscreteTopology Γ]
    {Γ' : Subgroup SL(2, ℂ)} (hle : Γ' ≤ Γ) (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x)
    (hno : ∀ δ ∈ Γ', moebiusAtInfinity δ x = x →
      ¬ (δ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    {δ | δ ∈ Γ' ∧ moebiusAtInfinity δ x = x}.Finite := by
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity G OnePoint.infty = x at hG
  subst hG
  obtain ⟨-, hτ1, hv⟩ := parabolic_coordinates hpar hfix
  change cuspRot G τ = 1 at hτ1
  change cuspShift G τ ≠ 0 at hv
  set v := cuspShift G τ
  have hnorm : ∀ δ ∈ Γ', moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty → ‖cuspRot G δ‖ = 1 := fun δ hδ hδG => by
    rw [cuspRot, norm_pow, norm_apply_zero_zero_eq_one hτ (hle hδ) hpar hfix hδG, one_pow]
  -- the images of `v` under the turns are finitely many
  refine Set.Finite.of_finite_fibers (fun δ => cuspRot G δ * v)
    (((finite_cuspShift_le hτ hpar hfix ‖v‖).image (cuspShift G)).subset ?_) ?_
  · rintro _ ⟨δ, ⟨hδ, hδG⟩, rfl⟩
    have hinv := moebiusAtInfinity_inv_eq_self hδG
    have hs := cuspShift_mul (δ := δ) hinv
    rw [mul_inv_cancel, show cuspShift G 1 = 0 by simp [cuspShift]] at hs
    have e : cuspShift G (δ * τ * δ⁻¹) = cuspRot G δ * v := by
      rw [cuspShift_mul hinv, cuspShift_mul hfix, cuspRot_mul hfix, hτ1, mul_one]
      linear_combination -hs
    refine ⟨δ * τ * δ⁻¹, ⟨mul_mem (mul_mem (hle hδ) hτ) (inv_mem (hle hδ)),
      by rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, hinv, hfix, hδG], ?_⟩, e⟩
    rw [e, norm_mul, hnorm δ hδ hδG, one_mul]
  · rintro _ ⟨δ₀, ⟨hδ₀, hδ₀G⟩, rfl⟩
    refine ((finite_cuspShift_le hτ hpar hfix 0).image (δ₀ * ·)).subset ?_
    rintro δ ⟨⟨hδ, hδG⟩, he⟩
    rw [mem_preimage, mem_singleton_iff, mul_left_inj' hv] at he
    have hfix' : moebiusAtInfinity (δ₀⁻¹ * δ) (moebiusAtInfinity G OnePoint.infty) =
        moebiusAtInfinity G OnePoint.infty := by
      rw [moebiusAtInfinity_mul, hδG, moebiusAtInfinity_inv_eq_self hδ₀G]
    refine ⟨δ₀⁻¹ * δ, ⟨mul_mem (inv_mem (hle hδ₀)) (hle hδ), hfix', ?_⟩,
      mul_inv_cancel_left δ₀ δ⟩
    have h1 : cuspRot G (δ₀⁻¹ * δ) = 1 := by
      have := cuspRot_mul (G := G) (δ := δ₀) hfix'
      rw [mul_inv_cancel_left, he] at this
      have hne : cuspRot G δ₀ ≠ 0 := norm_ne_zero_iff.1
        (by rw [hnorm δ₀ hδ₀ hδ₀G]; exact one_ne_zero)
      exact (mul_eq_left₀ hne).1 this.symm
    rw [cuspShift_eq_zero_of_not_isParabolic hfix' h1
      (hno _ (mul_mem (inv_mem hδ₀) hδ) hfix'), norm_zero]

end Kleinian
