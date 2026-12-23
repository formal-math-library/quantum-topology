/-
Comparing evolutions with equal first derivative, and the state of an almost eigenvector.
-/
import Canon.Lemmas.LatticeDynamics.CommutingNet
import Canon.Lemmas.LatticeDynamics.GappedVector

/-!
# Comparison of evolutions

Two evolutions of an element agree as well as the evolutions of its common derivative do; an
expectation in an almost eigenvector of the generator is almost constant.

* `LatticeDynamics.norm_heisenberg_sub_le_of_commutator_eq`: equal derivatives.
* `LatticeDynamics.heisenberg_add_of_commute`: generators with a part commuting with the element.
* `LatticeDynamics.norm_expectation_heisenberg_sub_le`: an almost eigenvector.
* `LatticeDynamics.norm_expectation_heisenberg_sub_add_le`: the first-order formula.
-/

open scoped InnerProductSpace

namespace LatticeDynamics

section CStar

variable {A : Type*} [CStarAlgebra A] {X Y : A}

/-- The derivative of an evolution is the evolution of the commutator. -/
theorem hasDerivAt_heisenberg_const (hX : IsSelfAdjoint X) (a : A) (t : ℝ) :
    HasDerivAt (fun s => heisenberg X s a)
      (heisenberg X t (Complex.I • (X * a - a * X))) t := by
  simpa using hasDerivAt_heisenberg hX (hasDerivAt_const t a)

/-- Evolutions whose derivatives are evolutions of one element are as close as those. -/
theorem norm_heisenberg_sub_le_of_commutator_eq (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    {a : A} (h : X * a - a * X = Y * a - a * Y) {t c : ℝ}
    (hc : ∀ s, |s| ≤ |t| → ‖heisenberg X s (Complex.I • (Y * a - a * Y)) -
      heisenberg Y s (Complex.I • (Y * a - a * Y))‖ ≤ c) :
    ‖heisenberg X t a - heisenberg Y t a‖ ≤ |t| * c := by
  have hd : ∀ s, HasDerivAt (fun s => heisenberg X s a - heisenberg Y s a)
      (heisenberg X s (Complex.I • (Y * a - a * Y)) -
        heisenberg Y s (Complex.I • (Y * a - a * Y))) s := fun s =>
    (h ▸ hasDerivAt_heisenberg_const hX a s).sub (hasDerivAt_heisenberg_const hY a s)
  have hs : ∀ s ∈ Set.uIcc (0 : ℝ) t, |s| ≤ |t| := fun s hs => by
    simpa using Set.abs_sub_left_of_mem_uIcc hs
  have := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun s h => hc s (hs s h)) Set.left_mem_uIcc
    Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, mul_comm c] using this

/-- A part of the generator commuting with the rest and with the element does not act. -/
theorem heisenberg_add_of_commute (h : Commute X Y) {a : A} (ha : Commute Y a) (t : ℝ) :
    heisenberg (X + Y) t a = heisenberg X t a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  set z := Complex.I * (t : ℂ)
  have hz : Commute (z • X) (z • Y) := (h.smul_left z).smul_right z
  simp only [heisenberg, smul_add, neg_add_rev]
  rw [NormedSpace.exp_add_of_commute hz, NormedSpace.exp_add_of_commute hz.symm.neg_left.neg_right]
  have hya : Commute (NormedSpace.exp (z • Y)) a := ((ha.smul_left z).exp_left)
  calc NormedSpace.exp (z • X) * NormedSpace.exp (z • Y) * a *
        (NormedSpace.exp (-(z • Y)) * NormedSpace.exp (-(z • X)))
      = NormedSpace.exp (z • X) * a * (NormedSpace.exp (z • Y) * NormedSpace.exp (-(z • Y))) *
          NormedSpace.exp (-(z • X)) := by
        simp only [← mul_assoc]
        rw [mul_assoc (NormedSpace.exp (z • X)), hya.eq, ← mul_assoc]
    _ = _ := by
        rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
          NormedSpace.exp_zero, mul_one]

end CStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {ψ : E}

/-- The expectation of an evolution is almost constant in an almost eigenvector of the generator. -/
theorem norm_expectation_heisenberg_sub_le (hψ : ‖ψ‖ = 1) {Q : E →L[ℂ] E} (hQ : IsSelfAdjoint Q)
    (C : E →L[ℂ] E) (s τ : ℝ) :
    ‖expectation ψ (heisenberg Q s C) - expectation ψ C‖ ≤
      2 * |s| * ‖Q ψ - (τ : ℂ) • ψ‖ * ‖C‖ := by
  set φ := NormedSpace.exp ((Complex.I * ((-s : ℝ) : ℂ)) • Q) ψ
  set z := Complex.exp (Complex.I * ((-s : ℝ) * τ : ℝ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hφ : ‖φ - z • ψ‖ ≤ |s| * ‖Q ψ - (τ : ℂ) • ψ‖ := by
    simpa [φ, z] using norm_exp_apply_sub_le hQ ψ (-s) τ
  have hE : expPropagator Q s = NormedSpace.exp ((Complex.I * ((-s : ℝ) : ℂ)) • Q) := by
    rw [expPropagator, Complex.ofReal_neg, mul_neg, neg_smul]
  have hω : expectation ψ (heisenberg Q s C) = ⟪φ, C φ⟫_ℂ := by
    rw [heisenberg_eq_conj hQ, hE, expectation, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hz' : ⟪z • ψ, C (z • ψ)⟫_ℂ = expectation ψ C := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz, expectation]
    simp
  rw [hω, ← hz']
  have hn : ‖φ‖ = 1 := by
    have hu := expPropagator_mem_unitary hQ s
    rw [hE] at hu
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hu, hψ]
  have hzn : ‖z • ψ‖ = 1 := by rw [norm_smul, hz, hψ, mul_one]
  calc ‖⟪φ, C φ⟫_ℂ - ⟪z • ψ, C (z • ψ)⟫_ℂ‖
      = ‖⟪φ - z • ψ, C φ⟫_ℂ + ⟪z • ψ, C (φ - z • ψ)⟫_ℂ‖ := by
        congr 1
        simp only [inner_sub_left, map_sub, inner_sub_right]
        ring
    _ ≤ ‖φ - z • ψ‖ * (‖C‖ * ‖φ‖) + ‖z • ψ‖ * (‖C‖ * ‖φ - z • ψ‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
          ((norm_inner_le_norm _ _).trans ?_))
        · gcongr; exact C.le_opNorm _
        · gcongr; exact C.le_opNorm _
    _ ≤ _ := by
        rw [hn, hzn]
        nlinarith [norm_nonneg C, norm_nonneg (φ - z • ψ)]

omit [FiniteDimensional ℂ E] in
/-- If the expectations of the evolved derivative stay near that of the derivative, the change of
the expectation is near the time times it. -/
theorem norm_expectation_heisenberg_sub_add_le {G : E →L[ℂ] E}
    (hG : IsSelfAdjoint G) (a : E →L[ℂ] E) {t c : ℝ}
    (hc : ∀ s, |s| ≤ |t| → ‖expectation ψ (heisenberg G s (Complex.I • (G * a - a * G))) -
      expectation ψ (Complex.I • (G * a - a * G))‖ ≤ c) :
    ‖expectation ψ (heisenberg G t a) - expectation ψ a -
      (t : ℂ) * expectation ψ (Complex.I • (G * a - a * G))‖ ≤ |t| * c := by
  set C := Complex.I • (G * a - a * G)
  let L : (E →L[ℂ] E) →L[ℝ] ℂ :=
    ((innerSL ℂ ψ).comp (ContinuousLinearMap.apply ℂ E ψ)).restrictScalars ℝ
  have hd : ∀ s, HasDerivAt (fun s : ℝ => expectation ψ (heisenberg G s a) -
      (s : ℂ) * expectation ψ C)
      (expectation ψ (heisenberg G s C) - expectation ψ C) s := fun s =>
    (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_heisenberg_const hG a s)).sub
      (by simpa using (hasDerivAt_id' s).ofReal_comp.mul_const (expectation ψ C))
  have hs : ∀ s ∈ Set.uIcc (0 : ℝ) t, |s| ≤ |t| := fun s hs => by
    simpa using Set.abs_sub_left_of_mem_uIcc hs
  have := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun s h => hc s (hs s h)) Set.left_mem_uIcc
    Set.right_mem_uIcc
  rw [sub_right_comm]
  simpa [Real.norm_eq_abs, mul_comm c] using this

end LatticeDynamics
