/-
The tensor of a variation of the complex structure on the differentials of Lipschitz functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.TensorBound

/-!
# The tensor on the differentials of Lipschitz functions

In genus two and rank two the tensor of a variation of the complex structure is bounded on the
differentials of the functions that are Lipschitz continuous in the representation, up to the
reducible classes.

## Main results

* `FurtherTheory.Faithful.abs_dFunction_le`: the differential of a Lipschitz function.
* `FurtherTheory.Faithful.exists_bound_hitchinTensorValue`: the bound.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge MeasureTheory Set Filter
open Topology Metric Function Quaternion
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

/-- Reading a quaternion off a matrix does not increase the norm. -/
theorem norm_ofMatrixCLM_le (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖ofMatrixCLM A‖ ≤ ‖toVec A‖ := by
  have h1 : ‖ofMatrixCLM A‖ ^ 2 = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 := by
    obtain ⟨h1, h2, h3, h4⟩ := ofMatrixCLM_parts A
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def', h1, h2, h3, h4, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have h2 : ‖toVec A‖ ^ 2 = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rfl
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h1, h2]
  exact le_add_of_nonneg_right (by positivity)

/-- The differential of a function on the moduli space that is Lipschitz continuous in the
representation. -/
theorem abs_dFunction_le {Q : QuantumModuli 2 2 0} {f : irreducibleModuli 2 2 0 → ℝ}
    (hf : Q.IsSmoothFunction f) {L : ℝ} (hL : ∀ ρ ρ' : IrreducibleRep 2 2 0,
      |f ρ.toModuli - f ρ'.toModuli| ≤ L * ‖Tip.quad ρ.1 - Tip.quad ρ'.1‖)
    {ρ : IrreducibleRep 2 2 0}
    {T : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim 2 2))}
    (hT : letI := Q.charted; IsTangentMap ρ T) (c : ρ.tangentCocycles) {r : ℝ}
    (hr : ∀ x, ‖toVec (c.1 (FreeGroup.of x))‖ ≤ r) :
    |Q.dFunction f ρ.toModuli (T c)| ≤ |L| * r := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨γ, hγ, rfl, hc⟩ := exists_curve ρ c
  have h1 : HasDerivAt (fun t => f (γ t).toModuli) (Q.dFunction f (γ 0).toModuli (T c)) 0 := by
    have hd := (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff two_pos
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
    have h : HasFDerivAt (fun t => f (γ t).toModuli) (_ : ℝ →L[ℝ] ℝ) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hf.mdifferentiable (by simp)
        (γ 0).toModuli).hasMFDerivAt.comp (0 : ℝ) hd.hasMFDerivAt)
    refine h.hasDerivAt.congr_deriv (congrArg (Q.dFunction f (γ 0).toModuli) ?_)
    rw [show c = hγ.velocityCocycle rfl from Subtype.ext hc.symm]
    exact hT.mfderiv_eq γ hγ rfl
  have h2 : HasDerivAt (fun t => Tip.quad (γ t).1)
      (fun x => ofMatrixCLM (c.1 (FreeGroup.of x) * (tuple (γ 0) x).1)) 0 := by
    refine hasDerivAt_pi.2 fun x => ?_
    have h := hasDerivAt_pi.1 (hasDerivAt_values hγ) x
    rw [hc] at h
    exact ofMatrixCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have h3 : ‖fun x => ofMatrixCLM (c.1 (FreeGroup.of x) * (tuple (γ 0) x).1)‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonempty _).2 fun x => (norm_ofMatrixCLM_le _).trans
      (le_of_eq_of_le ?_ (hr x))
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (ofReal_injective ?_)
    have hu : (tuple (γ 0) x).1 * star (tuple (γ 0) x).1 = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (tuple (γ 0) x).2.1
    rw [norm_toVec_sq, norm_toVec_sq, star_mul, Matrix.trace_mul_comm, mul_assoc,
      ← mul_assoc (tuple (γ 0) x).1, hu, one_mul, Matrix.trace_mul_comm]
  refine (le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h1).abs
    ((hasDerivAt_iff_tendsto_slope.1 h2).norm.const_mul |L|)
      (Eventually.of_forall fun t => ?_)).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg L))
  beta_reduce
  rw [slope_def_module, slope_def_module, smul_eq_mul, abs_mul, norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((hL _ _).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)

/-- **The tensor is bounded on the differentials of Lipschitz functions** by a multiple of the
square of their constants, the same for all functions, all classes and all markings near a given
one. -/
theorem exists_bound_hitchinTensorValue (Q : QuantumModuli 2 2 0) {N : ℕ}
    (C : TeichmullerCoordinates 2 N) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ B, ∀ᶠ y in 𝓝 y₀, ∀ (i : Fin N) (L : ℝ) (f : irreducibleModuli 2 2 0 → ℝ),
      Q.IsSmoothFunction f → (∀ ρ ρ' : IrreducibleRep 2 2 0,
        |f ρ.toModuli - f ρ'.toModuli| ≤ L * ‖Tip.quad ρ.1 - Tip.quad ρ'.1‖) →
      ∀ m X, (∀ Y, Q.curvatureForm m X Y = Q.dFunction f m Y) →
        ‖hitchinTensorValue (Q.curvatureForm m)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
          (coordVariation Q C y i m) X‖ ≤ B * L ^ 2 := by
  let := Q.charted
  obtain ⟨B, hB⟩ := exists_norm_variationPairing_le Q C y₀
  refine ⟨B / 2, hB.mono fun y hy i L f hf hL m X hX => ?_⟩
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  set J : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim 2 2)) :=
    (Q.complexStructureData (C.lift y) (C.isTeichmullerPoint_lift y) ρ.toModuli).1
  let w : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℝ := curvatureMap Q ρ.toModuli X
  let lam : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ :=
    (2⁻¹ : ℂ) • (ofRealCLM ∘L w - I • (ofRealCLM ∘L w ∘L J))
  have hlam : ∀ v, lam v = 2⁻¹ * (w v - I * w (J v)) := fun v => rfl
  have hJ : ∀ v, J (J v) = -v :=
    (Q.complexStructureData (C.lift y) (C.isTeichmullerPoint_lift y) ρ.toModuli).2.1
  have h1 := hy i ρ lam (|L| / 2) (fun v => by
    change lam (J v) = I * lam v
    rw [hlam, hlam, hJ, map_neg]
    push_cast
    linear_combination (2⁻¹ * w (J v) : ℂ) * I_mul_I) fun T hT c r hr => by
      have h2 := (le_abs_self _).trans (abs_dFunction_le hf hL hT c hr)
      have h3 : (lam (T c)).re = 2⁻¹ * Q.dFunction f ρ.toModuli (T c) := by
        rw [hlam, ← hX]
        change (_ * ((Q.curvatureForm ρ.toModuli X (T c) : ℂ) - I * (w (J (T c)) : ℂ))).re = _
        simp
      rw [h3]
      linarith
  rw [variationPairing_self (X := X) fun v => (hlam v).trans (inv_mul_eq_div _ _), norm_div,
    div_pow, sq_abs, Complex.norm_ofNat] at h1
  linarith

end FurtherTheory.Faithful

end
