/-
The gap of the operators at the reducible critical points on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Crossing
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Datum
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.MeanZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector

/-!
# The gap at the reducible critical points

At a critical point in the boundary of the blow-up the extended Hessian is symmetric and invertible
on constants, and on sections of mean zero it is close to the free operator.  So neither it nor its
adjoint has an imaginary eigenvalue.

## Main results

* `TorusCube.eq_zero_of_isWeakEigenvector_datum`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Module Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open UniformSpace
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (IsWeakEigenvector)
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {p : ℍ[ℝ]} (hm : ∀ k, m k ≠ 0) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p) (h0 : s + ν ⬝ᵥ m + β ≠ 0)

/-- The inner product of constant variations. -/
private def constantInner (x y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) : ℝ :=
  x.1 * y.1 + x.2.1 ⬝ᵥ y.2.1 + ⟪x.2.2, y.2.2⟫

include hs in
/-- The Hessian of a critical point is symmetric on constants. -/
private theorem constantInner_constantHessian (x y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    constantInner (constantHessian ν β m p x) y = constantInner x (constantHessian ν β m p y) := by
  have h1 : (fun k => 4 * m k * x.2.1 k) ⬝ᵥ y.2.1 = x.2.1 ⬝ᵥ fun k => 4 * m k * y.2.1 k :=
    Finset.sum_congr rfl fun k _ => by ring
  have h2 := inner_unitI_mul_mul x.2.2 y.2.2
  simp only [constantInner, constantHessian, h1, hs, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h2,
    real_inner_comm p x.2.2, real_inner_comm p y.2.2, real_inner_comm (p * unitI) x.2.2]
  ring

include hm hp hs h0 in
/-- The Hessian of a critical point is injective on constants. -/
private theorem eq_zero_of_constantHessian_eq_zero {x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]}
    (h : constantHessian ν β m p x = 0) : x = 0 := by
  obtain ⟨ξ, b, Φ⟩ := x
  obtain ⟨h1, h2, h3⟩ : -⟪p * unitI, Φ⟫ = 0 ∧ (fun k => 4 * m k * b k) = 0 ∧
      unitI * Φ * unitI - ⟪p, unitI * p * unitI⟫ • Φ - (2 * ⟪Φ, unitI * p * unitI⟫) • p +
        ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, Φ⟫) • p - ξ • (p * unitI) = 0 :=
    ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpi : ⟪p, p * unitI⟫ = 0 := by
    have := inner_mul_unitI p p
    rw [real_inner_comm p (p * unitI)] at this
    linarith
  have hii : ⟪p * unitI, p * unitI⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_mul, hp, show ‖unitI‖ = 1 from norm_imQ_single 0]
    norm_num
  have hsi : unitI * (p * unitI) * unitI = s • (p * unitI) := by
    rw [← mul_assoc, hs, smul_mul_assoc]
  rw [hs, real_inner_smul_right, real_inner_smul_right, hpp, mul_one, real_inner_comm p Φ] at h3
  have h4 := congrArg (fun z => ⟪p, z⟫) h3
  have h5 := congrArg (fun z => ⟪p * unitI, z⟫) h3
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_unitI_mul_mul, hs, hsi,
    real_inner_smul_left, hpp, hpi, hii, inner_zero_right, real_inner_comm p (p * unitI)] at h4 h5
  have hξ : ξ = 0 := by linarith
  have hx : ⟪p, Φ⟫ = 0 := by
    refine (mul_eq_zero_iff_left h0).1 ?_
    linarith
  have hb : b = 0 := funext fun k => by simpa [hm k] using congrFun h2 k
  rw [hx, hξ] at h3
  have hΦ := eq_smul_add_smul (n := Φ) hp hs (by simpa [sub_eq_zero] using h3)
  rw [hx, neg_eq_zero.1 h1, zero_smul, zero_smul, add_zero] at hΦ
  rw [hξ, hb, hΦ]
  rfl

include hm hp hs h0 in
/-- **The Hessian of a critical point has no imaginary eigenvalue on constants.** -/
private theorem eq_zero_of_constantHessian {x y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} {τ : ℝ}
    (hx : constantHessian ν β m p x = -τ • y) (hy : constantHessian ν β m p y = τ • x) :
    x = 0 ∧ y = 0 := by
  by_cases hτ : τ = 0
  · rw [hτ, neg_zero, zero_smul] at hx
    rw [hτ, zero_smul] at hy
    exact ⟨eq_zero_of_constantHessian_eq_zero hm hp hs h0 hx,
      eq_zero_of_constantHessian_eq_zero hm hp hs h0 hy⟩
  have h1 := constantInner_constantHessian (ν := ν) (m := m) (β := β) hs x y
  have h2 (c : ℝ) (x y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) : constantInner (c • x) y = c * constantInner x y ∧
      constantInner x (c • y) = c * constantInner x y := by
    simp [constantInner, mul_add, real_inner_smul_left, real_inner_smul_right, mul_assoc,
      mul_left_comm]
  have h3 (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
      0 ≤ constantInner x x ∧ (constantInner x x = 0 → x = 0) := by
    have a1 := mul_self_nonneg x.1
    have a2 : 0 ≤ x.2.1 ⬝ᵥ x.2.1 := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have a3 := real_inner_self_nonneg (x := x.2.2)
    refine ⟨add_nonneg (add_nonneg a1 a2) a3, fun h => ?_⟩
    have h : x.1 * x.1 + x.2.1 ⬝ᵥ x.2.1 + ⟪x.2.2, x.2.2⟫ = 0 := h
    exact Prod.ext (mul_self_eq_zero.1 (by linarith)) (Prod.ext
      (dotProduct_self_eq_zero.1 (by linarith)) ((inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)))
  rw [hx, hy, (h2 _ _ _).1, (h2 _ _ _).2] at h1
  have h4 : constantInner x x + constantInner y y = 0 := by
    refine (mul_eq_zero_iff_left hτ).1 ?_
    linarith
  exact ⟨(h3 x).2 (by linarith [(h3 x).1, (h3 y).1]), (h3 y).2 (by linarith [(h3 x).1, (h3 y).1])⟩

/-- The operators on constants. -/
private theorem valueCoeff_add_meanCoeff (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    valueCoeff p (extendedValue x) + meanCoeff ν β m p (extendedValue x) =
      extendedValue (constantHessian ν β m p x) := by
  rw [valueCoeff_apply, meanCoeff_apply, ← map_add]
  refine congrArg _ (Prod.ext (zero_add _) (Prod.ext (funext fun k => ?_) ?_))
  · show x.2.1 k + (4 * m k - 1) * x.2.1 k = 4 * m k * x.2.1 k
    ring
  · simp only [Prod.snd_add, constantHessian]
    module

/-- Sections which solve the equation of an imaginary eigenvalue with a small term vanish. -/
theorem eq_zero_of_small {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T A : End ℝ S} (hT : T.IsSymmetric) {μ c τ : ℝ} (hc : 0 ≤ c) (hcμ : c < μ) {v w : S}
    (hv : μ * ‖v‖ ≤ ‖T v‖) (hw : μ * ‖w‖ ≤ ‖T w‖) (hAv : ‖A v‖ ≤ c * ‖v‖) (hAw : ‖A w‖ ≤ c * ‖w‖)
    (h1 : A v - T v = -τ • w) (h2 : A w - T w = τ • v) : v = 0 ∧ w = 0 := by
  have e1 : A v = T v - τ • w := by rw [sub_eq_add_neg, ← neg_smul, ← h1, add_sub_cancel]
  have e2 : A w = T w + τ • v := by rw [← h2, add_sub_cancel]
  have e3 : ‖A v‖ ^ 2 + ‖A w‖ ^ 2 = ‖T v‖ ^ 2 + ‖T w‖ ^ 2 + τ ^ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [e1, e2, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, hT v w, real_inner_comm]
    ring
  have hμ : 0 ≤ μ := hc.trans hcμ.le
  have e4 := pow_le_pow_left₀ (by positivity) hv 2
  have e5 := pow_le_pow_left₀ (by positivity) hw 2
  have e6 := pow_le_pow_left₀ (norm_nonneg _) hAv 2
  have e7 := pow_le_pow_left₀ (norm_nonneg _) hAw 2
  have e8 : 0 ≤ τ ^ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by positivity
  have e9 : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 0 := by
    have h3 : 0 < μ ^ 2 - c ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hcμ hc two_ne_zero)
    refine le_antisymm (nonpos_of_mul_nonpos_right ?_ h3) (by positivity)
    nlinarith
  constructor <;> refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_) <;>
    linarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖]

section Sections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
  (direction isLocalFrameOn_torus (torusFrame 0))}

include hm hp hs h0

/-- The gap for the measurable space of the torus. -/
private theorem eq_zero_of_isWeakEigenvector_cube
    {Q Q' : End ℝ (FrameFields isLocalFrameOn_torus SpinorPair)}
    (hQ : ∀ v : FrameFields isLocalFrameOn_torus SpinorPair,
      extendedSection (deformedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0
        (cubePoint m 0 p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ}
    {x y : Completion (FrameFields isLocalFrameOn_torus SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 := by
  have u0 := contMDiff_torusFrame (d := 3) 0
  have u1 := torusFrame_ne_zero (d := 3) 0
  have hT := solvableOperator_of_frame u0 u1 (hn := hn)
  set A := valueTerm isLocalFrameOn_torus (valueCoeff p)
  have h1 : A + valueTerm isLocalFrameOn_torus (meanCoeff ν β m p) *
      meanTerm isLocalFrameOn_torus = Q := LinearMap.ext fun v => by
    have h2 := DFunLike.coe_injective ((haveOperators_cube (hn := hn) (m := fun _ => m)
      (p := fun _ => p) (fun _ => hp) ⊤ v).symm.trans (hQ v))
    exact sub_left_inj.1 h2
  obtain ⟨_, hb, -⟩ := add_mem (valueTerm_mem_adjointableTerms (hT := hT) u0 u1 (valueCoeff p))
    (mul_mem (valueTerm_mem_adjointableTerms u0 u1 (meanCoeff ν β m p))
      meanTerm_mem_adjointableTerms)
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq (hasSmoothCore_of_frame u0 u1)
    (fun n => h1 ▸ (hb n).1) hQQ'
  have hv : Q v - freeOperator hn v = -τ • w := by simpa using hv
  have hw : Q w - freeOperator hn w = τ • v := by simpa using hw
  have key {v w : FrameFields isLocalFrameOn_torus SpinorPair} {c : ℝ}
      (h : Q v - freeOperator hn v = c • w) : constantHessian ν β m p
        (extendedValue.symm (∫ y, v y ∂haar 3)) = c • extendedValue.symm (∫ y, w y ∂haar 3) := by
    have h2 := congrArg (meanTerm isLocalFrameOn_torus) h
    rw [map_sub, meanTerm_freeOperator, sub_zero, map_smul, ← h1, LinearMap.add_apply, map_add,
      Module.End.mul_apply, meanTerm_valueTerm, meanTerm_valueTerm, meanTerm_meanTerm,
      meanTerm_apply, meanTerm_apply, frameVolume_torusFrame_eq_haar] at h2
    have h3 := DFunLike.congr_fun h2 (0 : FlatTorus 3)
    have h4 := valueCoeff_add_meanCoeff (ν := ν) (m := m) (β := β) (p := p)
      (extendedValue.symm (∫ y, v y ∂haar 3))
    rw [extendedValue.apply_symm_apply] at h4
    rw [← extendedValue.injective.eq_iff, ← h4, map_smul, extendedValue.apply_symm_apply]
    exact h3
  obtain ⟨h2, h3⟩ := eq_zero_of_constantHessian hm hp hs h0 (key hv) (key hw)
  have hM {v : FrameFields isLocalFrameOn_torus SpinorPair}
      (h : extendedValue.symm (∫ y, v y ∂haar 3) = 0) : meanTerm isLocalFrameOn_torus v = 0 := by
    rw [meanTerm_apply, frameVolume_torusFrame_eq_haar, extendedValue.symm.map_eq_zero_iff.1 h,
      map_zero]
  have hA {v : FrameFields isLocalFrameOn_torus SpinorPair}
      (h : meanTerm isLocalFrameOn_torus v = 0) : A v = Q v := by
    rw [← h1, LinearMap.add_apply, Module.End.mul_apply, h, map_zero, add_zero]
  obtain ⟨rfl, rfl⟩ := eq_zero_of_small (A := A) hT.isSymmetric (by norm_num : (0 : ℝ) ≤ 3)
    (by linarith [Real.pi_gt_d2] : 3 < 2 * Real.pi) (two_pi_mul_norm_le v (hM h2))
    (two_pi_mul_norm_le w (hM h3)) (norm_valueTerm_valueCoeff_le v hp)
    (norm_valueTerm_valueCoeff_le w hp) (by rwa [hA (hM h2)]) (by rwa [hA (hM h3)])
  exact ⟨Completion.coe_zero, Completion.coe_zero⟩

private theorem eq_zero_of_isWeakEigenvector_borel [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] {Q Q' : End ℝ (FrameFields isLocalFrameOn_torus SpinorPair)}
    (hQ : ∀ v : FrameFields isLocalFrameOn_torus SpinorPair,
      extendedSection (deformedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0
        (cubePoint m 0 p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ}
    {x y : Completion (FrameFields isLocalFrameOn_torus SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 := by
  obtain rfl : i = FlatTorus.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm
  exact eq_zero_of_isWeakEigenvector_cube hm hp hs h0 hQ hQQ' h

end Sections

/-- **The gap at the critical points**: the adjoint of the operator has no imaginary eigenvalue. -/
theorem eq_zero_of_isWeakEigenvector_datum (hm : ∀ k, m k ≠ 0) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (h0 : s + ν ⬝ᵥ m + β ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
    {Q Q' : End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    (hQ : ∀ v : FrameFields datum.isLocalFrameOn SpinorPair,
      extendedSection (deformedHessian datum.isLocalFrameOn datum.field (cubePerturbation ν β) 0
        (cubePoint m 0 p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ}
    {x y : Completion (FrameFields datum.isLocalFrameOn SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 :=
  @eq_zero_of_isWeakEigenvector_borel ν m β s p hm hp hs h0 hn (borel (FlatTorus 3))
    (@BorelSpace.mk _ _ (borel _) rfl) Q Q' hQ hQQ' τ x y h

end FurtherTheory.TorusCube
