/-
The gap of the operators at irreducible critical points on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Equation
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.VertexGap

/-!
# The gap at the critical points

On constants the extended Hessian of a critical point has real eigenvalues, and none of them is
zero.  On sections of mean zero it is close to the free operator.  So neither it nor its adjoint has
an imaginary eigenvalue.

## Main result

* `RadialCube.eq_zero_of_isWeakEigenvector_datum`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Module Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open UniformSpace
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (IsWeakEigenvector)
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open FurtherTheory.TorusCube

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.RadialCube

variable {β κ s r : ℝ} {m : Fin 3 → ℝ} {p n : ℍ[ℝ]}

/-- Real eigenvalues which are not zero are not imaginary. -/
private theorem eq_zero_of_mul_eq {c τ x y : ℝ} (hc : c ≠ 0) (hx : c * x = -τ * y)
    (hy : c * y = τ * x) : x = 0 ∧ y = 0 := by
  have h1 : 0 < c ^ 2 + τ ^ 2 := by positivity
  exact ⟨(mul_eq_zero.1 (by linear_combination c * hx - τ * hy :
    (c ^ 2 + τ ^ 2) * x = 0)).resolve_left h1.ne', (mul_eq_zero.1 (by
      linear_combination τ * hx + c * hy : (c ^ 2 + τ ^ 2) * y = 0)).resolve_left h1.ne'⟩

/-- The Hessian on constants in a frame. -/
private theorem radialHessian_coordinates
    (F : IsMovingFrame (fun _ => p) (fun _ => n) (fun _ => s) fun _ => 0) (b : ℝ)
    (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    (radialHessian b r m p x).1 = -((1 + r ^ 2) * ⟪p * unitI, x.2.2⟫) ∧
      (∀ k, (radialHessian b r m p x).2.1 k = 4 * m k * x.2.1 k) ∧
      ⟪p, (radialHessian b r m p x).2.2⟫ = (s + b) * ⟪p, x.2.2⟫ ∧
      ⟪p * unitI, (radialHessian b r m p x).2.2⟫ = -x.1 ∧
      ⟪n, (radialHessian b r m p x).2.2⟫ = -2 * s * ⟪n, x.2.2⟫ ∧
      ⟪n * unitI, (radialHessian b r m p x).2.2⟫ = -2 * s * ⟪n * unitI, x.2.2⟫ := by
  have h := F.hasDerivAt_coordinates (ν := 0) (β := b) (m := fun _ => m) (t := 0)
    (hasDerivAt_const (0 : ℝ) x) (zero_add _)
  have hr : (radialHessian b r m p x).2 = (constantHessian 0 b m p x).2 := add_zero _
  rw [hr]
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h
  have e1 (k : Fin 3) := (k1 k).unique (hasDerivAt_const (0 : ℝ) (x.2.1 k))
  have e2 := k2.unique (hasDerivAt_const (0 : ℝ) _)
  have e3 := k3.unique (hasDerivAt_const (0 : ℝ) _)
  have e4 := k4.unique (hasDerivAt_const (0 : ℝ) _)
  have e5 := k5.unique (hasDerivAt_const (0 : ℝ) _)
  have e6 := k6.unique (hasDerivAt_const (0 : ℝ) _)
  simp only [zero_dotProduct, add_zero] at e2
  have e7 : (radialHessian b r m p x).1 =
      (constantHessian 0 b m p x).1 - r ^ 2 * ⟪p * unitI, x.2.2⟫ := (sub_eq_add_neg _ _).symm
  refine ⟨?_, fun k => by linarith [e1 k], by linarith, by linarith, by linarith, by linarith⟩
  rw [e7]
  linarith

/-- **The Hessian of a critical point has no imaginary eigenvalue on constants.** -/
private theorem eq_zero_of_radialHessian (hm : ∀ k, m k ≠ 0) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) {b τ : ℝ} (h0 : s + b ≠ 0) {x y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]}
    (hx : radialHessian b r m p x = -τ • y) (hy : radialHessian b r m p y = τ • x) :
    x = 0 ∧ y = 0 := by
  obtain ⟨n, F⟩ := exists_isMovingFrame hp hs
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := radialHessian_coordinates (r := r) (m := m) F b x
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := radialHessian_coordinates (r := r) (m := m) F b y
  have hs0 : -2 * s ≠ 0 := by
    have := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
    rintro h
    nlinarith
  rw [hx] at x1 x2 x3 x4 x5 x6
  rw [hy] at y1 y2 y3 y4 y5 y6
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, real_inner_smul_right] at *
  have e2 (k : Fin 3) := eq_zero_of_mul_eq (mul_ne_zero four_ne_zero (hm k)) (x2 k).symm (y2 k).symm
  have e3 := eq_zero_of_mul_eq h0 x3.symm y3.symm
  have e5 := eq_zero_of_mul_eq hs0 x5.symm y5.symm
  have e6 := eq_zero_of_mul_eq hs0 x6.symm y6.symm
  have hr : 0 < 1 + r ^ 2 + τ ^ 2 := by positivity
  have e4 : ⟪p * unitI, x.2.2⟫ = 0 := (mul_eq_zero.1 (by linear_combination x1 + τ * y4 :
    (1 + r ^ 2 + τ ^ 2) * ⟪p * unitI, x.2.2⟫ = 0)).resolve_left hr.ne'
  have e4' : ⟪p * unitI, y.2.2⟫ = 0 := (mul_eq_zero.1 (by linear_combination y1 - τ * x4 :
    (1 + r ^ 2 + τ ^ 2) * ⟪p * unitI, y.2.2⟫ = 0)).resolve_left hr.ne'
  constructor
  · refine Prod.ext ?_ (Prod.ext (funext fun k => (e2 k).1) (F.ext 0 fun i => ?_))
    · simpa [e4'] using x4
    · fin_cases i <;> simp [e3, e4, e5, e6]
  · refine Prod.ext ?_ (Prod.ext (funext fun k => (e2 k).2) (F.ext 0 fun i => ?_))
    · simpa [e4] using y4
    · fin_cases i <;> simp [e3, e4', e5, e6]

/-- The operators on constants. -/
private theorem coeff_eq (b r : ℝ) (m : Fin 3 → ℝ) (p : ℍ[ℝ]) (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    (valueCoeff p + r ^ 2 • fixingCoeff p) (extendedValue x) +
      meanCoeff 0 b m p (extendedValue x) = extendedValue (radialHessian b r m p x) := by
  show valueCoeff p (extendedValue x) + r ^ 2 • fixingCoeff p (extendedValue x) + _ = _
  rw [valueCoeff_apply, meanCoeff_apply, fixingCoeff_apply, ← map_smul, ← map_add, ← map_add]
  refine congrArg _ (Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_))
  · simp [radialHessian, constantHessian]
    ring
  · simp [radialHessian, constantHessian]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, radialHessian, constantHessian, Prod.snd_zero]
    module

section Sections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
  (direction isLocalFrameOn_torus (torusFrame 0))}
  (hm : ∀ k, m k ≠ 0) (hr : 0 ≤ r) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
  (h0 : s + (β + 3 * κ * r ^ 2) ≠ 0) (hrπ : 3 + r ^ 2 < 2 * Real.pi)
include hm hr hp hs h0 hrπ

/-- The gap for the measurable space of the torus. -/
private theorem eq_zero_of_isWeakEigenvector_radialCube
    {Q Q' : End ℝ (FrameFields isLocalFrameOn_torus SpinorPair)}
    (hQ : ∀ v : FrameFields isLocalFrameOn_torus SpinorPair,
      extendedSection (deformedHessian isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) 0
        (cubePoint m r p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ}
    {x y : Completion (FrameFields isLocalFrameOn_torus SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 := by
  have u0 := contMDiff_torusFrame (d := 3) 0
  have u1 := torusFrame_ne_zero (d := 3) 0
  have hT := solvableOperator_of_frame u0 u1 (hn := hn)
  set b := β + 3 * κ * r ^ 2
  set A := valueTerm isLocalFrameOn_torus (valueCoeff p + r ^ 2 • fixingCoeff p)
  have h1 : A + valueTerm isLocalFrameOn_torus (meanCoeff 0 b m p) *
      meanTerm isLocalFrameOn_torus = Q := LinearMap.ext fun v => by
    have h2 := DFunLike.coe_injective ((haveOperators_radialCube (β := β) (κ := κ) (m := m)
      (hn := hn) (r := fun _ => r) (fun _ => hr) hp hs ⊤ v).symm.trans (hQ v))
    exact sub_left_inj.1 h2
  obtain ⟨_, hb, -⟩ := add_mem (valueTerm_mem_adjointableTerms (hT := hT) u0 u1
    (valueCoeff p + r ^ 2 • fixingCoeff p)) (mul_mem (valueTerm_mem_adjointableTerms u0 u1
      (meanCoeff 0 b m p)) meanTerm_mem_adjointableTerms)
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq (hasSmoothCore_of_frame u0 u1)
    (fun n => h1 ▸ (hb n).1) hQQ'
  have hv : Q v - freeOperator hn v = -τ • w := by simpa using hv
  have hw : Q w - freeOperator hn w = τ • v := by simpa using hw
  have key {v w : FrameFields isLocalFrameOn_torus SpinorPair} {c : ℝ}
      (h : Q v - freeOperator hn v = c • w) : radialHessian b r m p
        (extendedValue.symm (∫ y, v y ∂haar 3)) = c • extendedValue.symm (∫ y, w y ∂haar 3) := by
    have h2 := congrArg (meanTerm isLocalFrameOn_torus) h
    rw [map_sub, meanTerm_freeOperator, sub_zero, map_smul, ← h1, LinearMap.add_apply, map_add,
      Module.End.mul_apply, meanTerm_valueTerm, meanTerm_valueTerm, meanTerm_meanTerm,
      meanTerm_apply, meanTerm_apply, frameVolume_torusFrame_eq_haar] at h2
    have h3 := DFunLike.congr_fun h2 (0 : FlatTorus 3)
    have h4 := coeff_eq b r m p (extendedValue.symm (∫ y, v y ∂haar 3))
    rw [extendedValue.apply_symm_apply] at h4
    rw [← extendedValue.injective.eq_iff, ← h4, map_smul, extendedValue.apply_symm_apply]
    exact h3
  obtain ⟨h2, h3⟩ := eq_zero_of_radialHessian hm hp hs h0 (key hv) (key hw)
  have hM {v : FrameFields isLocalFrameOn_torus SpinorPair}
      (h : extendedValue.symm (∫ y, v y ∂haar 3) = 0) : meanTerm isLocalFrameOn_torus v = 0 := by
    rw [meanTerm_apply, frameVolume_torusFrame_eq_haar, extendedValue.symm.map_eq_zero_iff.1 h,
      map_zero]
  have hA {v : FrameFields isLocalFrameOn_torus SpinorPair}
      (h : meanTerm isLocalFrameOn_torus v = 0) : A v = Q v := by
    rw [← h1, LinearMap.add_apply, Module.End.mul_apply, h, map_zero, add_zero]
  have hc : 0 ≤ 3 + r ^ 2 := by positivity
  have hAc := norm_valueTerm_le (A := valueCoeff p + r ^ 2 • fixingCoeff p) hc
    (norm_coeff_apply_le hp le_rfl)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_small (A := A) hT.isSymmetric hc hrπ
    (two_pi_mul_norm_le v (hM h2)) (two_pi_mul_norm_le w (hM h3)) (hAc v) (hAc w)
    (by rwa [hA (hM h2)]) (by rwa [hA (hM h3)])
  exact ⟨Completion.coe_zero, Completion.coe_zero⟩

private theorem eq_zero_of_isWeakEigenvector_borel [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] {Q Q' : End ℝ (FrameFields isLocalFrameOn_torus SpinorPair)}
    (hQ : ∀ v : FrameFields isLocalFrameOn_torus SpinorPair,
      extendedSection (deformedHessian isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) 0
        (cubePoint m r p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ}
    {x y : Completion (FrameFields isLocalFrameOn_torus SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 := by
  obtain rfl : i = FlatTorus.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm
  exact eq_zero_of_isWeakEigenvector_radialCube hm hr hp hs h0 hrπ hQ hQQ' h

end Sections

/-- **The gap at the critical points**: the adjoint of the operator has no imaginary eigenvalue. -/
theorem eq_zero_of_isWeakEigenvector_datum (hm : ∀ k, m k ≠ 0) (hr : 0 ≤ r) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (h0 : s + (β + 3 * κ * r ^ 2) ≠ 0)
    (hrπ : 3 + r ^ 2 < 2 * Real.pi)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
    {Q Q' : End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    (hQ : ∀ v : FrameFields datum.isLocalFrameOn SpinorPair,
      extendedSection (deformedHessian datum.isLocalFrameOn datum.field (radialCube β κ) 0
        (cubePoint m r p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ}
    {x y : Completion (FrameFields datum.isLocalFrameOn SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 :=
  @eq_zero_of_isWeakEigenvector_borel β κ s r m p hn hm hr hp hs h0 hrπ (borel (FlatTorus 3))
    (@BorelSpace.mk _ _ (borel _) rfl) Q Q' hQ hQQ' τ x y h

end FurtherTheory.RadialCube
