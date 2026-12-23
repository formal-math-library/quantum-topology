/-
The connections of half turns in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Areas
import Canon.Lemmas.FurtherProofs.SplitCircles.HalfTurn
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# The connections of half turns

A half turn of a bundle in split coordinates carries the flat connection of the coordinates to
another one.  The holonomies of this one through the discs are `1` where the weight is zero, and
`- 1` where it is `1` or `- 1`.  So it is critical for the perturbations by these holonomies.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHalfTurn.angleTransport_eq`: the transports.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHalfTurn.angleTransport_two_pi`: the holonomies.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHalfTurn.isCritical`: the connection is critical.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold NormedSpace

noncomputable section

namespace FurtherProofs

namespace SplitCircles.IsTurnWeight

variable {D : Set (ℝ × ℝ)} {e : ℍ[ℝ]} {χ : ℝ × ℝ → ℝ} (hχ : IsTurnWeight D e χ)
include hχ

theorem re_eq_zero : e.re = 0 := by rcases hχ.eq_or_eq with rfl | rfl <;> rfl

/-- The rotations about the unit. -/
theorem exp_smul (φ : ℝ) : exp (φ • e) = Real.cos φ + Real.sin φ • e := by
  have h1 : ‖e‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rcases hχ.eq_or_eq with rfl | rfl <;> norm_num
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hχ.re_eq_zero]), norm_smul, h1, mul_one,
    Real.norm_eq_abs, Real.cos_abs, smul_smul]
  rcases abs_cases φ with ⟨h, -⟩ | ⟨h, h2⟩
  · rw [h]
    rcases eq_or_ne φ 0 with rfl | h0
    · simp
    · rw [div_mul_cancel₀ _ h0]
  · rw [h, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ h2.ne]

end SplitCircles.IsTurnWeight

namespace Orbifold.QuaternionBundle.IsHalfTurn

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {D : Set (ℝ × ℝ)}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {e : ℍ[ℝ]}
  {χ : ℝ × ℝ → ℝ} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hV : F.IsHalfTurn q U e χ V b)
include hV

theorem isConnection [I.Boundaryless] : F.IsConnection b :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => hV.isBundleMap.isSmoothAt_shift (mem_univ x),
    hV.isBundleMap.re_eq_zero⟩

variable (hχ : IsTurnWeight D e χ)
include hχ

/-- A parallel frame of the connection. -/
theorem isFrame :
    IsFrame (T.onRegular.pullForm q U (b ∘ val)) fun p => exp (-turnAngle χ p • e) where
  continuousOn := by
    let : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ _
    exact (exp_continuous.comp
      ((contDiff_turnAngle hχ.contDiff).continuous.neg.smul continuous_const)).continuousOn
  norm x _ := by simp [Quaternion.norm_exp, hχ.re_eq_zero]
  hasDerivAt {t} x ht := by
    have h1 : HasDerivAt (fun s => turnAngle χ (s, x)) (fderiv ℝ (turnAngle χ) (t, x) (1, 0)) t :=
      ((contDiff_turnAngle hχ.contDiff).differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt
        (f := fun s => (s, x)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    refine ((hasDerivAt_exp_smul_const' e (-turnAngle χ (t, x))).scomp t h1.neg).congr_deriv ?_
    rw [hV.pullForm_eq ⟨ht, mem_univ x⟩, smul_mul_assoc, neg_smul]

/-- The connection is flat. -/
theorem curvature_eq_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v w : ℝ × ℝ × ℝ) :
    SplitCircles.curvature (T.onRegular.pullForm q U (b ∘ val)) p v w = 0 := by
  have h1 : T.onRegular.pullForm q U (b ∘ val) =ᶠ[𝓝 p] fun p =>
      (fderiv ℝ (turnAngle χ) p).smulRight e :=
    Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun p hp =>
      ContinuousLinearMap.ext fun v => hV.pullForm_eq hp v
  have h2 : ContDiffAt ℝ 2 (turnAngle χ) p :=
    (contDiff_infty.1 (contDiff_turnAngle hχ.contDiff) 2).contDiffAt
  have h3 : HasFDerivAt (fun p => (fderiv ℝ (turnAngle χ) p).smulRight e) _ p :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℝ) ℍ[ℝ]).flip e).hasFDerivAt.comp p
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [SplitCircles.curvature, h1.fderiv_eq, h1.eq_of_nhds, h3.fderiv]
  simp [(h2.isSymmSndFDerivAt (by simp)) v w, smul_smul, mul_comm]

variable [I.Boundaryless] [CompactSpace X] (h : F.IsSplit D q U) (hD : IsOpen D)
  (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
include h hD hD'

/-- **The transports through the discs.** -/
theorem angleTransport_eq {x : ℝ × ℝ} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    angleTransport (T.onRegular.pullForm q U (b ∘ val)) x t =
      exp ((turnAngle χ (0, x) - turnAngle χ (t, x)) • e) := by
  let : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ _
  have h0 (φ φ' : ℝ) : Commute (φ • e) (φ' • e) := ((Commute.refl e).smul_left _).smul_right _
  rw [sub_eq_neg_add, add_smul, exp_add_of_commute (h0 _ _),
    (hV.isFrame hχ).eq_angleTransport_mul (h.isConnection hD hD' hV.isConnection) hD hx ht,
    mul_assoc, ← exp_add_of_commute (h0 _ _), neg_smul, neg_add_cancel, exp_zero, mul_one]

/-- **The holonomies through the discs.** -/
theorem angleTransport_two_pi {x : ℝ × ℝ} (hx : x ∈ D) :
    angleTransport (T.onRegular.pullForm q U (b ∘ val)) x (2 * Real.pi) =
      (Real.cos (Real.pi * χ x) : ℍ[ℝ]) := by
  obtain ⟨s, hs, h1⟩ := hχ.eventually_eq (subset_closure hx)
  have h2 : Real.sin (Real.pi * χ x) = 0 := by
    rw [h1.self_of_nhds]
    rcases hs with rfl | rfl | rfl <;> simp
  have h3 : turnAngle χ (0, x) - turnAngle χ (2 * Real.pi, x) = -(Real.pi * χ x) := by
    rw [turnAngle, turnAngle, halfAngle_of_le (by positivity),
      halfAngle_of_ge (by linarith [Real.pi_pos])]
    ring
  rw [hV.angleTransport_eq hχ h hD hD' hx (right_mem_Icc.2 Real.two_pi_pos.le), hχ.exp_smul, h3,
    Real.cos_neg, Real.sin_neg, h2, neg_zero, zero_smul, add_zero]

/-- **The connection of a half turn is critical.** -/
theorem isCritical [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
    {S : SliceTerm F} {ψ : ℝ × ℝ → ℝ} (hS : S.IsDiscTerm q U ψ) (hψ : ∀ x, ψ x ≠ 0 → x ∈ D) :
    S.IsCritical b :=
  h.isCritical_of_flat hD hD' hS hV.isConnection (fun p hp => hV.curvature_eq_zero hχ hp)
    fun x hx => by rw [hV.angleTransport_two_pi hχ h hD hD' (hψ x hx), Quaternion.im_coe]

end Orbifold.QuaternionBundle.IsHalfTurn

end FurtherProofs
