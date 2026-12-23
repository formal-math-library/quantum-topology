/-
Flows of operators twisted by left and right multiplication of quaternions.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Transport
import Mathlib.Analysis.Quaternion

/-!
# Coefficients acting on quaternions from both sides

A pair `(a, b)` of one-forms with imaginary quaternion values twists by `q ↦ a q - q b`; the
adjoint action of a connection is the case `a = b`. Gauge transformations of either side separately
conjugate the operators, and segments on which one side vanishes are quaternionic. So the flow
from zero to `(a, a)` does not depend on the gauge, modulo four.

## Main results

* `Gauge.four_dvd_segmentFlow_sub`: gauge equivalent forms have flows congruent modulo four.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- The smooth one-forms with imaginary quaternion values. -/
def imaginaryForms : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) where
  carrier := {a | Manifold.IsSmoothForm I a ∧ ∀ (x : M) v, (a x v).re = 0}
  add_mem' := fun h₁ h₂ => ⟨h₁.1.add h₂.1, fun x v => by simp [h₁.2 x v, h₂.2 x v]⟩
  zero_mem' := ⟨Manifold.isSmoothForm_zero, fun _ _ => rfl⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun x v => by simp [h.2 x v]⟩

/-- The coefficient `q ↦ a q - q b` of a pair of one-forms with quaternion values. -/
def pairForm (a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :=
  compForm (fun _ : M => ContinuousLinearMap.mul ℝ ℍ[ℝ]) 1 a -
    compForm (fun _ : M => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) 1 b

omit [IsManifold I ∞ M] in
/-- The values of the coefficient of a pair. -/
theorem pairForm_apply (a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) (x : M)
    (v : Fin 1 → TangentSpace I x) (q : ℍ[ℝ]) : pairForm a b x v q = a x v * q - q * b x v :=
  rfl

omit [IsManifold I ∞ M] in
/-- The coefficient of the zero pair is zero. -/
theorem pairForm_zero :
    pairForm (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) 0 = 0 := by
  rw [pairForm, map_zero, map_zero, sub_zero]

/-- The coefficient of a pair of imaginary forms is skew. -/
theorem pairForm_mem_skewCoefficients {a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]}
    (ha : a ∈ imaginaryForms I M) (hb : b ∈ imaginaryForms I M) :
    pairForm a b ∈ skewCoefficients I M ℍ[ℝ] :=
  ⟨(Manifold.IsSmoothForm.clm_comp contMDiff_const ha.1).sub
    (Manifold.IsSmoothForm.clm_comp contMDiff_const hb.1), fun x v p q => by
      rw [pairForm_apply, pairForm_apply, Quaternion.inner_def, Quaternion.inner_def]
      simp only [Quaternion.re_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
        Quaternion.imK_sub, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        ha.2 x v, hb.2 x v]
      ring⟩

/-- Conjugates of imaginary forms are imaginary. -/
theorem conjForm_mem_imaginaryForms {u w : M → ℍ[ℝ]} (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) (hwu : ∀ x, w x * u x = 1)
    {a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]} (ha : a ∈ imaginaryForms I M) :
    conjForm u w a ∈ imaginaryForms I M :=
  ⟨isSmoothForm_conjForm hu hw ha.1, fun x v => by
    have hcomm : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by
      simp only [Quaternion.re_mul]
      ring
    rw [conjForm_apply, mul_assoc, hcomm, mul_assoc, hwu, mul_one]
    exact ha.2 x v⟩

variable {u w : M → ℍ[ℝ]} {a a' b b' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]}

/-- The form `a'` is the gauge transform `u a w + u dw` of `a`. -/
def IsGaugeTransform (u w : M → ℍ[ℝ]) (a a' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) :
    Prop :=
  ∀ (x : M) (v : TangentSpace I x), a' x ![v] = u x * a x ![v] * w x +
    u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) w x v)

omit [IsManifold I ∞ M] in
/-- Multiplication from the left by `u` turns `(a, b)` into `(a', b)`. -/
theorem turns_mul_left (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w)
    (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1) (ha : IsGaugeTransform u w a a') :
    Turns (fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (u x)) (pairForm a b) (pairForm a' b) :=
  fun x v q => by
    have hux : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x := (hu x).mdifferentiableAt (by simp)
    have hwx : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x := (hw x).mdifferentiableAt (by simp)
    have hL : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (fun y => ContinuousLinearMap.mul ℝ ℍ[ℝ] (u y)) x
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp (mfderiv I 𝓘(ℝ, ℍ[ℝ]) u x)) :=
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).hasMFDerivAt (x := u x)).comp x hux.hasMFDerivAt
    rw [hL.mfderiv]
    change a' x ![v] * (u x * q) - u x * q * b x ![v] +
        NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) u x v) * q =
      u x * (a x ![v] * q - q * b x ![v])
    rw [mfderiv_eq_neg_mul_mfderiv_mul hux hwx huw hwu, ha x v]
    have h1 : ∀ y z : ℍ[ℝ], y * w x * (u x * z) = y * z := fun y z => by
      rw [mul_assoc, ← mul_assoc (w x), hwu, one_mul]
    rw [add_mul, h1]
    noncomm_ring

omit [IsManifold I ∞ M] in
/-- Multiplication from the right by `w` turns `(a, b)` into `(a, b')`. -/
theorem turns_mul_right (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) (hwu : ∀ x, w x * u x = 1)
    (hb : IsGaugeTransform u w b b') :
    Turns (fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (w x)) (pairForm a b) (pairForm a b') :=
  fun x v q => by
    have hwx : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x := (hw x).mdifferentiableAt (by simp)
    have hL : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (fun y => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (w y)) x
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.comp (mfderiv I 𝓘(ℝ, ℍ[ℝ]) w x)) :=
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.hasMFDerivAt (x := w x)).comp x hwx.hasMFDerivAt
    rw [hL.mfderiv]
    change a x ![v] * (q * w x) - q * w x * b' x ![v] +
        q * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) w x v) =
      (a x ![v] * q - q * b x ![v]) * w x
    rw [hb x v]
    have h1 : ∀ y : ℍ[ℝ], w x * (u x * y) = y := fun y => by rw [← mul_assoc, hwu, one_mul]
    simp only [mul_add, mul_assoc, h1]
    noncomm_ring

variable [FiniteDimensional ℝ E]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Flows under a change of gauge on the left side. -/
theorem IsSegmentFlow.mul_left (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1)
    {c c' d : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]} (ha : IsGaugeTransform u w a a')
    (hc : IsGaugeTransform u w c c') {n : ℤ}
    (h : IsSegmentFlow g o (pairForm a b) (pairForm c d) n) :
    IsSegmentFlow g o (pairForm a' b) (pairForm c' d) n :=
  h.compForm (P := fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (w x))
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hu)
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hw)
    (fun x q => show w x * (u x * q) = q by rw [← mul_assoc, hwu, one_mul])
    (fun x q => show u x * (w x * q) = q by rw [← mul_assoc, huw, one_mul])
    (turns_mul_left hu hw huw hwu ha) (turns_mul_left hu hw huw hwu hc)

/-- Flows under a change of gauge on the right side. -/
theorem IsSegmentFlow.mul_right (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1)
    {c d d' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]} (hb : IsGaugeTransform u w b b')
    (hd : IsGaugeTransform u w d d') {n : ℤ}
    (h : IsSegmentFlow g o (pairForm a b) (pairForm c d) n) :
    IsSegmentFlow g o (pairForm a b') (pairForm c d') n :=
  h.compForm (P := fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (u x))
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hw)
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hu)
    (fun x q => show q * w x * u x = q by rw [mul_assoc, hwu, mul_one])
    (fun x q => show q * u x * w x = q by rw [mul_assoc, huw, mul_one])
    (turns_mul_right hw hwu hb) (turns_mul_right hw hwu hd)

/-- The quaternion units used for the two complex structures. -/
theorem exists_anticommuting_units :
    ∃ i j : ℍ[ℝ], i * i = -1 ∧ j * j = -1 ∧ i * j = -(j * i) := by
  obtain ⟨i, hi0, hi1, hi2, hi3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj0, hj1, hj2, hj3⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨i, j, ?_, ?_, ?_⟩ <;> ext <;> simp [hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3]

/-- Segments acting from the left alone have flows divisible by four. -/
theorem IsSegmentFlow.four_dvd_left {c : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]} {n : ℤ}
    (h : IsSegmentFlow g o (pairForm a 0) (pairForm c 0) n) : (4 : ℤ) ∣ n := by
  obtain ⟨i, j, hii, hjj, hij⟩ := exists_anticommuting_units
  refine h.four_dvd ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip i)
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
    simp [pairForm_apply, mul_assoc, hii, hjj, hij]

/-- Segments acting from the right alone have flows divisible by four. -/
theorem IsSegmentFlow.four_dvd_right {d : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]} {n : ℤ}
    (h : IsSegmentFlow g o (pairForm 0 b) (pairForm 0 d) n) : (4 : ℤ) ∣ n := by
  obtain ⟨i, j, hii, hjj, hij⟩ := exists_anticommuting_units
  refine h.four_dvd (ContinuousLinearMap.mul ℝ ℍ[ℝ] i) (ContinuousLinearMap.mul ℝ ℍ[ℝ] j)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
    simp [pairForm_apply, ← mul_assoc, hii, hjj, hij]

/-- **Flows modulo four and the gauge.** Let the imaginary form `a'` be the gauge transform
`u a w + u dw` of the imaginary form `a`. Then the flows from zero to `(a, a)` and to `(a', a')`
are congruent modulo four. -/
theorem four_dvd_segmentFlow_sub (R : RegularRealisation ℍ[ℝ] g o S)
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w)
    (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1) (ha : a ∈ imaginaryForms I M)
    (ha' : a' ∈ imaginaryForms I M) (h : IsGaugeTransform u w a a') {n n' : ℤ}
    (hn : IsSegmentFlow g o 0 (pairForm a a) n) (hn' : IsSegmentFlow g o 0 (pairForm a' a') n') :
    (4 : ℤ) ∣ n' - n := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = a' - conjForm u w a := ⟨_, rfl⟩
  have hθi : θ ∈ imaginaryForms I M :=
    hθ ▸ sub_mem ha' (conjForm_mem_imaginaryForms hu hw hwu ha)
  have h0 : IsGaugeTransform u w (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) θ :=
    fun x v => by
      rw [hθ, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h x v, conjForm_apply,
        add_sub_cancel_left]
      simp
  have hmem : ∀ {c d : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]},
      c ∈ imaginaryForms I M → d ∈ imaginaryForms I M →
        pairForm c d ∈ skewCoefficients I M ℍ[ℝ] := pairForm_mem_skewCoefficients
  rw [← pairForm_zero] at hn hn'
  -- the gauge transform of the segment to `(a, a)`
  have hlast : IsSegmentFlow g o (pairForm θ θ) (pairForm a' a') n :=
    (hn.mul_left hu hw huw hwu h0 h).mul_right hu hw huw hwu h0 h
  have hz : (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) ∈ imaginaryForms I M :=
    zero_mem _
  -- the first leg acts from the left alone, the second is a transform of one from the right alone
  obtain ⟨m₁, hm₁⟩ := R.exists_segmentFlow (hmem hz hz) (hmem hθi hz)
  obtain ⟨m₂, hm₂⟩ := R.exists_segmentFlow (hmem hz hz) (hmem hz hθi)
  have hm₂' : IsSegmentFlow g o (pairForm θ 0) (pairForm θ θ) m₂ :=
    hm₂.mul_left hu hw huw hwu h0 h0
  obtain ⟨m, hm⟩ := R.exists_segmentFlow (hmem hz hz) (hmem hθi hθi)
  have e₁ := R.segmentFlow_triangle (hmem hz hz) (hmem hθi hz) (hmem hθi hθi) hm₁ hm₂' hm
  have e₂ := R.segmentFlow_triangle (hmem hz hz) (hmem hθi hθi) (hmem ha' ha') hm hlast hn'
  rw [← e₂, ← e₁, add_sub_cancel_right]
  exact dvd_add hm₁.four_dvd_left hm₂.four_dvd_right

end Gauge

end
