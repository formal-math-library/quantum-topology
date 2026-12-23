/-
Connections which are gauge equivalent off a closed set, and their linearised equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LocalConjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.FourthPower
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.ProductTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge

/-!
# Gauge transformations off a closed set

Two connections are gauge equivalent off a closed set `Z`, and a function vanishes near `Z`.  Forms
are conjugated by the gauge transformation and multiplied with the function.  This commutes with the
linearised equations up to the derivatives of the function, where the function is constant on the
slices.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTransformOff F Z w A B`: the section `w` carries
  the connection `A` to `B` off `Z`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.cutForm θ w a`: the conjugate of a form.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTransformOff.enorm_cutForm_deformation_sub_le`:
  the deformation operators.
* `FurtherProofs.InstantonKnot.SliceTerm.cutForm_line_deriv`: perturbations on the slices.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B a ψ : M → FormSpace} {w : M → ℍ[ℝ]} {x : M} {Z : Set M} {θ : M → ℝ}

namespace QuaternionBundle

variable (F) in
/-- Off the closed set `Z` the section `w` has norm one and carries the connection `A` to `B`. -/
structure IsTransformOff (Z : Set M) (w : M → ℍ[ℝ]) (A B : M → FormSpace) : Prop where
  isClosed : IsClosed Z
  isSmoothAt {x : M} : x ∉ Z → F.IsSmoothAt w x
  norm_eq {x : M} : x ∉ Z → ‖w x‖ = 1
  eq {x : M} : x ∉ Z → B x = F.gaugeTransform w A x

/-- The inverse of the section `w` on forms, cut off. -/
def cutForm (θ : M → ℝ) (w : M → ℍ[ℝ]) (a : M → FormSpace) (x : M) : FormSpace :=
  θ x • conjForm (fun y => (w y)⁻¹) a x

omit [TopologicalSpace M] in
/-- **The pairing with a conjugate**, cut off. -/
theorem inner_smul_conjForm (h : θ x ≠ 0 → ‖w x‖ = 1) (ψ a : M → FormSpace) :
    ⟪θ x • conjForm w ψ x, a x⟫ = ⟪ψ x, cutForm θ w a x⟫ := by
  by_cases h0 : θ x = 0
  · simp [cutForm, h0]
  · have h1 := h h0
    have h2 : w x ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
    rw [cutForm, real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply, PiLp.inner_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have h3 := PropertyP.inner_conj h1 (ψ x i) (w x * a x i * (w x)⁻¹)
    refine (congrArg₂ _ rfl ?_).trans (h3.trans ?_)
    · simp [mul_assoc, h2]
    · simp [conjForm]

omit [TopologicalSpace M] in
theorem norm_smul_conjForm (h : θ x ≠ 0 → ‖w x‖ = 1) (a : M → FormSpace) :
    ‖θ x • conjForm w a x‖ = |θ x| * ‖a x‖ := by
  by_cases h0 : θ x = 0
  · simp [h0]
  · rw [norm_smul, norm_conjForm (h h0), Real.norm_eq_abs]

omit [TopologicalSpace M] in
theorem norm_cutForm (h : θ x ≠ 0 → ‖w x‖ = 1) (a : M → FormSpace) :
    ‖cutForm θ w a x‖ = |θ x| * ‖a x‖ :=
  norm_smul_conjForm (fun h0 => by rw [norm_inv, h h0, inv_one]) a

omit [TopologicalSpace M] in
theorem cutForm_add (a b : M → FormSpace) :
    cutForm θ w (a + b) x = cutForm θ w a x + cutForm θ w b x := by
  rw [cutForm, cutForm, cutForm, ← smul_add]
  exact congrArg _ (PiLp.ext fun i => by simp [conjForm, mul_add, add_mul])

omit [TopologicalSpace M] in
/-- The conjugate by the inverse. -/
theorem conjForm_conjForm_inv (h0 : w x ≠ 0) (a : M → FormSpace) :
    conjForm w (conjForm (fun y => (w y)⁻¹) a) x = a x :=
  PiLp.ext fun i => by simp [conjForm, mul_assoc, h0]

/-- Conjugates of smooth values are smooth. -/
theorem isSmoothAt_values_conjForm (ha : F.values.IsSmoothAt a x) (hw : F.IsSmoothAt w x)
    (h0 : w x ≠ 0) : F.values.IsSmoothAt (conjForm w a) x := by
  have h := (F.isParallelPairing_mul.flip.tensor T.values).isSmoothAt
    ((F.isParallelPairing_mul.tensor T.values).isSmoothAt ha hw) (isSmoothAt_inv hw h0)
  refine (congrArg (F.values.IsSmoothAt · x) (funext fun y => PiLp.ext fun i => ?_)).mpr h
  exact mul_assoc _ _ _

namespace IsTransformOff

variable (h : F.IsTransformOff Z w A B) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθZ : Disjoint (tsupport θ) Z)
include h

omit [FiniteDimensional ℝ E] in
theorem ne_zero (hx : x ∉ Z) : w x ≠ 0 := norm_ne_zero_iff.1 (h.norm_eq hx ▸ one_ne_zero)

theorem isSmoothAt_conjForm_inv (ha : F.IsConnection a) (hx : x ∉ Z) :
    F.forms.IsSmoothAt (conjForm (fun y => (w y)⁻¹) a) x :=
  isSmoothAt_conjForm (ha.1.isSmoothAt x) (isSmoothAt_inv (h.isSmoothAt hx) (h.ne_zero hx))
    (inv_ne_zero (h.ne_zero hx))

include hθ hθZ

theorem isConnection_cutForm (ha : F.IsConnection a) : F.IsConnection (cutForm θ w a) := by
  refine ⟨MetricBundle.isSmooth_of_isClosed (isClosed_tsupport θ) (fun x hx => ?_) fun x hx => ?_,
    fun x i => ?_⟩
  · exact (h.isSmoothAt_conjForm_inv ha (disjoint_left.1 hθZ hx)).smul hθ.contMDiffAt
  · rw [cutForm, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  · have h1 : (w x * a x i * (w x)⁻¹).re = 0 := by
      by_cases h0 : w x = 0
      · simp [h0]
      · rw [PropertyP.re_mul_comm, inv_mul_cancel_left₀ h0, ha.2]
    simp [cutForm, conjForm, h1]

/-- **The conjugate of a section**, cut off, is a smooth section. -/
theorem isSmooth_smul_conjForm (ha : F.values.IsSmooth a) :
    F.values.IsSmooth fun x => θ x • conjForm w a x :=
  MetricBundle.isSmooth_of_isClosed (isClosed_tsupport θ) (fun x hx =>
    (isSmoothAt_values_conjForm (ha.isSmoothAt x) (h.isSmoothAt (disjoint_left.1 hθZ hx))
      (h.ne_zero (disjoint_left.1 hθZ hx))).smul hθ.contMDiffAt) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **The deformation operators** are carried to each other up to the derivatives of the cut-off. -/
theorem enorm_cutForm_deformation_sub_le (ha : F.IsConnection a) {m : ℝ≥0∞}
    (hm : ∀ k, ‖frameDeriv T.frame k θ x‖ₑ ≤ m) :
    ‖cutForm θ w (F.deformation B a) x - F.deformation A (cutForm θ w a) x‖ₑ ≤
      4 * m * ‖a x‖ₑ := by
  by_cases hx : x ∈ tsupport θ
  · have hxZ := disjoint_left.1 hθZ hx
    have hb := h.isSmoothAt_conjForm_inv ha hxZ
    set b : M → FormSpace := conjForm (fun y => (w y)⁻¹) a
    have hbx : ‖b x‖ = ‖a x‖ := norm_conjForm (by rw [norm_inv, h.norm_eq hxZ, inv_one])
    have h1 : F.deformation B a x = conjForm w (F.deformation A b) x := by
      rw [← deformation_gaugeTransform (h.isSmoothAt hxZ) (h.ne_zero hxZ) hb.isDiffAt]
      refine deformation_congr (h.eq hxZ) ?_
      filter_upwards [h.isClosed.isOpen_compl.mem_nhds hxZ] with y hy
      exact (conjForm_conjForm_inv (h.ne_zero hy) a).symm
    have h2 : cutForm θ w (F.deformation B a) x = θ x • F.deformation A b x := by
      refine congrArg (θ x • ·) (PiLp.ext fun i => ?_)
      simp [conjForm, h1, mul_assoc, h.ne_zero hxZ]
    have h3 : F.deformation A (cutForm θ w a) x = _ := deformation_smul A hθ hb.isDiffAt
    rw [h2, h3, sub_add_cancel_left, enorm_neg]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      (b := ∑ _k : Fin 4, m * ‖a x‖ₑ) (by simp [mul_assoc]))
    have h4 : ‖valueSymbol ℍ[ℝ] k (b x)‖ = ‖a x‖ := (LinearIsometryEquiv.norm_map _ _).trans hbx
    rw [enorm_smul, enorm_eq_iff_norm_eq.2 h4]
    exact mul_le_mul' (hm k) le_rfl
  · have h1 : cutForm θ w a =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hx] with y hy
      rw [cutForm, image_eq_zero_of_notMem_tsupport hy, zero_smul, Pi.zero_apply]
    rw [deformation_eq_zero A h1, cutForm, image_eq_zero_of_notMem_tsupport hx, zero_smul, sub_zero,
      enorm_zero]
    exact zero_le

end IsTransformOff

end QuaternionBundle

end Local

section Cylinder

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A B a : ℝ × N → FormSpace} {w : ℝ × N → ℍ[ℝ]} {Z : Set (ℝ × N)} {θ : ℝ × N → ℝ}

/-- **Perturbations on the slices** are carried to each other where the cut-off is constant. -/
theorem SliceTerm.cutForm_line_deriv (h : F.cylinder.IsTransformOff Z w A B)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ θ) (hθZ : Disjoint (tsupport θ) Z)
    (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a)
    {t : ℝ} (ht : ∀ x y, θ (t, x) = θ (t, y)) (x : N) :
    cutForm θ w (S.line.deriv B a) (t, x) = S.line.deriv A (cutForm θ w a) (t, x) := by
  have hA' := hA.isConnectionPath_timeSlice.isConnection t
  have ha' := ha.isConnectionPath_timeSlice.isConnection t
  by_cases h0 : θ (t, x) = 0
  · rw [line_deriv_eq_zero hA (h.isConnection_cutForm hθ hθZ ha) fun y => by
      rw [cutForm, ht y x, h0, zero_smul], cutForm, h0, zero_smul]
  · have hZ (y : N) : (t, y) ∉ Z := disjoint_left.1 hθZ (subset_tsupport _ (by
      rw [Function.mem_support, ht y x]
      exact h0))
    set u : N → ℍ[ℝ] := fun y => w (t, y)
    have hu : u ∈ F.gaugeGroup :=
      ⟨MetricBundle.isSmooth_iff.2 fun y => (h.isSmoothAt (hZ y)).slice, fun y => h.norm_eq (hZ y)⟩
    set b := conjForm (fun y => (u y)⁻¹) (timeSlice a t)
    have hb : F.IsConnection b := ha'.conjForm (inv_mem_gaugeGroup hu)
    have h1 : timeSlice B t = F.gaugeTransform u (timeSlice A t) := funext fun y => by
      ext i : 1
      show B (t, y) i.succ = _
      rw [h.eq (hZ y)]
      exact congrArg (fun v => (w (t, y))⁻¹ * A (t, y) i.succ * w (t, y) + (w (t, y))⁻¹ * v)
        (MetricBundle.cylinder_deriv_succ (h.isSmoothAt (hZ y)).isDiffAt i)
    have h2 : timeSlice a t = conjForm u b := funext fun y => PiLp.ext fun i => by
      simp [b, conjForm, mul_assoc, h.ne_zero (hZ y), u]
    have h3 : timeSlice (cutForm θ w a) t = θ (t, x) • b := funext fun y => PiLp.ext fun i => by
      simp [b, conjForm, timeSlice, cutForm, ht y x, u]
    have h4 : S.line.deriv A (cutForm θ w a) (t, x) =
        headForm 3 ℍ[ℝ] (S.deriv (timeSlice A t) (timeSlice (cutForm θ w a) t) x) := S.line_deriv _
    have h5 : S.line.deriv B a (t, x) =
        headForm 3 ℍ[ℝ] (conjForm u (S.deriv (timeSlice A t) b) x) := by
      rw [S.line_deriv, ← S.deriv_gaugeTransform hA' hb hu, ← h1, ← h2]
    rw [h4, h3, S.deriv_smul _ hA' hb, Pi.smul_apply, map_smul, cutForm]
    refine congrArg _ (PiLp.ext fun i => ?_)
    show (w (t, x))⁻¹⁻¹ * S.line.deriv B a (t, x) i * (w (t, x))⁻¹ = _
    rw [h5]
    refine Fin.cases ?_ (fun j => ?_) i
    · show (w (t, x))⁻¹⁻¹ * 0 * (w (t, x))⁻¹ = 0
      rw [mul_zero, zero_mul]
    · show (w (t, x))⁻¹⁻¹ * ((w (t, x))⁻¹ * S.deriv (timeSlice A t) b x j * w (t, x)) *
        (w (t, x))⁻¹ = S.deriv (timeSlice A t) b x j
      simp [mul_assoc, h.ne_zero (hZ x)]

end Cylinder

end FurtherProofs.InstantonKnot
