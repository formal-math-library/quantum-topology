/-
Parallel transport of connections along short segments.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.IntegralForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Segments
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportDependence

/-!
# Parallel transport along short segments

Connections are carried along the curves `q (·, y)` by a linear equation in a gauge `k`.  The
solution at the end of the curve depends smoothly on the connection and on `y`, and its logarithmic
derivative in the connection is an integral over the curve.  For the curves from the points near a
point `x₀` to `x₀` this trivialises the bundle near `x₀`, in a way which depends on the connection.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.formPath`: a one-form along a curve.
* `FurtherProofs.InstantonKnot.QuaternionBundle.connectionPath`: a connection along a curve.
* `FurtherProofs.InstantonKnot.QuaternionBundle.transportRate`: the logarithmic derivative of the
  transport.
* `FurtherProofs.InstantonKnot.QuaternionBundle.SegmentTransport`: parallel transport to a point
  from the points near it.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_transport_connectionPath`: the derivative
  of the transport in the connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.nonempty_segmentTransport`: parallel transport
  along short segments.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory FurtherProofs.PropertyP

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

private theorem star_transport {b : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b) (s : ℝ) :
    star (transport b s) = (transport b s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (hb.star_mul_transport s)

private theorem transport_ne_zero {b : ℝ → ℍ[ℝ]} (hb : ∀ s, (b s).re = 0) (s : ℝ) :
    transport b s ≠ 0 := by
  by_cases h : Continuous b
  · exact norm_ne_zero_iff.1 (by rw [IsImaginaryPath.norm_transport ⟨h, hb⟩ s]; exact one_ne_zero)
  · rw [transport, dif_neg h]
    exact one_ne_zero

private theorem dressed_eq_inv {b : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b) (a : ℝ → ℍ[ℝ]) (s : ℝ) :
    dressed b a s = (transport b s)⁻¹ * a s * transport b s := by
  rw [dressed, star_transport hb]

section Path

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : QuaternionBundle T}
  {k : T.Index} {q : ℝ × Y → M} {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u ξ : M → ℍ[ℝ]}

theorem readAlong_gaugeTransform (p : ℝ × Y) :
    F.readAlong k q p (F.gaugeTransform u A (q p)) =
      (F.read k u (q p))⁻¹ * F.readAlong k q p (A (q p)) * F.read k u (q p) +
        (F.read k u (q p))⁻¹ * F.readAlong k q p (F.gradient u (q p)) := by
  simp only [readAlong_apply, gaugeTransform_apply, F.gradient_apply, MetricBundle.read, map_add,
    F.turn_mul, F.turn_inv, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_add, Finset.sum_add_distrib]

theorem readAlong_conjForm (p : ℝ × Y) : F.readAlong k q p (conjForm u b (q p)) =
    (F.read k u (q p))⁻¹ * F.readAlong k q p (b (q p)) * F.read k u (q p) := by
  simp only [readAlong_apply, conjForm, MetricBundle.read,
    F.turn_mul, F.turn_inv, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

theorem readAlong_covForm (p : ℝ × Y) : F.readAlong k q p (F.covForm A ξ (q p)) =
    F.readAlong k q p (F.gradient ξ (q p)) +
      ⁅F.readAlong k q p (A (q p)), F.read k ξ (q p)⁆ := by
  simp only [readAlong_apply, covForm_apply, F.gradient_apply, MetricBundle.read, map_add, map_sub,
    F.turn_mul, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem re_readAlong {p : ℝ × Y} {a : PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : ∀ i, (a i).re = 0) :
    (F.readAlong k q p a).re = 0 := by
  rw [readAlong_apply, ← realPart_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, realPart_apply, re_turn, ha, smul_zero]

/-- The imaginary part of a one-form along a curve, in the gauge `k`. -/
def formPath (F : QuaternionBundle T) (k : T.Index) (q : ℝ × Y → M)
    (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Y) (s : ℝ) : ℍ[ℝ] :=
  imaginaryPart (F.readAlong k q (s, y) (a (q (s, y))))

theorem formPath_eq (ha : ∀ x i, (b x i).re = 0) (y : Y) (s : ℝ) :
    F.formPath k q b y s = F.readAlong k q (s, y) (b (q (s, y))) :=
  eq_im (re_readAlong fun i => ha _ i)

theorem formPath_congr {K : Set M} (hK : ∀ p, q p ∈ K) {b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : EqOn b b' K) : F.formPath k q b = F.formPath k q b' :=
  funext₂ fun y s => congrArg (fun a => imaginaryPart (F.readAlong k q (s, y) a)) (h (hK (s, y)))

/-- A connection along a curve, in the gauge `k`. -/
def connectionPath (F : QuaternionBundle T) (k : T.Index) (q : ℝ × Y → M)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Y → ℝ → ℍ[ℝ] :=
  F.formPath k q (A + F.referenceForm k)

/-- Connections have imaginary values. -/
theorem connectionPath_eq (hA : ∀ x i, (A x i).re = 0) (y : Y) (s : ℝ) :
    F.connectionPath k q A y s = F.readAlong k q (s, y) (A (q (s, y))) +
      F.readAlong k q (s, y) (F.referenceForm k (q (s, y))) := by
  rw [← map_add]
  refine formPath_eq (fun x i => ?_) y s
  have h : ((F.turn k x).symm (F.potential k i x)).re = 0 := by
    rw [← F.re_turn k x, LinearIsometryEquiv.apply_symm_apply, F.re_potential]
  simp [hA, referenceForm, h]

/-- The logarithmic derivative of the transport of a connection along a curve. -/
def transportRate (F : QuaternionBundle T) (k : T.Index) (q : ℝ × Y → M)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Y) :
    (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] where
  toFun b := transport (F.connectionPath k q A y) 1 *
    linearIntegral (volume.restrict (Ioc 0 1))
      (dressed (F.connectionPath k q A y) (F.formPath k q b y)) *
        (transport (F.connectionPath k q A y) 1)⁻¹
  map_add' b b' := by
    rw [← add_mul, ← mul_add, ← map_add]
    refine congrArg (fun f => _ * linearIntegral _ f * _) (funext fun s => ?_)
    simp only [dressed, formPath, Pi.add_apply, map_add, mul_add, add_mul]
  map_smul' c b := by
    rw [RingHom.id_apply, ← smul_mul_assoc, ← mul_smul_comm, ← map_smul]
    refine congrArg (fun f => _ * linearIntegral _ f * _) (funext fun s => ?_)
    simp only [dressed, formPath, Pi.smul_apply, map_smul, mul_smul_comm, smul_mul_assoc]

theorem transport_connectionPath_ne_zero (y : Y) (s : ℝ) :
    transport (F.connectionPath k q A y) s ≠ 0 := transport_ne_zero (fun _ => rfl) s

variable [FiniteDimensional ℝ E] (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) (hk : ∀ p, q p ∈ T.source k)
include hq hk

theorem isImaginaryPath_formPath (ha : ContMDiffOn I 𝓘(ℝ, PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞
    (F.forms.read k b) (T.source k)) (y : Y) : IsImaginaryPath (F.formPath k q b y) where
  continuous := by
    have h := contDiffOn_readAlong (Z := ℝ) (U := univ) hq hk (a := fun _ => b)
      (ha.comp contMDiff_snd.contMDiffOn fun _ h => h.2)
    exact imaginaryPart.continuous.comp (h.continuousOn.comp_continuous
      (f := fun s : ℝ => ((0 : ℝ), (s, y))) (by fun_prop) fun _ => ⟨mem_univ _, mem_univ _⟩)
  re _ := rfl

theorem isImaginaryPath_connectionPath (hA : F.forms.IsSmooth A) (y : Y) :
    IsImaginaryPath (F.connectionPath k q A y) :=
  isImaginaryPath_formPath hq hk (((hA k).add contMDiffOn_read_referenceForm).congr
    fun _ _ => map_add _ _ _) y

theorem transportRate_eq (hA : F.forms.IsSmooth A) (hb : F.forms.IsSmooth b) (y : Y) :
    F.transportRate k q A y b = transport (F.connectionPath k q A y) 1 *
      (∫ s in (0 : ℝ)..1, dressed (F.connectionPath k q A y) (F.formPath k q b y) s) *
        (transport (F.connectionPath k q A y) 1)⁻¹ := by
  have h := ((isImaginaryPath_connectionPath hq hk hA y).dress
    (isImaginaryPath_formPath hq hk (hb k) y)).continuous
  rw [intervalIntegral.integral_of_le zero_le_one, ← linearIntegral_apply h.integrableOn_Ioc]
  rfl

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U)
  {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hB : F.forms.IsSmoothFamily U B)
include hU hB

/-- Connections along curves are smooth in families. -/
theorem contDiffAt_connectionPath {p : P} (hp : p ∈ U) (s : ℝ) (y : Y) : ContDiffAt ℝ ∞
    (fun z : P × (ℝ × Y) => F.connectionPath k q (B z.1) z.2.2 z.2.1) (p, (s, y)) :=
  imaginaryPart.contDiff.contDiffAt.comp _ ((contDiffOn_readAlong hq hk
    (a := fun p => B p + F.referenceForm k) (((hB k).add
      (contMDiffOn_read_referenceForm.comp contMDiff_snd.contMDiffOn fun _ h => h.2)).congr
        fun _ _ => map_add _ _ _)).contDiffAt (prod_mem_nhds (hU.mem_nhds hp) Filter.univ_mem))

/-- The transport is smooth in families. -/
theorem contDiffOn_transport_connectionPath :
    ContDiffOn ℝ ∞ (fun z : P × Y => transport (F.connectionPath k q (B z.1) z.2) 1)
      (U ×ˢ univ) := by
  rintro z ⟨hz, -⟩
  refine (contDiffAt_infty.2 fun m => contDiffAt_transport m ?_ fun s _ => ?_).contDiffWithinAt
  · filter_upwards [(hU.preimage continuous_fst).mem_nhds hz] with w hw
    exact isImaginaryPath_connectionPath hq hk (hB.isSmooth hw) w.2
  · exact ((contDiffAt_connectionPath hq hk hU hB hz s z.2).comp (z, s)
      (f := fun w : (P × Y) × ℝ => (w.1.1, (w.2, w.1.2))) (by fun_prop)).of_le (mod_cast le_top)

/-- **The derivative of the transport.** -/
theorem fderiv_transport_connectionPath {p : P} (hp : p ∈ U) (v : P) (y : Y) :
    fderiv ℝ (fun r => transport (F.connectionPath k q (B r) y) 1) p v =
      -(F.transportRate k q (B p) y (variation B p v) *
        transport (F.connectionPath k q (B p) y) 1) := by
  have h0 : transport (F.connectionPath k q (B p) y) 1 ≠ 0 := transport_connectionPath_ne_zero y 1
  have hv : F.forms.IsSmooth (variation B p v) := (hB.fderiv hU v).isSmooth hp
  rw [transportRate_eq hq hk (hB.isSmooth hp) hv, inv_mul_cancel_right₀ h0]
  refine (fderiv_transport (b := fun r => F.connectionPath k q (B r) y) ?_ (fun s _ => ?_) v).trans
    (congrArg (transportDeriv (F.connectionPath k q (B p) y)) (funext fun s => ?_))
  · filter_upwards [hU.mem_nhds hp] with r hr
    exact isImaginaryPath_connectionPath hq hk (hB.isSmooth hr) y
  · exact ((contDiffAt_connectionPath hq hk hU hB hp s y).comp (p, s)
      (f := fun w : P × ℝ => (w.1, (w.2, y))) (by fun_prop)).of_le (mod_cast le_top)
  · have h1 := ((hB.contDiffOn (q (s, y))).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact congrArg (fun D : P →L[ℝ] ℍ[ℝ] => D v) ((imaginaryPart ∘L
      F.readAlong k q (s, y)).hasFDerivAt.comp p (h1.hasFDerivAt.add_const _)).fderiv

end Family

variable [I.Boundaryless] [T2Space M]

/-- **Gauge transformations** of the transport. -/
theorem transport_gaugeTransform (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (y : Y) (s : ℝ) :
    transport (F.connectionPath k q (F.gaugeTransform u A) y) s =
      (F.read k u (q (s, y)))⁻¹ * transport (F.connectionPath k q A y) s *
        F.read k u (q (0, y)) := by
  have hA' : F.IsConnection (F.gaugeTransform u A) := hA.gaugeTransform hu
  have h0 (s : ℝ) : F.read k u (q (s, y)) ≠ 0 :=
    (map_ne_zero_iff (F.turn k (q (s, y))) (F.turn k (q (s, y))).injective).2
      (ne_zero_of_mem_gaugeGroup hu _)
  have h1 := (isImaginaryPath_connectionPath hq hk hA.1 y).eq_transport_mul (u := fun s =>
      F.read k u (q (s, y)) *
        transport (F.connectionPath k q (F.gaugeTransform u A) y) s)
    (fun s => ((hasDerivAt_read hq hk hu.1 y s).mul (hasDerivAt_transport
      (isImaginaryPath_connectionPath hq hk hA'.1 y).continuous s)).congr_deriv ?_) s
  · rw [transport_zero (isImaginaryPath_connectionPath hq hk hA'.1 y).continuous, mul_one] at h1
    rw [mul_assoc, ← h1, inv_mul_cancel_left₀ (h0 s)]
  · rw [connectionPath_eq hA'.2, connectionPath_eq hA.2, readAlong_gaugeTransform]
    generalize F.readAlong k q (s, y) (F.gradient u (q (s, y))) = G
    generalize F.readAlong k q (s, y) (F.referenceForm k (q (s, y))) = π
    generalize F.readAlong k q (s, y) (A (q (s, y))) = a
    generalize transport (F.connectionPath k q (F.gaugeTransform u A) y) s = t
    have h := h0 s
    generalize F.read k u (q (s, y)) = U at h
    simp only [Ring.lie_def, mul_neg, mul_add, add_mul, sub_mul, mul_assoc,
      mul_inv_cancel_left₀ h]
    abel

/-- Conjugate forms, carried to the start. -/
theorem dressed_gaugeTransform (hA : F.IsConnection A) (hb : F.IsConnection b)
    (hu : u ∈ F.gaugeGroup) (y : Y) (s : ℝ) :
    dressed (F.connectionPath k q (F.gaugeTransform u A) y)
        (F.formPath k q (conjForm u b) y) s =
      (F.read k u (q (0, y)))⁻¹ * dressed (F.connectionPath k q A y)
        (F.formPath k q b y) s * F.read k u (q (0, y)) := by
  have h0 : F.read k u (q (s, y)) ≠ 0 :=
    (map_ne_zero_iff (F.turn k (q (s, y))) (F.turn k (q (s, y))).injective).2
      (ne_zero_of_mem_gaugeGroup hu _)
  rw [dressed_eq_inv (isImaginaryPath_connectionPath hq hk (hA.gaugeTransform hu).1 y),
    dressed_eq_inv (isImaginaryPath_connectionPath hq hk hA.1 y),
    transport_gaugeTransform hq hk hA hu, formPath_eq (hb.conjForm hu).2, formPath_eq hb.2,
    readAlong_conjForm]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ h0]

omit [I.Boundaryless] [T2Space M] in
/-- Covariant derivatives, carried to the start. -/
theorem integral_dressed_covForm (hA : F.IsConnection A) (hξ : F.IsSmooth ξ)
    (h0 : ∀ x, (ξ x).re = 0) (y : Y) :
    ∫ s in (0 : ℝ)..1, dressed (F.connectionPath k q A y)
        (F.formPath k q (F.covForm A ξ) y) s =
      (transport (F.connectionPath k q A y) 1)⁻¹ * F.read k ξ (q (1, y)) *
        transport (F.connectionPath k q A y) 1 - F.read k ξ (q (0, y)) := by
  have hβ := isImaginaryPath_connectionPath hq hk hA.1 y
  have h1 (s : ℝ) : HasDerivAt (fun s => star (transport (F.connectionPath k q A y) s) *
      F.read k ξ (q (s, y)) * transport (F.connectionPath k q A y) s)
      (dressed (F.connectionPath k q A y) (F.formPath k q (F.covForm A ξ) y) s) s := by
    refine (((hβ.hasDerivAt_star_transport s).mul (hasDerivAt_read hq hk hξ y s)).mul
      (hasDerivAt_transport hβ.continuous s)).congr_deriv ?_
    rw [dressed, formPath_eq (hA.covForm hξ h0).2, readAlong_covForm,
      connectionPath_eq hA.2]
    simp only [Ring.lie_def, Pi.mul_apply]
    noncomm_ring
  have h2 := hβ.dress (isImaginaryPath_formPath hq hk ((hA.covForm hξ h0).1 k) y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
    (h2.continuous.intervalIntegrable _ _), transport_zero hβ.continuous, star_one, one_mul,
    mul_one, star_transport hβ]

omit [I.Boundaryless] [T2Space M] in
/-- The derivative of the transport in the direction of a gauge orbit. -/
theorem transportRate_covForm (hA : F.IsConnection A) (hξ : F.IsSmooth ξ)
    (h0 : ∀ x, (ξ x).re = 0) (y : Y) : F.transportRate k q A y (F.covForm A ξ) =
      F.read k ξ (q (1, y)) - transport (F.connectionPath k q A y) 1 * F.read k ξ (q (0, y)) *
        (transport (F.connectionPath k q A y) 1)⁻¹ := by
  have h1 : transport (F.connectionPath k q A y) 1 ≠ 0 := transport_connectionPath_ne_zero y 1
  rw [transportRate_eq hq hk hA.1 (hA.covForm hξ h0).1, integral_dressed_covForm hq hk hA hξ h0]
  simp only [mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ h1, mul_inv_cancel₀ h1, mul_one]

/-- Gauge transformations of the derivative. -/
theorem transportRate_gaugeTransform (hA : F.IsConnection A) (hb : F.IsConnection b)
    (hu : u ∈ F.gaugeGroup) (y : Y) :
    F.transportRate k q (F.gaugeTransform u A) y (conjForm u b) =
      (F.read k u (q (1, y)))⁻¹ * F.transportRate k q A y b * F.read k u (q (1, y)) := by
  have h0 : F.read k u (q (0, y)) ≠ 0 :=
    (map_ne_zero_iff (F.turn k (q (0, y))) (F.turn k (q (0, y))).injective).2
      (ne_zero_of_mem_gaugeGroup hu _)
  have h1 := (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (F.read k u (q (0, y)))⁻¹
    (F.read k u (q (0, y)))).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (((isImaginaryPath_connectionPath hq hk hA.1 y).dress
        (isImaginaryPath_formPath hq hk (hb.1 k) y)).continuous.intervalIntegrable 0 1)
  simp only [ContinuousLinearMap.mulLeftRight_apply] at h1
  rw [transportRate_eq hq hk (hA.gaugeTransform hu).1 (hb.conjForm hu).1,
    transportRate_eq hq hk hA.1 hb.1, transport_gaugeTransform hq hk hA hu]
  simp only [dressed_gaugeTransform hq hk hA hb hu, h1]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ h0]

end Path

variable [FiniteDimensional ℝ E]

/-- Parallel transport of connections to the point `x₀` from the points `x` near it, read in the
gauge `index`. -/
structure SegmentTransport (F : QuaternionBundle T) (x₀ : M) where
  index : T.Index
  source : Set M
  support : Set M
  /-- The transport from `x` to `x₀`. -/
  hol : M → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → ℍ[ℝ]
  /-- Its logarithmic derivative. -/
  rate : M → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]
  source_mem : source ∈ 𝓝 x₀
  source_subset : source ⊆ T.source index
  isCompact_support : IsCompact support
  hol_ne_zero : ∀ x A, hol x A ≠ 0
  contMDiffOn_hol {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun z : P × M => hol z.2 (B z.1)) (U ×ˢ source)
  contMDiffOn_rate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → ∀ v, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun z : P × M => rate z.2 (B z.1) (variation B z.1 v)) (U ×ˢ source)
  fderiv_hol {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → ∀ p ∈ U, ∀ x ∈ source, ∀ v, fderiv ℝ (fun q => hol x (B q)) p v =
        -(rate x (B p) (variation B p v) * hol x (B p))
  hol_gaugeTransform {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} : F.IsConnection A →
    u ∈ F.gaugeGroup → ∀ x ∈ source, hol x (F.gaugeTransform u A) =
      (F.turn index x₀ (u x₀))⁻¹ * hol x A * F.turn index x (u x)
  rate_gaugeTransform {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} : F.IsConnection A →
    F.IsConnection b → u ∈ F.gaugeGroup → ∀ x ∈ source,
      rate x (F.gaugeTransform u A) (conjForm u b) =
        (F.turn index x₀ (u x₀))⁻¹ * rate x A b * F.turn index x₀ (u x₀)
  rate_covForm {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]} : F.IsConnection A →
    F.IsSmooth ξ → (∀ x, (ξ x).re = 0) → ∀ x ∈ source, rate x A (F.covForm A ξ) =
      F.turn index x₀ (ξ x₀) - hol x A * F.turn index x (ξ x) * (hol x A)⁻¹
  hol_congr {A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : EqOn A A' support → ∀ x ∈ source,
    hol x A = hol x A'
  rate_congr {A A' b b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : EqOn A A' support →
    EqOn b b' support → ∀ x ∈ source, rate x A b = rate x A' b'

variable [I.Boundaryless] [T2Space M]

/-- **Parallel transport along short segments.** -/
theorem nonempty_segmentTransport (F : QuaternionBundle T) (x₀ : M) :
    Nonempty (F.SegmentTransport x₀) := by
  set k := T.index x₀
  obtain ⟨q, K, S, hq, hK, hKk, hqK, hS, hxS, hSc, hq0, hq1⟩ := exists_segments (I := I) x₀
    ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀))
  have hk (p) : q p ∈ T.source k := hKk (hqK p)
  have hsm {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
      {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) :
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : P × M =>
        transport (F.connectionPath k q (B z.1) (extChartAt I x₀ z.2)) 1) (U ×ˢ S) := by
    have h1 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞
        (fun z : P × M => (z.1, extChartAt I x₀ z.2)) (U ×ˢ S) :=
      contMDiffOn_fst.prodMk_space ((contMDiffOn_extChartAt (x := x₀)).comp contMDiffOn_snd
        fun z hz => hSc hz.2)
    have h2 : MapsTo (fun z : P × M => (z.1, extChartAt I x₀ z.2)) (U ×ˢ S) (U ×ˢ univ) :=
      fun z hz => ⟨hz.1, mem_univ _⟩
    have h3 := (contDiffOn_transport_connectionPath hq hk hU hB).contMDiffOn.comp h1 h2
    exact h3
  have hcongr {A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : EqOn A A' K) :
      F.connectionPath k q A = F.connectionPath k q A' :=
    formPath_congr hqK fun x hx => congrArg (· + F.referenceForm k x) (h hx)
  exact ⟨{
    index := k
    source := S
    support := K
    hol := fun x A => transport (F.connectionPath k q A (extChartAt I x₀ x)) 1
    rate := fun x A => F.transportRate k q A (extChartAt I x₀ x)
    source_mem := hS.mem_nhds hxS
    source_subset := fun x hx => by
      have := hk (0, extChartAt I x₀ x)
      rwa [hq0 x hx] at this
    isCompact_support := hK
    hol_ne_zero := fun x A => transport_connectionPath_ne_zero _ 1
    contMDiffOn_hol := hsm
    contMDiffOn_rate := fun {P _ _ _ U B} hU hB v => by
      have h1 := contMDiffOn_fderiv_fst (hU.prod hS) (hsm hU hB) v
      have h2 := conjugation.contMDiff.comp_contMDiffOn (hsm hU hB)
      have h3 := (((contDiff_fst (𝕜 := ℝ) (E := ℍ[ℝ]) (F := ℍ[ℝ]) (n := ∞)).mul
        contDiff_snd).neg).contMDiff.comp_contMDiffOn (h1.prodMk_space h2)
      refine h3.congr fun z hz => ?_
      have h4 : F.transportRate k q (B z.1) (extChartAt I x₀ z.2) (variation B z.1 v) =
          -(fderiv ℝ (fun r => transport (F.connectionPath k q (B r) (extChartAt I x₀ z.2)) 1)
            z.1 v * star (transport (F.connectionPath k q (B z.1) (extChartAt I x₀ z.2)) 1)) := by
        rw [fderiv_transport_connectionPath hq hk hU hB hz.1, star_transport
          (isImaginaryPath_connectionPath hq hk (hB.isSmooth hz.1) _), neg_mul, neg_neg,
          mul_inv_cancel_right₀ (transport_connectionPath_ne_zero _ 1)]
      exact h4
    fderiv_hol := fun hU hB p hp x _ v => fderiv_transport_connectionPath hq hk hU hB hp v _
    hol_gaugeTransform := fun {A u} hA hu x hx => by
      have h := transport_gaugeTransform hq hk hA hu (extChartAt I x₀ x) 1
      rwa [hq0 x hx, hq1] at h
    rate_gaugeTransform := fun {A b u} hA hb hu x hx => by
      have h := transportRate_gaugeTransform hq hk hA hb hu (extChartAt I x₀ x)
      rwa [hq1] at h
    rate_covForm := fun {A ξ} hA hξ h0 x hx => by
      have h := transportRate_covForm hq hk hA hξ h0 (extChartAt I x₀ x)
      rwa [hq0 x hx, hq1] at h
    hol_congr := fun {A A'} h x _ => by rw [hcongr h]
    rate_congr := fun {A A' b b'} h h' x _ => by
      show _ * linearIntegral _ (dressed _ (F.formPath k q b _)) * _ =
        _ * linearIntegral _ (dressed _ (F.formPath k q b' _)) * _
      rw [hcongr h, formPath_congr hqK h'] }⟩

end FurtherProofs.InstantonKnot.QuaternionBundle

end
