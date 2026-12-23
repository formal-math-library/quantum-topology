/-
A one-form whose exterior derivative is the form of a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceForm

/-!
# A potential of the form of a surface

On the irreducible connections of a closed manifold the two-form of a surface is the exterior
derivative of a one-form.  This one-form depends on the reference connection and changes under gauge
transformations.  If the reference connection is reducible, its stabiliser adds only the logarithmic
derivative of the gauge transformations, times a constant.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.surfacePotential F β`: the one-form.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isExtDeriv_surfacePotential`: its exterior
  derivative.
* `FurtherProofs.InstantonKnot.QuaternionBundle.surfacePotential_gaugeTransform`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.pullback_surfacePotential_gaugeTransform`: its
  change under gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

/-- The difference of the pairings of the vertical part with the curvature and of the connection
with the tangent vector. -/
def surfacePotential (F : QuaternionBundle T)
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :
    SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1 := F.gaugePrimitive β - pairPrimitive T β

variable {F : QuaternionBundle T} {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [I.Boundaryless] [T2Space M] [T.HasGreen]
  (hβ : IsClosedBivector T β)
include hβ

/-- **The form of a surface is an exterior derivative.** -/
theorem isExtDeriv_surfacePotential [SigmaCompactSpace M] :
    F.forms.IsExtDeriv F.irreducibles (F.surfacePotential β) (F.surfaceForm β) := by
  have h := (isExtDeriv_gaugePrimitive (F := F) hβ).add
    (((isExtDeriv_pairPrimitive (F := F) hβ).mono (subset_univ _)).const_smul (-1))
  have h1 : F.surfaceForm β + (2 : ℝ) • pairForm T β + (-1 : ℝ) • (2 : ℝ) • pairForm T β =
    F.surfaceForm β := by module
  have h2 : F.gaugePrimitive β + (-1 : ℝ) • pairPrimitive T β = F.surfacePotential β := by
    rw [surfacePotential]
    module
  rwa [h1, h2] at h

/-- The values of the one-form. -/
theorem surfacePotential_apply (hA : A ∈ F.irreducibles) {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : F.IsConnection b) (v : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hv : v 0 = b) :
    F.surfacePotential β A v = ∫ x, ∑ i, ∑ j, β x i j * (⟪F.gaugePart A b x, F.curvature A i j x⟫ -
      ⟪A x i, b x j⟫) ∂T.volume := by
  have h1 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth
    (isSmooth_green (F := F) (A := A) (F.covDivergence A b)) (isSmooth_curvatureForm hA.1.1))
  have h2 := integrable_pair hβ hA.1.1 hb.1
  have h3 : F.gaugePrimitive β A v =
      ∫ x, ∑ i, ∑ j, β x i j * ⟪F.gaugePart A b x, F.curvature A i j x⟫ ∂T.volume := by
    refine (gaugePrimitive_apply hβ hA (v 0)).trans ?_
    rw [hv, gaugeMap_apply hA, smoothPart_apply hb]
  refine (congrArg₂ (· - ·) h3 (pairPrimitive_apply hβ hA.1.1 hb.1 v hv)).trans
    ((integral_sub h1 h2).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
  simp only [mul_sub, Finset.sum_sub_distrib]
  rfl

/-- **The change of the one-form under gauge transformations.**  The section `J` is parallel for the
reference connection, and the derivatives of the gauge transformation are orthogonal to `β`. -/
theorem surfacePotential_gaugeTransform [SigmaCompactSpace M] (hA : A ∈ F.irreducibles)
    {u J : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (hβu : ∀ x j, ∑ i, β x i j • F.deriv i u x = 0)
    (hJ : F.IsSmooth J) (hJ0 : ∀ x, (J x).re = 0) (hJ1 : F.covForm 0 J = 0)
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.IsConnection b) (t : ℝ) :
    F.surfacePotential β (F.gaugeTransform u A)
        (fun _ => conjForm u b + t • F.covForm (F.gaugeTransform u A) J) =
      F.surfacePotential β A (fun _ => b) +
        t * ∫ x, ∑ i, ∑ j, β x i j * ⟪J x, F.curvature 0 i j x⟫ ∂T.volume := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hA' := mem_irreducibles_gaugeTransform hA hu
  have hcJ := isConnection_covForm hA'.1 hJ hJ0
  set A' := F.gaugeTransform u A with e
  have i1 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth
    (isSmooth_green (F := F) (A := A) (F.covDivergence A b)) (isSmooth_curvatureForm hA.1.1))
  have i2 := integrable_pair hβ hA.1.1 hb.1
  have i3 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth hJ
    (isSmooth_curvatureForm (F := F) MetricBundle.isSmooth_zero))
  have i4 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth hJ
    (isSmooth_covExtDeriv (F := F) MetricBundle.isSmooth_zero hA'.1.1))
  have h4 := hβ.integral_covExtDeriv hJ hA'.1.1 0
  rw [surfacePotential_apply hβ hA' ((hb.conjForm hu).add (hcJ.const_smul t)) _ rfl,
    surfacePotential_apply hβ hA hb _ rfl, gaugePart_add hA'.1.1 hA'.2 (hb.conjForm hu)
      (hcJ.const_smul t), gaugePart_smul hA'.1.1 hA'.2 hcJ, gaugePart_covForm hA'.1 hA'.2 hJ hJ0,
    gaugePart_gaugeTransform hA.1 hA.2 hu hb]
  have h5 (x : M) : ∑ i, ∑ j, β x i j * ⟪(u x)⁻¹ * F.deriv i u x, (u x)⁻¹ * b x j * u x⟫ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [← real_inner_smul_left, ← sum_inner, ← mul_smul_comm, ← Finset.mul_sum, hβu,
      mul_zero, inner_zero_left]
  have h6 (x : M) (i j : Fin n) : β x i j * (⟪((fun x => (u x)⁻¹ * F.gaugePart A b x * u x) +
      t • J) x, F.curvature A' i j x⟫ - ⟪A' x i, (conjForm u b + t • F.covForm A' J) x j⟫) =
      β x i j * ⟪F.gaugePart A b x, F.curvature A i j x⟫ - β x i j * ⟪A x i, b x j⟫ +
        t * (β x i j * ⟪J x, F.curvature 0 i j x⟫) +
          t * (β x i j * ⟪J x, F.covExtDeriv 0 A' i j x⟫) -
            β x i j * ⟪(u x)⁻¹ * F.deriv i u x, (u x)⁻¹ * b x j * u x⟫ := by
    have h7 : F.curvature A' i j x = (u x)⁻¹ * F.curvature A i j x * u x :=
      curvature_gaugeTransform (hA.1.1.isDiffAt x) (hu.1.isSmoothAt x) (h0 x) i j
    have h8 := curvature_eq (hA'.1.1.isDiffAt x) i j
    have h9 : F.covForm A' J x j = ⁅A' x j, J x⁆ := by
      have h : F.deriv j J x = 0 := congrArg (fun a => a x j) ((covForm_zero J).symm.trans hJ1)
      rw [covForm_apply, h, zero_add]
    have h10 : ⟪A' x i, ⁅A' x j, J x⁆⟫ = ⟪J x, ⁅A' x i, A' x j⁆⟫ := by
      rw [real_inner_comm, inner_lie_left, ← inner_neg_right, Ring.lie_def, neg_sub, Ring.lie_def]
    have h11 : ⟪A' x i, (u x)⁻¹ * b x j * u x⟫ = ⟪A x i, b x j⟫ +
        ⟪(u x)⁻¹ * F.deriv i u x, (u x)⁻¹ * b x j * u x⟫ := by
      rw [e, gaugeTransform_apply, inner_add_left, inner_conj (h0 x)]
    have h12 : ⟪J x, F.curvature A' i j x⟫ = ⟪J x, F.curvature 0 i j x⟫ +
        ⟪J x, F.covExtDeriv 0 A' i j x⟫ + ⟪J x, ⁅A' x i, A' x j⁆⟫ := by
      rw [h8, covExtDeriv_zero, inner_add_right, inner_add_right]
    have h13 : ⟪(u x)⁻¹ * F.gaugePart A b x * u x, F.curvature A' i j x⟫ =
        ⟪F.gaugePart A b x, F.curvature A i j x⟫ := by
      rw [h7, inner_conj (h0 x)]
    have h14 : (conjForm u b + t • F.covForm A' J) x j =
        (u x)⁻¹ * b x j * u x + t • ⁅A' x j, J x⁆ := by
      rw [← h9]
      rfl
    rw [h14, Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h10, h11, h12, h13]
    ring
  simp only [h6, Finset.sum_sub_distrib, Finset.sum_add_distrib, h5, ← Finset.mul_sum, sub_zero]
  simp only [hJ1, Pi.zero_apply, PiLp.zero_apply, inner_zero_left, mul_zero, add_zero] at h4
  refine (integral_add ((i1.sub i2).add (i3.const_mul t)) (i4.const_mul t)).trans ?_
  refine (congrArg₂ (· + ·) (integral_add (i1.sub i2) (i3.const_mul t))
    ((integral_const_mul t _).trans (congrArg (t * ·) h4))).trans ?_
  rw [mul_zero, add_zero, integral_const_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rfl

/-- **The change of the one-form along families**, if the gauge transformations differ by those
which belong to multiples of `J`. -/
theorem pullback_surfacePotential_gaugeTransform [SigmaCompactSpace M] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P} {p : P}
    {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : P → M → ℍ[ℝ]} {J : M → ℍ[ℝ]} (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (hB' : MapsTo B U F.irreducibles)
    (hu : F.IsSmoothFamily U u) (hu' : ∀ p ∈ U, u p ∈ F.gaugeGroup) (hp : p ∈ U)
    (hβu : ∀ x j, ∑ i, β x i j • F.deriv i (u p) x = 0) (hJ : F.IsSmooth J)
    (hJ0 : ∀ x, (J x).re = 0) (hJ1 : F.covForm 0 J = 0) {v : Fin 1 → P} {t : ℝ}
    (ht : ∀ x, (u p x)⁻¹ * fderiv ℝ (fun q => u q x) p (v 0) = t • J x) :
    (F.surfacePotential β).pullback (fun q => F.gaugeTransform (u q) (B q)) p v =
      (F.surfacePotential β).pullback B p v +
        t * ∫ x, ∑ i, ∑ j, β x i j * ⟪J x, F.curvature 0 i j x⟫ ∂T.volume := by
  have h : variation (fun q => F.gaugeTransform (u q) (B q)) p (v 0) =
      conjForm (u p) (variation B p (v 0)) + t • F.covForm (F.gaugeTransform (u p) (B p)) J := by
    funext x
    rw [← covForm_smul _ hJ, variation_apply, fderiv_gaugeTransform hU hu hu' hB hp]
    simp only [ht]
    rfl
  have h1 (B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      (fun i => variation B p (v i)) = fun _ => variation B p (v 0) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [SectionForm.pullback_apply, SectionForm.pullback_apply, h1, h1, h]
  exact surfacePotential_gaugeTransform hβ (hB' hp) (hu' p hp) hβu hJ hJ0 hJ1
    (isConnection_fderiv hU hB (fun _ hp => (hB' hp).1.2) hp (v 0)) t

end FurtherProofs.InstantonKnot.QuaternionBundle
