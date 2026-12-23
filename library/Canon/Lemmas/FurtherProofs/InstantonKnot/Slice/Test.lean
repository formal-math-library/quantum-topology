/-
Imaginary sections with compact support and their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Test sections

A connection of a bundle of quaternion algebras acts on the imaginary sections.  It has a gap if the
covariant derivative bounds the smooth sections with compact support in `L²`.  If there are parallel
sections, it can still bound one of the sections with a given derivative.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTest F φ`: smooth imaginary sections with
  compact support.
* `FurtherProofs.InstantonKnot.QuaternionBundle.covForm F A φ`: the covariant derivative of `φ`
  for the connection with the difference `A` from the reference connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap F A C`: the estimate for test sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasPrimitives F A C`: the estimate for one test
  section with a given derivative.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallel_im`: the imaginary part of a section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTest.memLp_covForm`: the covariant derivative of
  a test section is in every Lebesgue space.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The section `φ` is smooth with compact support and imaginary values. -/
structure IsTest (F : QuaternionBundle T) (φ : M → ℍ[ℝ]) : Prop where
  isSmooth : F.IsSmooth φ
  hasCompactSupport : HasCompactSupport φ
  re_eq_zero (x : M) : (φ x).re = 0

/-- The covariant derivative of `φ` for the connection with the difference `A` from the reference
connection. -/
def covForm (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (φ : M → ℍ[ℝ]) (x : M) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => F.deriv i φ x + ⁅A x i, φ x⁆

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {φ ψ : M → ℍ[ℝ]} {x : M}

theorem covForm_apply (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (φ : M → ℍ[ℝ]) (x : M) (i : Fin n) :
    F.covForm A φ x i = F.deriv i φ x + ⁅A x i, φ x⁆ := rfl

variable (F) in
/-- The imaginary part of a section. -/
theorem isParallel_im : IsParallel F.toMetricBundle F.toMetricBundle
    (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
  have h : ∀ p : ℍ[ℝ], p.im = p - p.re • (1 : ℍ[ℝ]) := fun p => by ext <;> simp
  refine ⟨fun {k x} _ p => ?_, fun {k x} _ i p => ?_⟩
  · show F.turn k x p.im = (F.turn k x p).im
    rw [h, h, map_sub, map_smul, F.turn_one, F.re_turn]
  · show F.form k i x p.im = (F.form k i x p).im
    rw [h, h, map_sub, map_smul, F.form_one, F.re_form, zero_smul, smul_zero]

theorem isTest_zero : F.IsTest 0 :=
  ⟨MetricBundle.isSmooth_zero, HasCompactSupport.zero, fun _ => rfl⟩

/-- Sums of test sections. -/
theorem IsTest.add (hφ : F.IsTest φ) (hψ : F.IsTest ψ) : F.IsTest (φ + ψ) where
  isSmooth := hφ.isSmooth.add hψ.isSmooth
  hasCompactSupport := hφ.hasCompactSupport.add hψ.hasCompactSupport
  re_eq_zero x := by rw [Pi.add_apply, Quaternion.re_add, hφ.re_eq_zero, hψ.re_eq_zero, add_zero]

/-- Multiples of test sections. -/
theorem IsTest.smul (hφ : F.IsTest φ) (c : ℝ) : F.IsTest (c • φ) where
  isSmooth := hφ.isSmooth.const_smul c
  hasCompactSupport := hφ.hasCompactSupport.smul_left (f := fun _ => c)
  re_eq_zero x := by rw [Pi.smul_apply, Quaternion.re_smul, hφ.re_eq_zero, smul_zero]

theorem covForm_add (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hφ : F.IsSmooth φ)
    (hψ : F.IsSmooth ψ) : F.covForm A (φ + ψ) = F.covForm A φ + F.covForm A ψ := by
  funext x
  ext i : 1
  have h : F.deriv i (φ + ψ) x = F.deriv i φ x + F.deriv i ψ x :=
    MetricBundle.deriv_add (hφ.isDiffAt x) (hψ.isDiffAt x)
  rw [Pi.add_apply, PiLp.add_apply, covForm_apply, covForm_apply, covForm_apply, h, Pi.add_apply,
    Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

theorem covForm_smul (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hφ : F.IsSmooth φ) (c : ℝ) :
    F.covForm A (c • φ) = c • F.covForm A φ := by
  funext x
  ext i : 1
  have h : F.deriv i (c • φ) x = c • F.deriv i φ x :=
    MetricBundle.deriv_const_smul (hφ.isDiffAt x) c
  rw [Pi.smul_apply, PiLp.smul_apply, covForm_apply, covForm_apply, h, Pi.smul_apply, smul_add,
    Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The covariant derivative of an imaginary section is imaginary. -/
theorem re_covForm (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hφ : F.IsDiffAt φ x)
    (h0 : ∀ x, (φ x).re = 0) (i : Fin n) : (F.covForm A φ x i).re = 0 := by
  have h : (A x i * φ x).re = (φ x * A x i).re := by
    simp only [Quaternion.re_mul]
    ring
  rw [covForm_apply, Quaternion.re_add, re_deriv_eq_zero hφ h0, Ring.lie_def, Quaternion.re_sub, h,
    sub_self, add_zero]

/-- The covariant derivative vanishes outside the support. -/
theorem covForm_eq_zero_of_notMem_tsupport (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (hx : x ∉ tsupport φ) : F.covForm A φ x = 0 := by
  ext i : 1
  rw [covForm_apply, MetricBundle.deriv_eq_zero_of_notMem_tsupport i hx,
    image_eq_zero_of_notMem_tsupport hx, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

variable (F) in
/-- The covariant derivative for the connection `A` bounds the test sections in `L²`. -/
def HasGap (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (C : ℝ≥0) : Prop :=
  ∀ φ : M → ℍ[ℝ], F.IsTest φ → eLpNorm φ 2 T.volume ≤ C * eLpNorm (F.covForm A φ) 2 T.volume

variable (F) in
/-- Each covariant derivative of a test section is that of a test section which it bounds in `L²`.
-/
def HasPrimitives (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (C : ℝ≥0) : Prop :=
  ∀ φ : M → ℍ[ℝ], F.IsTest φ → ∃ ψ, F.IsTest ψ ∧ F.covForm A ψ = F.covForm A φ ∧
    eLpNorm ψ 2 T.volume ≤ C * eLpNorm (F.covForm A φ) 2 T.volume

theorem HasGap.hasPrimitives {C : ℝ≥0} (h : F.HasGap A C) : F.HasPrimitives A C :=
  fun φ hφ => ⟨φ, hφ, rfl, h φ hφ⟩

/-- Greater constants. -/
theorem HasPrimitives.mono {C C' : ℝ≥0} (h : F.HasPrimitives A C) (hC : C ≤ C') :
    F.HasPrimitives A C' := fun φ hφ =>
  let ⟨ψ, hψ, h1, h2⟩ := h φ hφ
  ⟨ψ, hψ, h1, h2.trans (by gcongr)⟩

variable [T2Space M] [BoundarylessManifold I M]

theorem IsTest.memLp (hφ : F.IsTest φ) (p : ℝ≥0∞) : MemLp φ p T.volume :=
  hφ.isSmooth.memLp p hφ.hasCompactSupport

/-- The covariant derivative of a test section is in every Lebesgue space. -/
theorem IsTest.memLp_covForm (hφ : F.IsTest φ)
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K)) (p : ℝ≥0∞) :
    MemLp (F.covForm A φ) p T.volume := by
  refine memLp_piLp_iff.2 fun i => (hφ.isSmooth.memLp_deriv p hφ.hasCompactSupport i).add ?_
  have h1 : (tsupport φ).indicator (fun x => ⁅A x i, φ x⁆) = fun x => ⁅A x i, φ x⁆ :=
    indicator_eq_self.2 fun x hx => by_contra fun h => hx (by
      simp [image_eq_zero_of_notMem_tsupport h, Ring.lie_def])
  rw [← h1, memLp_indicator_iff_restrict (isClosed_tsupport φ).measurableSet]
  have h2 := (hA _ hφ.hasCompactSupport.isCompact).eval_piLp i
  have h3 := (hφ.memLp p).restrict (tsupport φ)
  exact (h3.mul h2).sub (h2.mul h3)

end FurtherProofs.InstantonKnot.QuaternionBundle
