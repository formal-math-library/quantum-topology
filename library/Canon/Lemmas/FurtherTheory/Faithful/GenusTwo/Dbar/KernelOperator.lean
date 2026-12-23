/-
Integral operators with smooth kernels on a compact set, in smooth families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.CompactFamily
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integral operators on a compact set

The integral operators with a smooth kernel on a compact set depend smoothly on a parameter of the
kernel, and they are compact.

## Main results

* `FurtherTheory.Faithful.contDiffAt_kernelOperator`
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

section Pairing

variable {K A : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [NormedRing A] [NormedAlgebra ℂ A]

omit [NormedAlgebra ℂ A] in
/-- Continuous functions on a compact space with a finite measure are integrable. -/
theorem integrable_of_compactSpace (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, A)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral of a product of two continuous functions, as an operator. -/
def integralMul (μ : Measure K) [IsFiniteMeasure μ] : C(K, A) →L[ℂ] C(K, A) →L[ℂ] A :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun f g : C(K, A) => ∫ x, f x * g x ∂μ)
      (fun f f' g => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (integrable_of_compactSpace μ (f * g))
          (integrable_of_compactSpace μ (f' * g)))
      (fun c f g => by simp only [ContinuousMap.smul_apply, smul_mul_assoc, integral_smul])
      (fun f g g' => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_of_compactSpace μ (f * g))
          (integrable_of_compactSpace μ (f * g')))
      (fun c f g => by simp only [ContinuousMap.smul_apply, mul_smul_comm, integral_smul]))
    (μ.real univ) fun f g => by
      refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖g‖) (ae_of_all _ fun x =>
        (norm_mul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg _)))).trans (le_of_eq (by ring))

/-- The value of the operator. -/
theorem integralMul_apply (μ : Measure K) [IsFiniteMeasure μ] (f g : C(K, A)) :
    integralMul μ f g = ∫ x, f x * g x ∂μ :=
  rfl

end Pairing

/-- The value of a smooth family of complex linear operators at a smooth family of vectors. -/
theorem contDiffAt_clm_apply_complex {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {n : WithTop ℕ∞} {L : P → X →L[ℂ] Y} {g : P → X} {p : P} (hL : ContDiffAt ℝ n L p)
    (hg : ContDiffAt ℝ n g p) : ContDiffAt ℝ n (fun q => L q (g q)) p := by
  have h1 : ContDiffAt ℝ n (fun q => (L q).restrictScalars ℝ) p :=
    (ContinuousLinearMap.restrictScalarsL ℂ X Y ℝ ℝ).contDiff.contDiffAt.comp p hL
  exact h1.clm_apply hg

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℂ A]
  {K : Set ℂ} [CompactSpace K] {x₀ : E}

/-- A smooth family of operators to a vector space gives a smooth family of operators to the
continuous functions. -/
theorem contDiffAt_flipOperator {B F : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → ℂ → B →L[ℂ] F}
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (x₀, z)) :
    ContDiffAt ℝ ∞ (fun x => flipOperator (onCompact K (f x))) x₀ := by
  have h2 := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K, B →L[ℂ] F))
    (F := B →L[ℂ] C(K, F)) (n := ∞) (flipOperator.restrictScalars ℝ)
  exact h2.contDiffAt.comp x₀ (contDiffAt_onCompact hf)

/-- The area measure of a set. -/
abbrev areaMeasure (K : Set ℂ) : Measure K :=
  volume.comap Subtype.val

/-- A compact set has finite area. -/
instance isFiniteMeasure_areaMeasure : IsFiniteMeasure (areaMeasure K) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, image_univ,
    Subtype.range_coe]
  exact hK.measure_lt_top

/-- The integral operator with a given kernel. -/
def kernelOperator (K : Set ℂ) [CompactSpace K] (t : ℂ → ℂ → A) : C(K, A) →L[ℂ] C(K, A) :=
  flipOperator (onCompact K fun z => integralMul (areaMeasure K) (onCompact K (t z)))

/-- Integral operators are compact. -/
theorem isCompactOperator_kernelOperator [ProperSpace A] (t : ℂ → ℂ → A) :
    IsCompactOperator (kernelOperator K t) :=
  isCompactOperator_flipOperator _

/-- The value of the integral operator. -/
theorem kernelOperator_apply {t : ℂ → ℂ → A} (ht : ContinuousOn (Function.uncurry t) (K ×ˢ K))
    (G : C(K, A)) (z : K) :
    kernelOperator K t G z = ∫ ζ, t z ζ * G ζ ∂areaMeasure K := by
  let f : C(K × K, A) := ⟨fun p => t p.1 p.2, ht.comp_continuous
    (f := fun p : K × K => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩⟩
  have h1 : ∀ z : K, onCompact K (t z) = f.curry z := fun z => by
    ext ζ
    exact onCompact_apply (ht.comp (f := fun ζ => ((z : ℂ), ζ)) (by fun_prop)
      fun ζ hζ => ⟨z.2, hζ⟩) ζ
  have h2 : ContinuousOn (fun z => integralMul (areaMeasure K) (onCompact K (t z))) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (fun z => integralMul (areaMeasure K) (onCompact K (t z))) =
        fun z => integralMul (areaMeasure K) (f.curry z) := funext fun z => by
      rw [domRestrict_apply, h1]
    rw [this]
    exact (integralMul (areaMeasure K)).continuous.comp f.curry.continuous
  rw [kernelOperator, flipOperator_apply, onCompact_apply h2, h1, integralMul_apply]
  rfl

variable {t : E → ℂ → ℂ → A}

/-- The integrals against a smooth kernel depend smoothly on its first variable and on a
parameter. -/
theorem contDiffAt_integralMul {z : ℂ}
    (ht : ∀ ζ ∈ K, ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => t p.1 p.2.1 p.2.2) (x₀, z, ζ)) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => integralMul (areaMeasure K) (onCompact K (t p.1 p.2)))
      (x₀, z) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × ℂ => onCompact K (t p.1 p.2)) (x₀, z) := by
    refine contDiffAt_onCompact (f := fun (p : E × ℂ) ζ => t p.1 p.2 ζ) fun ζ hζ => ?_
    exact (ht ζ hζ).comp (((x₀, z), ζ) : (E × ℂ) × ℂ) (f := fun q : (E × ℂ) × ℂ =>
      (q.1.1, q.1.2, q.2)) (by fun_prop)
  have h2 := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K, A)) (F := C(K, A) →L[ℂ] A) (n := ∞)
    ((integralMul (areaMeasure K)).restrictScalars ℝ)
  exact h2.contDiffAt.comp (x₀, z) h1

/-- **The integral operator depends smoothly on the kernel.** -/
theorem contDiffAt_kernelOperator
    (ht : ∀ z ∈ K, ∀ ζ ∈ K, ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => t p.1 p.2.1 p.2.2) (x₀, z, ζ)) :
    ContDiffAt ℝ ∞ (fun x => kernelOperator K (t x)) x₀ :=
  contDiffAt_flipOperator (B := C(K, A)) (F := A)
    (f := fun x z => integralMul (areaMeasure K) (onCompact K (t x z)))
    fun z hz => contDiffAt_integralMul (ht z hz)

end FurtherTheory.Faithful

end
