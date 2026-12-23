/-
Functions on a punctured surface in turned frames.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.RegaugeFunctions
import Mathlib.Analysis.Complex.Isometry

/-!
# Turned frames of a punctured surface

The frame `X`, `iX` of a punctured surface may be turned by a measurable function with values in the
circle.  The functions of class `L²_1` stay the same, and the operator `f ↦ df(X) + i df(iX)` is
multiplied by the function.

## Main result

* `FarFloer.Taubes.exists_turnedFrame`: functions and operators in the turned frame.
-/

universe u

open Complex EmbeddedContact Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FarFloer.Taubes

/-- The rotation by a complex number of norm one, as a matrix. -/
def turnMatrix (c : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(c : ℂ).re, -(c : ℂ).im; (c : ℂ).im, (c : ℂ).re]

theorem turnMatrix_mem (c : Circle) :
    turnMatrix c ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have h : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
    rw [← normSq_apply, Circle.normSq_coe]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turnMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  · rw [turnMatrix, Matrix.det_fin_two_of]
    linarith

/-- The rotation of the frame `z`, `i z`. -/
theorem sum_turnMatrix_smul (c : Circle) (z : ℂ) (i : Fin 2) :
    ∑ j, turnMatrix c i j • (![1, I] j * z) = ![1, I] i * (conj (c : ℂ) * z) := by
  rw [Fin.sum_univ_two]
  fin_cases i
  · apply Complex.ext <;> simp [turnMatrix]
  · apply Complex.ext <;> simp [turnMatrix]
    ring

/-- The derivatives along `X` and `i X` of a function with the derivatives `P` in the turned frame
`c⁻¹ X`, `i c⁻¹ X`. -/
private def unturned (c : ℂ) : (PiLp 2 fun _ : Fin 2 => ℂ) →L[ℝ] ℂ × ℂ :=
  let p (i : Fin 2) : (PiLp 2 fun _ : Fin 2 => ℂ) →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
  c.re • (p 0).prod (p 1) + c.im • (p 1).prod (-p 0)

private theorem unturned_apply {c : Circle} {P : PiLp 2 fun _ : Fin 2 => ℂ} {p q : ℂ}
    (h0 : P 0 = turnMatrix c 0 0 • p + turnMatrix c 0 1 • q)
    (h1 : P 1 = turnMatrix c 1 0 • p + turnMatrix c 1 1 • q) : unturned c P = (p, q) := by
  have h : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← normSq_apply, Circle.normSq_coe]
  have h2 : unturned c P = ((c : ℂ).re • P 0 + (c : ℂ).im • P 1,
      (c : ℂ).re • P 1 - (c : ℂ).im • P 0) := by
    simp [unturned, sub_eq_add_neg]
  rw [h2, h0, h1]
  simp only [turnMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, real_smul]
  have h3 : ((c : ℂ).re : ℂ) ^ 2 + ((c : ℂ).im : ℂ) ^ 2 = 1 := by exact_mod_cast h
  refine Prod.ext ?_ ?_
  · push_cast
    linear_combination p * h3
  · push_cast
    linear_combination q * h3

private theorem norm_unturned_le (c : Circle) (P : PiLp 2 fun _ : Fin 2 => ℂ) :
    ‖unturned c P‖ ≤ ‖P‖ := by
  have h1 : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← normSq_apply, Circle.normSq_coe]
  have h2 : ‖P‖ ^ 2 = ‖P 0‖ ^ 2 + ‖P 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h3 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • P 0 + b • P 1‖ ≤ ‖P‖ := by
    refine (norm_add_le _ _).trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg P)).2
    rw [norm_smul, norm_smul, h2, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 := sq_nonneg (|a| * ‖P 1‖ - |b| * ‖P 0‖)
    rw [← sq_abs a, ← sq_abs b] at hab
    linear_combination h4 + (‖P 0‖ ^ 2 + ‖P 1‖ ^ 2) * hab
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact h3 h1
  · have h4 : (unturned c P).2 = (-(c : ℂ).im) • P 0 + (c : ℂ).re • P 1 := by
      simp [unturned]
      ring
    rw [h4]
    exact h3 (by rw [neg_sq, add_comm, h1])

variable {M : Type u} {v : Parametrisation M} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ} (hX : IsSurfaceField v σ l X)

/-- **Functions and operators in the turned frame** `V⁻¹ X`, `i V⁻¹ X`. -/
theorem exists_turnedFrame {V : surface v → Circle} (hV : Measurable fun z => (V z : ℂ)) :
    ∃ T : MetricFrame 𝓘(ℝ, ℂ) (surface v) 2,
      (∀ i z, T.frame i z = (show ℂ from ![1, I] i * (conj (V z : ℂ) * X z))) ∧
      T.volume = (surfaceMetric hX).volume ∧
      ∃ (a : SobolevField hX ≃L[ℝ] (MetricBundle.trivial T ℂ).jets)
        (b : SquareField hX ≃L[ℝ] Lp ℂ 2 T.volume),
        (∀ K, (MetricBundle.trivial T ℂ).jetValue (a K) =ᵐ[T.volume]
          (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K) ∧
        (∀ K, ∀ᵐ z ∂T.volume, ‖(MetricBundle.trivial T ℂ).jetGradient (a K) z‖ =
          ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetGradient K z‖) ∧
        (∃ U : surface v → (PiLp 2 fun _ : Fin 2 => ℂ) →L[ℝ] ℂ × ℂ, (∀ z P, ‖U z P‖ ≤ ‖P‖) ∧
          ∀ K, ∀ᵐ z ∂T.volume, ((MetricBundle.trivial (surfaceMetric hX) ℂ).jetGradient K z 0,
            (MetricBundle.trivial (surfaceMetric hX) ℂ).jetGradient K z 1) =
              U z ((MetricBundle.trivial T ℂ).jetGradient (a K) z)) ∧
        (∀ f, b f =ᵐ[T.volume] fun z => V z * f z) ∧
        ∀ K, b ((MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 K) =
          (MetricBundle.trivial T ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 (a K) := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have hS (z : surface v) := turnMatrix_mem (V z)
  have hm (i j : Fin 2) : Measurable fun z => turnMatrix (V z) i j := by
    have h1 := measurable_re.comp hV
    have h2 := measurable_im.comp hV
    fin_cases i <;> fin_cases j
    exacts [h1, h2.neg, h2, h1]
  have hT : ((surfaceMetric hX).regauge _ hS hm).volume = (surfaceMetric hX).volume :=
    MetricFrame.volume_regauge _ hS hm
  obtain ⟨a, h1, h2, h3⟩ :=
    MetricBundle.exists_jetEquiv_regauge (T := surfaceMetric hX) (V := ℂ) hS hm
  obtain ⟨b, hb⟩ : ∃ b : SquareField hX ≃L[ℝ] Lp ℂ 2 ((surfaceMetric hX).regauge _ hS hm).volume,
      ∀ f, b f =ᵐ[((surfaceMetric hX).regauge _ hS hm).volume] fun z => V z * f z := by
    rw [hT]
    exact exists_lpEquiv_of_isometry (U := fun z => rotation (V z)) _ fun p =>
      (hV.mul_const p).stronglyMeasurable
  have hF (i : Fin 2) (w : surface v → ℂ) (z : surface v) :
      F.deriv i w z = frameDeriv (surfaceFrame X) i w z := MetricBundle.deriv_trivial i w z
  have hd (i : Fin 2) (w : surface v → ℂ) (z : surface v) :
      (MetricBundle.trivial ((surfaceMetric hX).regauge _ hS hm) ℂ).deriv i w z =
        turnMatrix (V z) i 0 • frameDeriv (surfaceFrame X) 0 w z +
          turnMatrix (V z) i 1 • frameDeriv (surfaceFrame X) 1 w z :=
    (MetricBundle.deriv_trivial i w z).trans ((frameDeriv_regauge hS hm i w z).trans
      (Fin.sum_univ_two _))
  have hUm : AEStronglyMeasurable (fun z : surface v => unturned (V z))
      ((surfaceMetric hX).regauge _ hS hm).volume :=
    ((measurable_re.comp hV).stronglyMeasurable.smul_const _).aestronglyMeasurable.add
      ((measurable_im.comp hV).stronglyMeasurable.smul_const _).aestronglyMeasurable
  have hU : MemLp (fun z : surface v => unturned (V z)) ⊤
      ((surfaceMetric hX).regauge _ hS hm).volume :=
    memLp_top_of_bound hUm 1 (.of_forall fun z => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun P => (norm_unturned_le (V z) P).trans_eq (one_mul _).symm)
  refine ⟨(surfaceMetric hX).regauge _ hS hm, fun i z => sum_turnMatrix_smul (V z) (X z) i, hT, a,
    b, h2, h3, ⟨fun z => unturned (V z), fun z => norm_unturned_le (V z), fun K => ?_⟩, hb,
    fun K => ?_⟩
  · obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Lp (PiLp 2 fun _ : Fin 2 => ℂ) 2 (surfaceMetric hX).volume →L[ℝ]
        Lp (PiLp 2 fun _ : Fin 2 => ℂ) 2 ((surfaceMetric hX).regauge _ hS hm).volume,
        ∀ f, Ψ f =ᵐ[((surfaceMetric hX).regauge _ hS hm).volume] f := by
      rw [hT]
      exact ⟨.id ℝ _, fun f => .rfl⟩
    have h4 (K : SobolevField hX) : (unturned 1).compLpL 2 _ (Ψ (F.jetGradient K)) =
        fieldMulL _ _ hU ((MetricBundle.trivial _ ℂ).jetGradient (a K)) := by
      refine MetricBundle.jets_induction (P := fun K => (unturned 1).compLpL 2 _
        (Ψ (F.jetGradient K)) = fieldMulL _ _ hU ((MetricBundle.trivial _ ℂ).jetGradient (a K)))
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun K w _ hK => Lp.ext ?_) K
      have h4 : ∀ᵐ z ∂((surfaceMetric hX).regauge _ hS hm).volume,
          F.jetGradient K z = F.gradient w z := by
        rw [hT]
        exact hK.snd_ae_eq
      filter_upwards [(unturned 1).coeFn_compLpL (p := 2) (Ψ (F.jetGradient K)),
        hΨ (F.jetGradient K), h4, (h1 K w hK).snd_ae_eq,
        coeFn_fieldMulL hU ((MetricBundle.trivial _ ℂ).jetGradient (a K))] with z k1 k2 k3 k4 k5
      rw [k1, k2, k3, k5]
      refine Eq.trans ?_ (congrArg (unturned (V z)) k4).symm
      have h5 : (V z : ℂ).re ^ 2 + (V z : ℂ).im ^ 2 = 1 := by
        rw [sq, sq, ← normSq_apply, Circle.normSq_coe]
      refine Eq.trans ?_ (unturned_apply (P := (MetricBundle.trivial _ ℂ).gradient w z) (hd 0 w z)
        (hd 1 w z)).symm
      simp [unturned, hF]
    filter_upwards [(unturned 1).coeFn_compLpL (p := 2) (Ψ (F.jetGradient K)),
      hΨ (F.jetGradient K), coeFn_fieldMulL hU ((MetricBundle.trivial _ ℂ).jetGradient (a K))]
      with z k1 k2 k3
    rw [← k3, ← h4, k1, k2]
    simp [unturned, F]
  · refine MetricBundle.jets_induction (P := fun K => b (F.diracOperator ![.id ℝ ℂ, mulI] 0 K) =
      (MetricBundle.trivial _ ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 (a K))
        (isClosed_eq (b.continuous.comp (F.diracOperator _ 0).continuous)
          ((MetricBundle.diracOperator _ _ 0).continuous.comp a.continuous))
            (fun K w _ hK => Lp.ext ?_) K
    have h4 : ∀ᵐ z ∂((surfaceMetric hX).regauge _ hS hm).volume,
        F.diracOperator ![.id ℝ ℂ, mulI] 0 K z =
          ∑ i, (![.id ℝ ℂ, mulI] : Fin 2 → ℂ →L[ℝ] ℂ) i (F.deriv i w z) := by
      rw [hT]
      exact hK.coeFn_diracOperator ![.id ℝ ℂ, mulI]
    filter_upwards [hb (F.diracOperator ![.id ℝ ℂ, mulI] 0 K), h4,
      (h1 K w hK).coeFn_diracOperator ![.id ℝ ℂ, mulI]] with z h4 h5 h6
    have h7 (p : ℂ) : mulI p = I * p := rfl
    rw [h4, h5, h6]
    simp only [Fin.sum_univ_two, hd, hF, Matrix.cons_val_zero, Matrix.cons_val_one,
      ContinuousLinearMap.id_apply, h7]
    apply Complex.ext <;> simp [turnMatrix] <;> ring

end FarFloer.Taubes
