/-
Operators of Dirac type on sections with exponential weights.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Fredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.BoundedJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# Exponential weights

Let `φ` be a function with bounded derivatives.  The product with the exponential of `φ` carries an
operator of Dirac type on the sections whose products with the exponential of `-φ` are of class
`L²_1` to the sum of this operator and the symbol of the differential of `φ`.  On a four-manifold
the kernel of the sum consists of smooth solutions, divided by the exponential, and the same holds
for the formal adjoint with the opposite weight.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsExponent`: functions with bounded derivatives.
* `FurtherProofs.InstantonKnot.MetricFrame.weightTerm`: the symbol of the differential.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_of_diracOperator_weightTerm_eq_zero`: the
  kernel.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_of_formalAdjoint_weightTerm_eq_zero`: the
  kernel of the formal adjoint.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol IsLayered isLayered_fieldMulL symbolAt)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {φ ψ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}

namespace MetricFrame

/-- The function `φ` is smooth with bounded derivatives, so that its exponential is a weight. -/
structure IsExponent (T : MetricFrame I M n) (φ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  exists_bound : ∃ C, ∀ x i, |frameDeriv T.frame i φ x| ≤ C

/-- The time on ends. -/
theorem IsNeckTime.isExponent (h : T.IsNeckTime φ) : T.IsExponent φ where
  contMDiff := h.contMDiff
  exists_bound := ⟨1, fun x i => (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (f := fun i => frameDeriv T.frame i φ x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (h.sum_sq_frameDeriv_le x))⟩

namespace IsExponent

variable (h : T.IsExponent φ)
include h

theorem frameDeriv_const_mul (c : ℝ) (x : M) (i : Fin n) :
    frameDeriv T.frame i (fun x => c * φ x) x = c * frameDeriv T.frame i φ x := by
  have h1 := MetricBundle.deriv_const_smul (F := MetricBundle.trivial T ℝ) (i := i)
    (h.contMDiff.mdifferentiableAt (x := x) (by simp)) c
  rwa [MetricBundle.deriv_trivial, MetricBundle.deriv_trivial] at h1

theorem const_mul (c : ℝ) : T.IsExponent fun x => c * φ x where
  contMDiff := contMDiff_const.mul h.contMDiff
  exists_bound := by
    obtain ⟨C, hC⟩ := h.exists_bound
    refine ⟨|c| * C, fun x i => ?_⟩
    rw [h.frameDeriv_const_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x i) (abs_nonneg c)

theorem sub (h' : T.IsExponent ψ) : T.IsExponent fun x => φ x - ψ x where
  contMDiff := h.contMDiff.sub h'.contMDiff
  exists_bound := by
    obtain ⟨C, hC⟩ := h.exists_bound
    obtain ⟨C', hC'⟩ := h'.exists_bound
    refine ⟨C + C', fun x i => ?_⟩
    have h1 := MetricBundle.deriv_sub (F := MetricBundle.trivial T ℝ) (i := i)
      (h.contMDiff.mdifferentiableAt (x := x) (by simp))
      (h'.contMDiff.mdifferentiableAt (x := x) (by simp))
    simp only [MetricBundle.deriv_trivial] at h1
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add (hC x i) (hC' x i))

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]

theorem stronglyMeasurable_frameDeriv (i : Fin n) : StronglyMeasurable (frameDeriv T.frame i φ) :=
  (funext (MetricBundle.deriv_trivial (T := T) i φ)) ▸
    (MetricBundle.isSmooth_trivial.2 h.contMDiff).stronglyMeasurable_deriv i

variable [MeasurableSpace E] [BorelSpace E]

/-- The symbol of the differential is a bounded field. -/
theorem memLp_symbolAt (γ : Fin n → V →L[ℝ] W) : MemLp (symbolAt T.frame γ φ) ∞ T.volume := by
  obtain ⟨C, hC⟩ := h.exists_bound
  refine memLp_top_of_bound (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (h.stronglyMeasurable_frameDeriv i).smul stronglyMeasurable_const).aestronglyMeasurable
      (∑ i, C * ‖γ i‖)
    (ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x i) (norm_nonneg _)

end IsExponent

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- Multiplication by the symbol of the differential of the exponent of a weight. -/
def weightTerm (T : MetricFrame I M n) (γ : Fin n → V →L[ℝ] W) (hφ : T.IsExponent φ) :
    Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  fieldMulL T.volume (symbolAt T.frame γ φ) (hφ.memLp_symbolAt γ)

theorem coeFn_weightTerm (γ : Fin n → V →L[ℝ] W) (hφ : T.IsExponent φ) (f : Lp V 2 T.volume) :
    T.weightTerm γ hφ f =ᵐ[T.volume] fun x => ∑ i, frameDeriv T.frame i φ x • γ i (f x) := by
  filter_upwards [coeFn_fieldMulL (hφ.memLp_symbolAt γ) f] with x hx
  refine hx.trans ?_
  simp [symbolAt]

end MetricFrame

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} (hφ : T.IsExponent φ)

/-- The part of order zero commutes with functions. -/
theorem MetricFrame.isLayered_weightTerm (γ : Fin n → V →L[ℝ] W) (τ : M → ℝ) :
    IsLayered τ (T.weightTerm γ hφ) := isLayered_fieldMulL _ τ

/-- **The formal adjoint of an operator with a weight** has the opposite weight. -/
theorem MetricBundle.formalAdjoint_weightTerm (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W)
    (hφ' : T.IsExponent fun x => -φ x) : F'.formalAdjoint γ (T.weightTerm γ hφ) =
      F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i))
        (T.weightTerm (fun i => -ContinuousLinearMap.adjoint (γ i)) hφ') := by
  refine congrArg (F'.diracOperator _) (ContinuousLinearMap.ext fun f =>
    ext_inner_right ℝ fun g => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_weightTerm γ hφ g,
    T.coeFn_weightTerm (fun i => -ContinuousLinearMap.adjoint (γ i)) hφ' f] with x h1 h2
  rw [h1, h2, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := MetricBundle.deriv_neg (F := MetricBundle.trivial T ℝ) (i := i)
    (hφ.contMDiff.mdifferentiableAt (x := x) (by simp))
  rw [MetricBundle.deriv_trivial, MetricBundle.deriv_trivial] at h3
  rw [real_inner_smul_left, real_inner_smul_right, _root_.neg_apply, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, h3, neg_mul_neg]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **The kernel of an operator of Dirac type with a weight** consists of smooth solutions, divided
by the exponential. -/
theorem IsParallelSymbol.exists_of_diracOperator_weightTerm_eq_zero (hE : finrank ℝ E = 4)
    (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ) {K : F.jets}
    (hK : F.diracOperator γ (T.weightTerm γ hφ) K = 0) :
    ∃ a, F.IsSmooth a ∧ (∀ x, ∑ i, γ i (F.deriv i a x) = 0) ∧
      MemLp (fun x => Real.exp (-φ x) • a x) 2 T.volume ∧
      MemLp (fun x => Real.exp (-φ x) • F.gradient a x) 2 T.volume ∧ (a = 0 → K = 0) := by
  have h1 : ∀ᵐ x ∂T.volume, ∑ i, γ i (F.jetGradient K x i) +
      ∑ i, frameDeriv T.frame i φ x • γ i (F.jetValue K x) = 0 := by
    rw [MetricBundle.diracOperator_eq_add] at hK
    filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := γ) K,
      T.coeFn_weightTerm γ hφ (F.jetValue K), Lp.coeFn_add (F.diracOperator γ 0 K)
        (T.weightTerm γ hφ (F.jetValue K)), Lp.coeFn_zero W 2 T.volume] with x h1 h2 h3 h4
    rw [hK] at h3
    rw [← h1, ← h2, ← Pi.add_apply, ← h3, h4]
    rfl
  set f := F.jetValue K
  set g := F.jetGradient K
  set θ : M → ℝ := fun x => Real.exp (φ x)
  have hθ : ContMDiff I 𝓘(ℝ) ∞ θ := Real.contDiff_exp.comp_contMDiff hφ.contMDiff
  have hd (x : M) (i : Fin n) : frameDeriv T.frame i θ x = θ x * frameDeriv T.frame i φ x := by
    rw [PropertyP.frameDeriv_comp_real (p := Real.exp) Real.differentiable_exp.differentiableAt
      (hφ.contMDiff.mdifferentiableAt (by simp)), Real.deriv_exp]
  have h2 := (MetricBundle.isLocalJet_jet K).smul hθ
  have h3 (x : M) : ∑ i, γ i (frameDeriv T.frame i θ x • f x + θ x • g x i) =
      θ x • (∑ i, γ i (g x i) + ∑ i, frameDeriv T.frame i φ x • γ i (f x)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd, map_add, map_smul, map_smul, mul_smul, smul_add, add_comm]
  obtain ⟨a, ha, hfa⟩ := h2.exists_isSmooth hE hγ hγ' (Z := 0)
    (fun x u _ => MetricBundle.isSmooth_zero.isSmoothAt x) (q := 0)
    ⟨fun _ _ _ => map_zero _, fun _ _ _ _ => by simp⟩ (κ := 0) (h1.mono fun x hx =>
      (add_zero _).trans ((add_zero _).trans ((h3 x).trans (by rw [hx, smul_zero]; rfl))))
        fun m _ => MetricBundle.isSmooth_zero.memLoc _
  have h4 := (h2.congr hfa (ae_eq_refl _)).ae_eq ha.isLocalJet
  have h5 (x : M) (v : V) : Real.exp (-φ x) • θ x • v = v := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  obtain ⟨C, hC⟩ := hφ.exists_bound
  have h6 : ∀ᵐ x ∂T.volume, ∀ i, F.deriv i a x =
      θ x • (frameDeriv T.frame i φ x • f x + g x i) := by
    filter_upwards [h4] with x hx i
    refine (congrArg (fun v : PiLp 2 fun _ : Fin n => V => v i) hx.symm).trans ?_
    rw [smul_add, smul_smul, ← hd]
  refine ⟨a, ha, fun x => ?_, ?_, ?_, fun h0 => ?_⟩
  · have h7 := (isParallelSymbol_iff.1 hγ).isSmooth (MetricBundle.isSmooth_gradient ha)
    have h8 := MetricBundle.eqOn_of_ae_eq (F := F') isOpen_univ (fun x _ => h7.isSmoothAt x)
      (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) (by
        filter_upwards [h1, h6] with x hx hx' _
        refine (symbolMap_apply γ _).trans ?_
        simp only [MetricBundle.gradient_apply, hx', map_smul, map_add, ← Finset.smul_sum,
          Finset.sum_add_distrib]
        rw [add_comm, hx, smul_zero, Pi.zero_apply]) (mem_univ x)
    exact (symbolMap_apply γ _).symm.trans h8
  · refine (Lp.memLp f).ae_eq ?_
    filter_upwards [hfa] with x hx
    rw [← hx, h5]
  · refine MemLp.of_eval_piLp fun i => ?_
    have h7 : MemLp (fun x => frameDeriv T.frame i φ x • f x) 2 T.volume := by
      refine ((Lp.memLp f).const_smul C).of_le
        ((hφ.stronglyMeasurable_frameDeriv i).aestronglyMeasurable.smul (Lp.memLp f).1)
          (ae_of_all _ fun x => ?_)
      rw [Pi.smul_apply, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hC x i).trans (le_abs_self C)) (norm_nonneg _)
    refine (h7.add ((Lp.memLp g).eval_piLp i)).ae_eq ?_
    filter_upwards [h6] with x hx
    rw [PiLp.smul_apply, MetricBundle.gradient_apply, hx, h5]
    rfl
  · refine F.injective_jetValue ((Lp.ext ?_).trans (map_zero _).symm)
    filter_upwards [hfa, Lp.coeFn_zero V 2 T.volume] with x hx hx'
    rw [hx', ← h5 x (f x), show θ x • f x = a x from hx, h0]
    exact smul_zero _

/-- **The kernel of the formal adjoint with a weight** consists of smooth solutions, multiplied by
the exponential. -/
theorem IsParallelSymbol.exists_of_formalAdjoint_weightTerm_eq_zero (hE : finrank ℝ E = 4)
    (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ) {K : F'.jets}
    (hK : F'.formalAdjoint γ (T.weightTerm γ hφ) K = 0) :
    ∃ b, F'.IsSmooth b ∧ (∀ x, ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i b x) = 0) ∧
      MemLp (fun x => Real.exp (φ x) • b x) 2 T.volume ∧
      MemLp (fun x => Real.exp (φ x) • F'.gradient b x) 2 T.volume ∧ (b = 0 → K = 0) := by
  have hφ' : T.IsExponent fun x => -φ x := by simpa using hφ.const_mul (-1)
  rw [F'.formalAdjoint_weightTerm hφ γ hφ'] at hK
  obtain ⟨b, hb, h1, h2, h3, h4⟩ :=
    hγ.adjoint.exists_of_diracOperator_weightTerm_eq_zero hφ' hE hγ'.adjoint hK
  simp only [neg_neg] at h2 h3
  refine ⟨b, hb, fun x => ?_, h2, h3, h4⟩
  simpa using h1 x

end FurtherProofs.InstantonKnot
