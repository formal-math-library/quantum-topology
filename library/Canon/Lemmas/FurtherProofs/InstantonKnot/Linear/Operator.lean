/-
Operators of Dirac type on sections of class `L²_1` of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# Operators of Dirac type

A symbol `γ` and a bounded operator `B` on square integrable sections, not necessarily local, give
the operator `u ↦ ∑ i, γ i (∇ i u) + B u` from `L²_1` to `L²`.  Cut-offs commute with its principal
part up to the symbol of their differential.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.diracOperator`: the operator.
* `FurtherProofs.InstantonKnot.MetricFrame.lpSymbol`: multiplication by the symbol of the
  differential of a cut-off.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.diracOperator_jetSmul`: the commutation with cut-offs.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (symbolAt lpSmul coeFn_lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {θ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}

namespace MetricFrame

/-- The symbol at the differential of a cut-off is a bounded field. -/
theorem memLp_top_symbolAt (T : MetricFrame I M n) (hθ : IsBoundedCutoff T.frame θ)
    (γ : Fin n → V →L[ℝ] W) : MemLp (symbolAt T.frame γ θ) ∞ T.volume := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hd (i : Fin n) : StronglyMeasurable (frameDeriv T.frame i θ) :=
    (funext (MetricBundle.deriv_trivial (T := T) i θ)) ▸
      (MetricBundle.isSmooth_trivial.2 hθ.contMDiff).stronglyMeasurable_deriv i
  refine memLp_top_of_bound (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (hd i).smul stronglyMeasurable_const).aestronglyMeasurable (∑ i, C * ‖γ i‖)
    (ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hC x).2 i) (norm_nonneg _)

/-- Multiplication by the symbol at the differential of a cut-off. -/
def lpSymbol (T : MetricFrame I M n) (γ : Fin n → V →L[ℝ] W) (hθ : IsBoundedCutoff T.frame θ) :
    Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  fieldMulL T.volume (symbolAt T.frame γ θ) (T.memLp_top_symbolAt hθ γ)

theorem coeFn_lpSymbol (hθ : IsBoundedCutoff T.frame θ) (f : Lp V 2 T.volume) :
    T.lpSymbol γ hθ f =ᵐ[T.volume] fun x => ∑ i, frameDeriv T.frame i θ x • γ i (f x) := by
  filter_upwards [coeFn_fieldMulL (T.memLp_top_symbolAt hθ γ) f] with x hx
  refine hx.trans ?_
  simp [symbolAt]

end MetricFrame

namespace MetricBundle

variable [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : M → V}
  {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- **The operator of Dirac type** `u ↦ ∑ i, γ i (∇ i u) + B u`. -/
def diracOperator (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] W)
    (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) : F.jets →L[ℝ] Lp W 2 T.volume :=
  (symbolMap γ).compLpL 2 T.volume ∘L F.jetGradient + B ∘L F.jetValue

/-- The operator is the sum of its principal part and the part of order zero. -/
theorem diracOperator_eq_add (J : F.jets) :
    F.diracOperator γ B J = F.diracOperator γ 0 J + B (F.jetValue J) := by
  simp [diracOperator]

/-- The principal part is the pointwise operator. -/
theorem coeFn_diracOperator_zero (J : F.jets) :
    F.diracOperator γ 0 J =ᵐ[T.volume] fun x => ∑ i, γ i (F.jetGradient J x i) := by
  have h : F.diracOperator γ 0 J = (symbolMap γ).compLp (F.jetGradient J) := by
    simp [diracOperator]
    rfl
  rw [h]
  filter_upwards [(symbolMap γ).coeFn_compLp (F.jetGradient J)] with x hx
  rw [hx, symbolMap_apply]

/-- The principal part on smooth sections. -/
theorem IsJet.coeFn_diracOperator {J : F.jets} (hJ : F.IsJet J.1 w) (γ : Fin n → V →L[ℝ] W) :
    F.diracOperator γ 0 J =ᵐ[T.volume] fun x => ∑ i, γ i (F.deriv i w x) := by
  filter_upwards [coeFn_diracOperator_zero (γ := γ) J, hJ.snd_ae_eq] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : PiLp 2 fun _ : Fin n => V => γ i (a i)) h2

/-- The value of a section multiplied by a cut-off. -/
theorem jetValue_jetSmul (hθ : IsBoundedCutoff T.frame θ) (J : F.jets) :
    F.jetValue (F.jetSmul hθ J) = lpSmul V hθ (F.jetValue J) :=
  Lp.ext ((coeFn_jetValue_jetSmul hθ J).trans (coeFn_lpSmul hθ (F.jetValue J)).symm)

variable [FiniteDimensional ℝ W]

/-- **Cut-offs commute with the operator up to the symbol of their differential**, if they commute
with the part of order zero. -/
theorem diracOperator_jetSmul (hθ : IsBoundedCutoff T.frame θ) (J : F.jets)
    (hB : B (lpSmul V hθ (F.jetValue J)) = lpSmul W hθ (B (F.jetValue J))) :
    F.diracOperator γ B (F.jetSmul hθ J) =
      lpSmul W hθ (F.diracOperator γ B J) + T.lpSymbol γ hθ (F.jetValue J) := by
  rw [diracOperator_eq_add, diracOperator_eq_add J, jetValue_jetSmul, hB, map_add, add_right_comm]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coeFn_diracOperator_zero (γ := γ) (F.jetSmul hθ J),
    coeFn_diracOperator_zero (γ := γ) J, coeFn_jetGradient_jetSmul hθ J,
    coeFn_lpSmul hθ (F.diracOperator γ 0 J), T.coeFn_lpSymbol (γ := γ) hθ (F.jetValue J),
    Lp.coeFn_add (lpSmul W hθ (F.diracOperator γ 0 J)) (T.lpSymbol γ hθ (F.jetValue J))]
    with x h1 h2 h3 h4 h5 h6
  rw [h1, h6, Pi.add_apply, h4, h5, h2, h3, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [PiLp.add_apply, PiLp.smul_apply, T.tensorDeriv_apply, map_add, map_smul, map_smul]

end MetricBundle

end FurtherProofs.InstantonKnot
