/-
Operators of Dirac type on sections of class `L²_1` of metric bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Operators of Dirac type over orbifolds

A symbol `γ` and a bounded operator `B` on square integrable sections, not necessarily local, give
the operator `u ↦ ∑ i, γ i (∇ i u) + B u` from `L²_1` to `L²`.  Cut-offs commute with its principal
part up to the symbol of their differential.

## Main definitions

* `FurtherProofs.Orbifold.lpSmul`: multiplication by a cut-off.
* `FurtherProofs.Orbifold.MetricFrame.lpSymbol`: multiplication by the symbol of the differential
  of a cut-off.
* `FurtherProofs.Orbifold.MetricBundle.diracOperator`: the operator.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.diracOperator_jetSmul`: the commutation with cut-offs.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (symbolMap symbolMap_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {θ : X → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}

private theorem memLp_top_smul_id (hθ : T.IsBoundedCutoff θ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] : MemLp (fun x => θ x • ContinuousLinearMap.id ℝ V) ∞ T.volume := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  refine memLp_top_of_bound (hθ.contMDiff.continuous.aestronglyMeasurable.smul_const _) C
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC x).1

variable (V) in
/-- Multiplication by a cut-off. -/
def lpSmul (hθ : T.IsBoundedCutoff θ) : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume :=
  fieldMulL T.volume (fun x => θ x • ContinuousLinearMap.id ℝ V) (memLp_top_smul_id hθ V)

/-- It is the pointwise product. -/
theorem coeFn_lpSmul (hθ : T.IsBoundedCutoff θ) (f : Lp V 2 T.volume) :
    lpSmul V hθ f =ᵐ[T.volume] fun x => θ x • f x := coeFn_fieldMulL _ f

namespace MetricFrame

/-- The symbol at the differential of a function. -/
def symbolAt (T : MetricFrame I X n) (γ : Fin n → V →L[ℝ] W) (θ : X → ℝ) (x : X) : V →L[ℝ] W :=
  ∑ i, T.frameDeriv i θ x • γ i

/-- The symbol at the differential of a cut-off is a bounded field. -/
theorem memLp_top_symbolAt (T : MetricFrame I X n) (hθ : T.IsBoundedCutoff θ)
    (γ : Fin n → V →L[ℝ] W) : MemLp (T.symbolAt γ θ) ∞ T.volume := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hd (i : Fin n) : StronglyMeasurable (T.frameDeriv i θ) :=
    (funext (MetricBundle.deriv_trivial (T := T) i θ)) ▸
      (MetricBundle.isSmooth_trivial.2 hθ.contMDiff).stronglyMeasurable_deriv i
  refine memLp_top_of_bound (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (hd i).smul stronglyMeasurable_const).aestronglyMeasurable (∑ i, C * ‖γ i‖)
    (ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hC x).2 i) (norm_nonneg _)

/-- Multiplication by the symbol at the differential of a cut-off. -/
def lpSymbol (T : MetricFrame I X n) (γ : Fin n → V →L[ℝ] W) (hθ : T.IsBoundedCutoff θ) :
    Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  fieldMulL T.volume (T.symbolAt γ θ) (T.memLp_top_symbolAt hθ γ)

theorem coeFn_lpSymbol (hθ : T.IsBoundedCutoff θ) (f : Lp V 2 T.volume) :
    T.lpSymbol γ hθ f =ᵐ[T.volume] fun x => ∑ i, T.frameDeriv i θ x • γ i (f x) := by
  filter_upwards [coeFn_fieldMulL (T.memLp_top_symbolAt hθ γ) f] with x hx
  refine hx.trans ?_
  simp [symbolAt]

end MetricFrame

namespace MetricBundle

variable [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : X → V}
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
theorem jetValue_jetSmul (hθ : T.IsBoundedCutoff θ) (J : F.jets) :
    F.jetValue (F.jetSmul hθ J) = lpSmul V hθ (F.jetValue J) :=
  Lp.ext ((coeFn_jetValue_jetSmul hθ J).trans (coeFn_lpSmul hθ (F.jetValue J)).symm)

/-- **Cut-offs commute with the operator up to the symbol of their differential**, if they commute
with the part of order zero. -/
theorem diracOperator_jetSmul (hθ : T.IsBoundedCutoff θ) (J : F.jets)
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

end FurtherProofs.Orbifold
