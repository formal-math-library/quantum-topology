/-
The deformation operator in turned frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormMap

/-!
# The deformation operator in turned frames

* `FurtherProofs.InstantonKnot.symbolMap_formMap`: its symbol.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_turnLp`: its values.
-/

open scoped ContDiff ENNReal
open MeasureTheory

namespace FurtherProofs.InstantonKnot

section Algebra

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem valueSymbol_eq (k : Fin 4) :
    valueSymbol V k = formMap (symbolMatrix k) (.id ℝ V) := by
  ext a i
  rw [valueSymbol_apply, formMap_apply]
  rfl

theorem valueTurn_one : PropertyP.valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  rw [valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, symbolMatrix]

/-- **The symbol in turned frames.** -/
theorem symbolMap_formMap {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (U : V →L[ℝ] V)
    (d : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) :
    symbolMap (valueSymbol V) (formMap R (formMap R U) d) =
      formMap (PropertyP.valueTurn R) U (symbolMap (valueSymbol V) d) := by
  simp only [symbolMap_apply, formMap_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [valueSymbol_eq, formMap_formMap, valueTurn_mul_symbolMatrix hR]
  ext i : 1
  simp [formMap_apply, WithLp.ofLp_sum, Matrix.sum_apply, Finset.sum_smul, mul_smul,
    Finset.smul_sum]
  exact Finset.sum_comm

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {s : Set M}

namespace MetricBundle

variable {T : MetricFrame I M 4} {F : MetricBundle T V}

/-- Fields of isomorphisms act on square integrable functions. -/
private theorem exists_lpEquiv {X W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O O' : X → W →L[ℝ] W} (hO : MemLp O ∞ μ)
    (hO' : MemLp O' ∞ μ) (h : ∀ x w, O' x (O x w) = w) (h' : ∀ x w, O x (O' x w) = w) :
    ∃ e : Lp W 2 μ ≃L[ℝ] Lp W 2 μ, ∀ f, e f =ᵐ[μ] fun x => O x (f x) := by
  refine ⟨.equivOfInverse (fieldMulL μ O hO) (fieldMulL μ O' hO') (fun f => Lp.ext ?_)
    fun f => Lp.ext ?_, coeFn_fieldMulL hO⟩
  · filter_upwards [coeFn_fieldMulL hO' (fieldMulL μ O hO f), coeFn_fieldMulL hO f] with x h1 h2
    rw [h1, h2, h]
  · filter_upwards [coeFn_fieldMulL hO (fieldMulL μ O' hO' f), coeFn_fieldMulL hO' f] with x h1 h2
    rw [h1, h2, h']

omit [FiniteDimensional ℝ V] in
/-- The values of the operator in turned frames. -/
theorem exists_turnLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R : X → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hRm : ∀ i l, StronglyMeasurable fun x => R x i l) {U : X → V ≃ₗᵢ[ℝ] V}
    (hU : StronglyMeasurable fun x => (U x : V →L[ℝ] V))
    (hU' : StronglyMeasurable fun x => ((U x).symm : V →L[ℝ] V)) :
    ∃ e : Lp (PiLp 2 fun _ : Fin 4 => V) 2 μ ≃L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 μ,
      ∀ f, e f =ᵐ[μ] fun x => formMap (PropertyP.valueTurn (R x)) (U x) (f x) := by
  have h1 (x : X) := valueTurn_mul_transpose (hR x)
  have h2 (x : X) (i l) : |PropertyP.valueTurn (R x) i l| ≤ 1 :=
    entry_norm_bound_of_unitary ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2 (h1 x)) i l
  have h3 (i l) : StronglyMeasurable fun x => PropertyP.valueTurn (R x) i l := by
    simp only [valueTurn_eq_sum (hR _), Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hRm k 0).smul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => stronglyMeasurable_const.mul (hRm j l))
  have h4 {A : X → Matrix (Fin 4) (Fin 4) ℝ} {Q : X → V ≃ₗᵢ[ℝ] V} (hA : ∀ x i l, |A x i l| ≤ 1)
      (hAm : ∀ i l, StronglyMeasurable fun x => A x i l)
      (hQ : StronglyMeasurable fun x => (Q x : V →L[ℝ] V)) :
      MemLp (fun x => formMap (A x) (Q x : V →L[ℝ] V)) ∞ μ :=
    memLp_top_of_bound (f := fun x => formMap (A x) (Q x : V →L[ℝ] V))
      (stronglyMeasurable_formMap hAm hQ).aestronglyMeasurable (√(4 : ℕ) * ((4 : ℕ) * (1 * 1)))
        (ae_of_all _ fun x => norm_formMap_le zero_le_one (hA x)
          (Q x).toLinearIsometry.norm_toContinuousLinearMap_le)
  refine exists_lpEquiv (h4 h2 h3 hU) (h4 (A := fun x => (PropertyP.valueTurn (R x)).transpose)
    (Q := fun x => (U x).symm) (fun x i l => h2 x l i) (fun i l => h3 l i) hU') (fun x w => ?_)
      fun x w => ?_
  · rw [formMap_formMap, mul_eq_one_comm.1 (h1 x)]
    simp
  · rw [formMap_formMap, h1 x]
    simp

end MetricBundle

end FurtherProofs.InstantonKnot
