/-
Operators of Dirac type on sections with exponential weights over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Layered
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic

/-!
# Exponential weights over orbifolds

Let `φ` be a function with bounded derivatives.  The product with the exponential of `φ` carries an
operator of Dirac type on the sections whose products with the exponential of `-φ` are of class
`L²_1` to the sum of this operator and the symbol of the differential of `φ`.  On a four-orbifold
the kernel of the sum consists of smooth solutions, divided by the exponential, and the same holds
for the formal adjoint with the opposite weight.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsExponent`: functions with bounded derivatives.
* `FurtherProofs.Orbifold.MetricFrame.weightTerm`: the symbol of the differential.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {n : ℕ} {T : MetricFrame I X n} {φ ψ : X → ℝ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}

namespace MetricFrame

/-- The function `φ` is smooth with bounded derivatives, so that its exponential is a weight. -/
structure IsExponent (T : MetricFrame I X n) (φ : X → ℝ) : Prop where
  contMDiff : IsSmoothFunction I φ
  exists_bound : ∃ C, ∀ x i, |T.frameDeriv i φ x| ≤ C

omit [I.Boundaryless] in
/-- The time on ends. -/
theorem IsNeckTime.isExponent (h : T.IsNeckTime φ) : T.IsExponent φ where
  contMDiff := h.contMDiff
  exists_bound := ⟨1, fun x i => (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (f := fun i => T.frameDeriv i φ x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (h.sum_sq_frameDeriv_le x))⟩

namespace IsExponent

variable (h : T.IsExponent φ)
include h

omit [I.Boundaryless] in
theorem frameDeriv_const_mul (c : ℝ) (x : X) (i : Fin n) :
    T.frameDeriv i (fun x => c * φ x) x = c * T.frameDeriv i φ x := by
  have h1 := MetricBundle.deriv_const_smul (F := MetricBundle.trivial T ℝ) (i := i)
    ((MetricBundle.isSmooth_trivial.2 h.contMDiff).isDiffAt x) c
  rwa [MetricBundle.deriv_trivial, MetricBundle.deriv_trivial] at h1

omit [I.Boundaryless] in
theorem const_mul (c : ℝ) : T.IsExponent fun x => c * φ x where
  contMDiff := ContMDiff.mul contMDiff_const h.contMDiff
  exists_bound := by
    obtain ⟨C, hC⟩ := h.exists_bound
    refine ⟨|c| * C, fun x i => ?_⟩
    rw [h.frameDeriv_const_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x i) (abs_nonneg c)

omit [I.Boundaryless] in
theorem sub (h' : T.IsExponent ψ) : T.IsExponent fun x => φ x - ψ x where
  contMDiff := ContMDiff.sub h.contMDiff h'.contMDiff
  exists_bound := by
    obtain ⟨C, hC⟩ := h.exists_bound
    obtain ⟨C', hC'⟩ := h'.exists_bound
    refine ⟨C + C', fun x i => ?_⟩
    have h1 := MetricBundle.deriv_sub (F := MetricBundle.trivial T ℝ) (i := i)
      ((MetricBundle.isSmooth_trivial.2 h.contMDiff).isDiffAt x)
      ((MetricBundle.isSmooth_trivial.2 h'.contMDiff).isDiffAt x)
    simp only [MetricBundle.deriv_trivial] at h1
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add (hC x i) (hC' x i))

variable [MeasurableSpace X] [BorelSpace X]

omit [I.Boundaryless] in
theorem stronglyMeasurable_frameDeriv (i : Fin n) : StronglyMeasurable (T.frameDeriv i φ) :=
  (funext (MetricBundle.deriv_trivial (T := T) i φ)) ▸
    (MetricBundle.isSmooth_trivial.2 h.contMDiff).stronglyMeasurable_deriv i

variable [MeasurableSpace E] [BorelSpace E]

omit [I.Boundaryless] in
/-- The symbol of the differential is a bounded field. -/
theorem memLp_symbolAt (γ : Fin n → V →L[ℝ] W) : MemLp (T.symbolAt γ φ) ∞ T.volume := by
  obtain ⟨C, hC⟩ := h.exists_bound
  refine memLp_top_of_bound (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (h.stronglyMeasurable_frameDeriv i).smul stronglyMeasurable_const).aestronglyMeasurable
      (∑ i, C * ‖γ i‖)
    (ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x i) (norm_nonneg _)

end IsExponent

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- Multiplication by the symbol of the differential of the exponent of a weight. -/
def weightTerm (T : MetricFrame I X n) (γ : Fin n → V →L[ℝ] W) (hφ : T.IsExponent φ) :
    Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  fieldMulL T.volume (T.symbolAt γ φ) (hφ.memLp_symbolAt γ)

omit [I.Boundaryless] in
theorem coeFn_weightTerm (γ : Fin n → V →L[ℝ] W) (hφ : T.IsExponent φ) (f : Lp V 2 T.volume) :
    T.weightTerm γ hφ f =ᵐ[T.volume] fun x => ∑ i, T.frameDeriv i φ x • γ i (f x) := by
  filter_upwards [coeFn_fieldMulL (hφ.memLp_symbolAt γ) f] with x hx
  refine hx.trans ?_
  simp [symbolAt]

end MetricFrame

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  (hφ : T.IsExponent φ)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [I.Boundaryless] in
/-- The part of order zero commutes with functions. -/
theorem MetricFrame.isLayered_weightTerm (γ : Fin n → V →L[ℝ] W) (τ : X → ℝ) :
    IsLayered τ (T.weightTerm γ hφ) := isLayered_fieldMulL _ τ

end FurtherProofs.Orbifold
