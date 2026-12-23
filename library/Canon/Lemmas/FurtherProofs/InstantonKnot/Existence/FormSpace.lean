/-
The square-integral product of one-forms with values in the adjoint bundle.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeSplit

/-!
# The inner product space of one-forms

## Main definitions

* `FurtherProofs.InstantonKnot.OneFormSpace g P`: the one-forms of the bundle `P`, with the
  square-integral product of the metric `g`.
* `FurtherProofs.InstantonKnot.OneFormSpace.mk`,
  `FurtherProofs.InstantonKnot.OneFormSpace.form`: from one-forms to vectors and back.

## Main result

* `FurtherProofs.InstantonKnot.formDensity_chart`: the integrand in a chart.
-/

open Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}

/-- A one-form as a pair without section. -/
theorem inr_mem_pairForms {P : BifoldBundle A} {b : FrameOneForm A} :
    ((0 : FrameZeroForm A), b) ∈ pairForms P ↔ P.IsOneForm b :=
  and_iff_right (pairForms P).zero_mem.1

/-- The one-forms of the bundle. -/
def oneForms (P : BifoldBundle A) : Submodule ℝ (FrameOneForm A) :=
  (pairForms P).comap (LinearMap.inr ℝ (FrameZeroForm A) (FrameOneForm A))

/-- The one-forms of the bundle, as the space of the square-integral product of the metric. -/
def OneFormSpace (_ : BifoldMetric A) (P : BifoldBundle A) : Type _ := oneForms P

section

variable {g : BifoldMetric A} {P : BifoldBundle A}

instance : AddCommGroup (OneFormSpace g P) := inferInstanceAs (AddCommGroup (oneForms P))

instance : Module ℝ (OneFormSpace g P) := inferInstanceAs (Module ℝ (oneForms P))

namespace OneFormSpace

variable (g) in
/-- A one-form as a vector. -/
def mk (b : FrameOneForm A) (hb : P.IsOneForm b) : OneFormSpace g P :=
  ⟨b, inr_mem_pairForms.2 hb⟩

/-- The one-form of a vector. -/
def form (b : OneFormSpace g P) : FrameOneForm A := b.1

theorem isOneForm (b : OneFormSpace g P) : P.IsOneForm b.form := inr_mem_pairForms.1 b.2

theorem ext {a b : OneFormSpace g P} (h : a.form = b.form) : a = b := Subtype.ext h

@[simp]
theorem form_mk {b : FrameOneForm A} (hb : P.IsOneForm b) : (mk g b hb).form = b := rfl

@[simp]
theorem form_zero : (0 : OneFormSpace g P).form = 0 := rfl

@[simp]
theorem form_add (a b : OneFormSpace g P) : (a + b).form = a.form + b.form := rfl

@[simp]
theorem form_sub (a b : OneFormSpace g P) : (a - b).form = a.form - b.form := rfl

@[simp]
theorem form_neg (a : OneFormSpace g P) : (-a).form = -a.form := rfl

@[simp]
theorem form_smul (c : ℝ) (b : OneFormSpace g P) : (c • b).form = c • b.form := rfl

end OneFormSpace

end

variable [IsManifold (𝓡 3) ∞ M] (g : BifoldMetric A) (P : BifoldBundle A)

/-- The pointwise product of two one-forms. -/
def formDensity (a b : FrameOneForm A) : M → ℝ :=
  pairProduct (bifoldRiemannMetric g) g P (0, a) (0, b)

variable {g P} in
/-- The product in a chart. -/
theorem formDensity_chart {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    formDensity g P a b (A.chart i x) =
      ∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a i x μ) (b i x ν) := by
  rw [formDensity, pairProduct_chart _ g (inr_mem_pairForms.2 ha) (inr_mem_pairForms.2 hb) hx,
    pullbackDensity_bifoldRiemannMetric g hx, div_eq_iff (sqrt_det_pos g hx).ne', mul_comm _ (√_)]
  show √(g.gram i x).det * innerEnd 0 0 + Perturbation.innerDensity g i a b x = _
  rw [show innerEnd 0 0 = 0 by simp [innerEnd], mul_zero, zero_add]
  rfl

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The square-integral product. -/
private def formProduct (a b : FrameOneForm A) : ℝ :=
  ∫ p, formDensity g P a b p ∂Riemannian.volumeMeasure (bifoldRiemannMetric g)

variable {g P} in
/-- The pointwise product of two one-forms is integrable. -/
theorem integrable_formDensity {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b) :
    Integrable (formDensity g P a b) (Riemannian.volumeMeasure (bifoldRiemannMetric g)) :=
  integrable_pairProduct _ g (inr_mem_pairForms.2 ha) (inr_mem_pairForms.2 hb)

/-- The square-integral product on the one-forms. -/
@[reducible]
def formCore : InnerProductSpace.Core ℝ (OneFormSpace g P) where
  inner a b := formProduct g P a.form b.form
  conj_inner_symm a b := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [formDensity, pairProduct]
    rw [pairDensity_comm g (ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p))]
  re_inner_nonneg b := integral_nonneg fun p => div_nonneg
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (innerEnd_self_nonneg _))
      (innerDensity_self_nonneg g _ (ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p))))
    (Real.sqrt_nonneg _)
  add_left a b c := by
    refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (integral_add
      (integrable_formDensity a.isOneForm c.isOneForm)
      (integrable_formDensity b.isOneForm c.isOneForm))
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    rw [formDensity_chart (a + b).isOneForm c.isOneForm hx,
      formDensity_chart a.isOneForm c.isOneForm hx, formDensity_chart b.isOneForm c.isOneForm hx]
    simp only [OneFormSpace.form_add, Pi.add_apply, innerEnd_add_left, mul_add,
      Finset.sum_add_distrib]
  smul_left a b r := by
    refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (integral_const_mul _ _)
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    rw [formDensity_chart (r • a).isOneForm b.isOneForm hx,
      formDensity_chart a.isOneForm b.isOneForm hx]
    simp only [OneFormSpace.form_smul, Pi.smul_apply, innerEnd_smul_left, Finset.mul_sum,
      conj_trivial, mul_left_comm r]
  definite b hb := OneFormSpace.ext (congrArg Prod.snd (eq_zero_of_integral_pairProduct_self g
    (inr_mem_pairForms.2 b.isOneForm) hb))

instance : NormedAddCommGroup (OneFormSpace g P) := (formCore g P).toNormedAddCommGroup

instance : InnerProductSpace ℝ (OneFormSpace g P) := InnerProductSpace.ofCore (formCore g P).toCore

end FurtherProofs.InstantonKnot
