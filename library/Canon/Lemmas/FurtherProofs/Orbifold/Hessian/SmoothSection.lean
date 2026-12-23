/-
The smooth sections of a metric bundle over a closed orbifold as an inner product space.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The inner product space of smooth sections over an orbifold

The smooth sections of a metric bundle over a closed orbifold, with the integral of the pointwise
inner product for the volume, form an inner product space, not a complete one.

## Main definition

* `FurtherProofs.Orbifold.SmoothSection`: the space.

## Main results

* `FurtherProofs.Orbifold.SmoothSection.inner_def`: its inner product.
* `FurtherProofs.Orbifold.SmoothSection.eLpNorm_eq`: its norm.
-/

open MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smooth sections as a subspace of the functions. -/
private def MetricBundle.sections (F : MetricBundle T V) : Submodule ℝ (X → V) where
  carrier := {u | F.IsSmooth u}
  add_mem' hu hv := hu.add hv
  zero_mem' := MetricBundle.isSmooth_zero
  smul_mem' c _ hu := hu.const_smul c

/-- The smooth sections of a bundle over a closed orbifold, with the inner product of `L²`. -/
def SmoothSection (F : MetricBundle T V) : Type _ := F.sections

namespace SmoothSection

variable {F : MetricBundle T V}

instance : FunLike (SmoothSection F) X V where
  coe u := u.1
  coe_injective := Subtype.val_injective

/-- A smooth section as an element of the space. -/
def mk (F : MetricBundle T V) (u : X → V) (hu : F.IsSmooth u) : SmoothSection F := ⟨u, hu⟩

/-- The values of a smooth section. -/
@[simp]
theorem coe_mk (u : X → V) (hu : F.IsSmooth u) : ⇑(mk F u hu) = u := rfl

/-- The elements of the space are smooth. -/
theorem isSmooth (u : SmoothSection F) : F.IsSmooth u := u.2

/-- The pointwise inner product is continuous. -/
private theorem continuous_inner (u v : SmoothSection F) : Continuous fun x => ⟪u x, v x⟫ :=
  (u.isSmooth.contMDiff_inner v.isSmooth).continuous

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X]

private theorem integrable_inner [MeasurableSpace X] [BorelSpace X] (u v : SmoothSection F) :
    Integrable (fun x => ⟪u x, v x⟫) T.volume :=
  (continuous_inner u v).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The inner product of smooth sections. -/
@[instance_reducible]
private def core (F : MetricBundle T V) : InnerProductSpace.Core ℝ F.sections :=
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  { inner u v := ∫ x, ⟪u.1 x, v.1 x⟫ ∂T.volume
    conj_inner_symm u v := integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
    re_inner_nonneg u := integral_nonneg fun x => real_inner_self_nonneg
    add_left u v w := by
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (integral_add (integrable_inner u w) (integrable_inner v w))
      exact inner_add_left _ _ _
    smul_left u v c := by
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_const_mul c _)
      exact real_inner_smul_left _ _ _
    definite u h := by
      have h1 := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
        (integrable_inner u u)).1 h
      have h2 := Measure.eq_of_ae_eq h1 (continuous_inner u u) continuous_const
      exact Subtype.ext (funext fun x => inner_self_eq_zero.1 (congrFun h2 x)) }

instance : NormedAddCommGroup (SmoothSection F) := (core F).toNormedAddCommGroup

instance : InnerProductSpace ℝ (SmoothSection F) := .ofCore (core F).toCore

/-- The values of a sum. -/
@[simp]
theorem coe_add (u v : SmoothSection F) : ⇑(u + v) = ⇑u + ⇑v := rfl

/-- The values of a difference. -/
@[simp]
theorem coe_sub (u v : SmoothSection F) : ⇑(u - v) = ⇑u - ⇑v := rfl

/-- The values of zero. -/
@[simp]
theorem coe_zero : ⇑(0 : SmoothSection F) = 0 := rfl

/-- The values of a multiple. -/
@[simp]
theorem coe_smul (c : ℝ) (u : SmoothSection F) : ⇑(c • u) = c • ⇑u := rfl

variable [MeasurableSpace X] [BorelSpace X]

/-- **The inner product is the integral of the pointwise one.** -/
theorem inner_def (u v : SmoothSection F) : ⟪u, v⟫ = ∫ x, ⟪u x, v x⟫ ∂T.volume := by
  obtain rfl : ‹MeasurableSpace X› = borel X := BorelSpace.measurable_eq
  rfl

/-- The norm of a smooth section is its norm in `L²`. -/
theorem eLpNorm_eq (u : SmoothSection F) : eLpNorm u 2 T.volume = ‖u‖ₑ := by
  have h : MemLp u 2 T.volume := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      u.isSmooth.continuous_norm.continuousOn
    exact .of_bound u.isSmooth.stronglyMeasurable.aestronglyMeasurable C
      (.of_forall fun x => by simpa using hC x (Set.mem_univ x))
  have h1 : ‖h.toLp‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
  rw [← Lp.enorm_toLp h, enorm_eq_iff_norm_eq, h1]

end SmoothSection

end FurtherProofs.Orbifold
