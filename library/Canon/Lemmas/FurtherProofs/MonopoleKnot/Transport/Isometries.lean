/-
Measurable fields of isometries act on square integrable functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fields of isometries

A measurable field of isometries of a finite-dimensional space acts on square integrable functions.

## Main result

* `FurtherProofs.InstantonKnot.exists_lpEquiv_of_isometry`: the action.
-/

open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [MeasurableSpace X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {U : X → V ≃ₗᵢ[ℝ] V}

/-- A field of isometries is measurable if its values on each vector are. -/
private theorem stronglyMeasurable_coe (h : ∀ p, StronglyMeasurable fun x => U x p) :
    StronglyMeasurable fun x => (U x : V →L[ℝ] V) := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : (fun x => (U x : V →L[ℝ] V)) =
      fun x => ∑ j, (innerSL ℝ (b j)).smulRight (U x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun p => ?_
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp [b.repr_apply_apply]
  rw [h1]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ V V
    (innerSL ℝ (b j))).continuous.comp_stronglyMeasurable (h _)

/-- The inverses of a measurable field of isometries. -/
private theorem stronglyMeasurable_symm (h : ∀ p, StronglyMeasurable fun x => U x p) (p : V) :
    StronglyMeasurable fun x => (U x).symm p := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : (fun x => (U x).symm p) = fun x => ∑ j, ⟪U x (b j), p⟫ • b j := funext fun x => by
    conv_lhs => rw [← b.sum_repr ((U x).symm p)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [b.repr_apply_apply, ← (U x).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [h1]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    ((h (b j)).inner stronglyMeasurable_const).smul_const _

/-- **The action of a measurable field of isometries** on square integrable functions. -/
theorem exists_lpEquiv_of_isometry (μ : Measure X) (h : ∀ p, StronglyMeasurable fun x => U x p) :
    ∃ Φ : Lp V 2 μ ≃L[ℝ] Lp V 2 μ, ∀ f, Φ f =ᵐ[μ] fun x => U x (f x) := by
  have hn (e : V ≃ₗᵢ[ℝ] V) : ‖(e : V →L[ℝ] V)‖ ≤ (1 : ℝ≥0) :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
      (e.norm_map p).trans_le (one_mul _).ge
  have hle : μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) • μ := by rw [ENNReal.coe_one, one_smul]
  obtain ⟨p, -, hp⟩ := PropertyP.exists_lpMap hle le_rfl
    (stronglyMeasurable_coe h).aestronglyMeasurable fun x => hn (U x)
  obtain ⟨q, -, hq⟩ := PropertyP.exists_lpMap hle le_rfl
    (stronglyMeasurable_coe (U := fun x => (U x).symm)
      (stronglyMeasurable_symm h)).aestronglyMeasurable fun x => hn (U x).symm
  refine ⟨.equivOfInverse p q (fun f => Lp.ext ?_) fun f => Lp.ext ?_, hp⟩
  · filter_upwards [hq (p f), hp f] with x h1 h2
    rw [h1, h2]
    exact (U x).symm_apply_apply (f x)
  · filter_upwards [hp (q f), hq f] with x h1 h2
    rw [h1, h2]
    exact (U x).apply_symm_apply (f x)

end FurtherProofs.InstantonKnot
