/-
Other frames of a Riemannian orbifold and of a bundle over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves

/-!
# Change of the chosen frames over orbifolds

The frames at the points of a Riemannian orbifold, and the identifications of the fibres of a bundle
with one space, are chosen without continuity.  So any other measurable choice is as good: it has
the same gauges.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.regauge`: another frame at each point.
* `FurtherProofs.Orbifold.MetricBundle.regauge`: another identification of each fibre.
* `FurtherProofs.Orbifold.QuaternionBundle.regauge`: the same by automorphisms.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_regauge`: the smooth sections are the same.
* `FurtherProofs.Orbifold.MetricBundle.deriv_regauge`: so are their derivatives.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

private theorem measurable_comp_proj {Z : Type*} [MeasurableSpace Z] {f : X → Z}
    (hf : Measurable[borel X] f) : Measurable[borel (Cover I X)] (f ∘ proj) := by
  borelize X (Cover I X)
  exact hf.comp continuous_proj.measurable

/-- The same Riemannian orbifold with the frames turned by the rotations `S`. -/
def MetricFrame.regauge (T : MetricFrame I X n) (S : X → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun x => S x i j) : MetricFrame I X n where
  cover := T.cover.regauge (S ∘ proj) (fun y => hS (proj y)) fun i j =>
    measurable_comp_proj (hm i j)
  carry := T.carry
  mem_source_carry := T.mem_source_carry
  mfderiv_gauge {m k y} i hy hk := by
    have h (k : T.cover.Index) (y : Cover I X) :
        ∑ a, (T.cover.turn k y * (S (proj y))ᵀ) i a • ∑ b, S (proj y) a b • T.cover.frame b y =
          T.cover.gauge k i y := by
      rw [← InstantonKnot.sum_mul_smul, Matrix.mul_assoc,
        InstantonKnot.transpose_mul_of_mem (hS _), mul_one]
      rfl
    refine (congrArg (mfderiv I I (move m) y) (h k y)).trans ((T.mfderiv_gauge i hy hk).trans ?_)
    exact (h (T.carry m k) (move m y)).symm
  turn_carry {m k y} h hk := by
    show T.cover.turn (T.carry m k) (move m y) * (S (proj (move m y)))ᵀ = _ * (S (proj y))ᵀ
    rw [T.turn_carry h hk, proj_move m h.1]

variable {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : X → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel X] fun x => S x i j)

theorem frameDeriv_regauge (i : Fin n) (f : X → V) (x : X) :
    (T.regauge S hS hm).frameDeriv i f x = ∑ j, S x i j • T.frameDeriv j f x := by
  have h := InstantonKnot.frameDeriv_regauge (T := T.cover) (S := S ∘ proj) (fun y => hS (proj y))
    (fun i j => measurable_comp_proj (hm i j)) i (f ∘ proj) (lift x)
  rwa [Function.comp_apply, proj_lift] at h

namespace MetricBundle

variable (F : MetricBundle T V) (U : X → V ≃ₗᵢ[ℝ] V)
  (hU : ∀ k p, @Measurable (Cover I X) V (borel _) (borel V) fun y =>
    F.cover.turn k y ((U (proj y)).symm p))

/-- The same bundle with other frames of the orbifold and other identifications of the fibres. -/
def regauge : MetricBundle (T.regauge S hS hm) V where
  cover := F.cover.regauge (fun y => hS (proj y)) (fun i j => measurable_comp_proj (hm i j))
    (U ∘ proj) hU
  turn_carry {m k y} h hk := by
    show (U (proj (move m y))).symm.trans (F.cover.turn (T.carry m k) (move m y)) =
      (U (proj y)).symm.trans (F.cover.turn k y)
    rw [F.turn_carry h hk, proj_move m h.1]
  form_carry {m k y} i h hk := by
    show ∑ j, S (proj (move m y)) i j • F.cover.form (T.carry m k) j (move m y) =
      ∑ j, S (proj y) i j • F.cover.form k j y
    rw [proj_move m h.1]
    exact Finset.sum_congr rfl fun j _ => by rw [F.form_carry j h hk]

/-- The smooth sections are the same. -/
theorem isSmooth_regauge {f : X → V} :
    (F.regauge hS hm U hU).IsSmooth (fun x => U x (f x)) ↔ F.IsSmooth f :=
  F.cover.isSmooth_regauge _ _ (U ∘ proj) hU

/-- The covariant derivatives are the same. -/
theorem deriv_regauge (i : Fin n) (f : X → V) (x : X) :
    (F.regauge hS hm U hU).deriv i (fun y => U y (f y)) x =
      U x (∑ j, S x i j • F.deriv j f x) := by
  have h := F.cover.deriv_regauge (S := S ∘ proj) (fun y => hS (proj y))
    (fun i j => measurable_comp_proj (hm i j)) (U ∘ proj) hU i (f ∘ proj) (lift x)
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h

end MetricBundle

/-- The same bundle of quaternion algebras with other frames of the orbifold and other
identifications of the fibres. -/
def QuaternionBundle.regauge (F : QuaternionBundle T) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((U (proj y)).symm p))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) : QuaternionBundle (T.regauge S hS hm) where
  toMetricBundle := F.toMetricBundle.regauge hS hm U hU
  turn_mul := (F.onCover.regauge (fun y => hS (proj y)) (fun i j => measurable_comp_proj (hm i j))
    (U ∘ proj) hU fun y => hmul (proj y)).turn_mul
  form_mul := (F.onCover.regauge (fun y => hS (proj y)) (fun i j => measurable_comp_proj (hm i j))
    (U ∘ proj) hU fun y => hmul (proj y)).form_mul

end FurtherProofs.Orbifold
