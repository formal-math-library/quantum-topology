/-
Bundles of quaternion algebras over orbifolds which are made of functions and forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebraMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values

/-!
# Quaternions made of functions and forms over orbifolds

Over an oriented Riemannian orbifold of dimension three a function and a one-form are the real part
and the imaginary part of a section of a bundle of quaternion algebras.  In dimension four this
holds for a function and a self-dual two-form.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.formAlgebra`: functions and one-forms.
* `FurtherProofs.Orbifold.MetricFrame.selfDualAlgebra`: functions and self-dual two-forms.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.agreesAlong_cylinder`: on a cylinder both are the same.
* `FurtherProofs.Orbifold.MetricFrame.IsPositive.isCovered_polarTurn`: maps which keep the
  orientation act on the quaternions.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (polarTurn polarTurn_eq_refl polarTurn_mul)
open Quaternion (linearIsometryEquivTuple)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

namespace MetricFrame

/-- **Functions and one-forms as quaternions.** -/
def formAlgebra (T : MetricFrame I X 3) : QuaternionBundle T where
  cover := T.cover.formAlgebra.toMetricBundle
  turn_carry h hk := LinearIsometryEquiv.ext fun p => by
    rw [T.cover.formAlgebra_turn, T.cover.formAlgebra_turn, T.turn_carry h hk]
  form_carry i h hk := congrArg
    ((InstantonKnot.consForm 3 ℝ).trans linearIsometryEquivTuple.symm).toLinearEquiv.conj
      (((MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms).form_carry i h hk)
  turn_mul := T.cover.formAlgebra.turn_mul
  form_mul := T.cover.formAlgebra.form_mul

/-- **Functions and self-dual two-forms as quaternions.** -/
def selfDualAlgebra (T : MetricFrame I X 4) : QuaternionBundle T where
  cover := T.cover.selfDualAlgebra.toMetricBundle
  turn_carry h hk := LinearIsometryEquiv.ext fun p => by
    rw [T.cover.selfDualAlgebra_turn, T.cover.selfDualAlgebra_turn, T.turn_carry h hk]
  form_carry i h hk := congrArg linearIsometryEquivTuple.symm.toLinearEquiv.conj
    ((MetricBundle.trivial T ℝ).values.form_carry i h hk)
  turn_mul := T.cover.selfDualAlgebra.turn_mul
  form_mul := T.cover.selfDualAlgebra.form_mul

/-- In a gauge the form is turned by the frame. -/
theorem turn_formAlgebra (T : MetricFrame I X 3) (k : T.cover.Index) (y : Cover I X) (p : ℍ[ℝ]) :
    T.formAlgebra.cover.turn k y p =
      let R := T.cover.turn k y
      ⟨p.re, R 0 0 * p.imI + R 0 1 * p.imJ + R 0 2 * p.imK,
        R 1 0 * p.imI + R 1 1 * p.imJ + R 1 2 * p.imK,
        R 2 0 * p.imI + R 2 1 * p.imJ + R 2 2 * p.imK⟩ :=
  (T.cover.formAlgebra_turn k y p).trans
    (InstantonKnot.quaternionTurn_cylinderTurn (T.cover.turn_mem k y) p)

/-- **On a cylinder both bundles are the same.** -/
theorem agreesAlong_cylinder (T : MetricFrame I X 3) :
    T.formAlgebra.cylinder.AgreesAlong T.cylinder.selfDualAlgebra.toMetricBundle
      (.refl (ℝ × X)) where
  isPositive := (MetricBundle.AgreesAlong.refl T.formAlgebra.cylinder.toMetricBundle).isPositive
  isCovered x _ := ⟨_, fun _ => .refl ℝ ℍ[ℝ], isLift_refl x, fun k l y _ hk hl => by
    have h1 (k : T.cover.Index) (y : ℝ × Cover I X) : T.cylinder.selfDualAlgebra.cover.turn k y =
        T.formAlgebra.cylinder.cover.turn k y := by
      refine LinearIsometryEquiv.ext fun p => ?_
      refine (T.cylinder.cover.selfDualAlgebra_turn k y p).trans ?_
      exact (T.cover.formAlgebra_turn k y.2 p).symm
    refine (T.formAlgebra.cylinder.cover.contMDiffAt_change hk hl).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    exact congrArg (fun u : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => u ((T.formAlgebra.cylinder.cover.turn l z).symm p))
      (h1 k z), fun _ _ => rfl⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T : MetricFrame I X 4}
  {T' : MetricFrame I' X' 4} {j : OpenPartialHomeomorph X' X}

/-- **The quaternions are natural** for maps which keep the orientation: the derivatives of lifts
act on them. -/
theorem IsPositive.isCovered_polarTurn [I'.Boundaryless] (h : T'.IsPositive T j)
    {B : X' → Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift j x e ∧
      T'.cover.derivMatrix T.cover e (lift x) = B x) :
    T'.selfDualAlgebra.IsCovered T.selfDualAlgebra.toMetricBundle j fun x => polarTurn (B x) := by
  intro x hx
  obtain ⟨e, he, hex⟩ := hB x hx
  refine ⟨e, fun y => polarTurn (T'.cover.derivMatrix T.cover e y), he,
    InstantonKnot.isCovered_selfDualAlgebra he.contMDiffOn he.contMDiffOn_symm
      fun y hy => h.det_pos he hy, fun {y} hy hy' => congrArg polarTurn ?_⟩
  rcases hy' with rfl | hy'
  · rw [proj_lift, hex]
  · obtain ⟨d, hd, hdy⟩ := hB (proj y) (he.proj_mem_source hy)
    rw [← hdy]
    exact he.derivMatrix_eq T' T hy hy' hd

/-- Where the derivative is symmetric and positive in the frames, the isomorphism may be taken to be
the identity. -/
theorem IsPositive.exists_isCovered_selfDualAlgebra [I'.Boundaryless] (h : T'.IsPositive T j) :
    ∃ U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      T'.selfDualAlgebra.IsCovered T.selfDualAlgebra.toMetricBundle j U ∧
      ∀ x ∈ j.source, ∀ e, OrbifoldSpace.IsLift j x e →
        (T'.cover.derivMatrix T.cover e (lift x)).PosDef → U x = .refl ℝ ℍ[ℝ] := by
  have h1 (x : X') : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, x ∈ j.source →
      (∃ e, OrbifoldSpace.IsLift j x e ∧ T'.cover.derivMatrix T.cover e (lift x) = B) ∧
        ∀ d, OrbifoldSpace.IsLift j x d → (T'.cover.derivMatrix T.cover d (lift x)).PosDef →
          B.PosDef := by
    by_cases hx : x ∈ j.source
    · by_cases h2 : ∃ d, OrbifoldSpace.IsLift j x d ∧
        (T'.cover.derivMatrix T.cover d (lift x)).PosDef
      · obtain ⟨d, hd, hd'⟩ := h2
        exact ⟨_, fun _ => ⟨⟨d, hd, rfl⟩, fun _ _ _ => hd'⟩⟩
      · obtain ⟨d, hd, -⟩ := h x hx
        exact ⟨_, fun _ => ⟨⟨d, hd, rfl⟩, fun d' hd' h3 => (h2 ⟨d', hd', h3⟩).elim⟩⟩
    · exact ⟨1, fun h2 => absurd h2 hx⟩
  choose B hB using h1
  exact ⟨_, fun x => polarTurn_mul (B x), h.isCovered_polarTurn fun x hx => (hB x hx).1,
    fun x hx d hd h2 => polarTurn_eq_refl ((hB x hx).2 d hd h2)⟩

/-- Where frames are carried to frames, the quaternions agree. -/
theorem IsIdentification.selfDualAlgebra [I'.Boundaryless] (h : T'.IsIdentification T j) :
    T'.selfDualAlgebra.AgreesAlong T.selfDualAlgebra.toMetricBundle j where
  isPositive := h.isPositive
  isCovered := by
    obtain ⟨U, -, hU, h1⟩ := h.isPositive.exists_isCovered_selfDualAlgebra
    refine hU.congr fun x hx => ?_
    obtain ⟨e, he⟩ := h x hx
    refine (h1 x hx e he.toIsLift ?_).symm
    have h2 : T'.cover.derivMatrix T.cover e (lift x) = 1 :=
      T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e _ i).symm.trans
          ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans
            (by simp [Matrix.one_apply]))
    rw [h2]
    exact .one

end MetricFrame

end FurtherProofs.Orbifold
