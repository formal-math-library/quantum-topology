/-
Solutions of the equation of anti-self-duality over a cylinder near a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Solutions near a connection over a cylinder

Let `A` be a connection over the cylinder of a closed three-manifold.  The connection `A + a` has
the same perturbed self-dual curvature as `A`, and `a` satisfies the gauge fixing condition, if `a`
solves an elliptic equation with a quadratic term.  So such forms are small if they are small
in `L⁴`.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.IsNearSolution S A a`: the equation.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsNearSolution.comp_translate`: translations in time.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_norm_le_of_isNearSolution`: forms which are small
  in `L⁴`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket norm_formBracket_le)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A a : ℝ × N → FormSpace}

/-- **The equation near the connection `A`** over the cylinder: the connection `A + a` has the same
perturbed self-dual curvature as `A`, and `a` satisfies the gauge fixing condition. -/
structure SliceTerm.IsNearSolution (S : SliceTerm F) (A a : ℝ × N → FormSpace) : Prop where
  isConnection : F.cylinder.IsConnection a
  equation (p : ℝ × N) : F.cylinder.deformation A a p + (1 / 2 : ℝ) • formBracket (a p) (a p) +
    headForm 3 ℍ[ℝ] (S.toFun (timeSlice (A + a) p.1) p.2 - S.toFun (timeSlice A p.1) p.2) = 0

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- Translations in time carry connections to connections. -/
private theorem QuaternionBundle.IsConnection.comp_translate (hA : F.cylinder.IsConnection A)
    (c : ℝ) : F.cylinder.IsConnection (A ∘ translate N c) :=
  ⟨MetricBundle.isSmooth_iff.2 fun p => ((F.toMetricBundle.isIdentification_translate c).forms
    |>.isSmoothAt_comp_iff (mem_univ p)).2 (hA.1.isSmoothAt _), fun _ => hA.2 _⟩

namespace SliceTerm.IsNearSolution

variable (h : S.IsNearSolution A a)
include h

/-- The equation in terms of the symbol. -/
theorem sum_deriv_eq (p : ℝ × N) :
    ∑ k, valueSymbol ℍ[ℝ] k (F.cylinder.forms.deriv k a p) = -(formBracket (A p) (a p) +
      (1 / 2 : ℝ) • formBracket (a p) (a p) +
        headForm 3 ℍ[ℝ] (S.toFun (timeSlice (A + a) p.1) p.2 - S.toFun (timeSlice A p.1) p.2)) := by
  have h1 := h.equation p
  rw [QuaternionBundle.deformation_eq, add_assoc, add_assoc] at h1
  rw [add_assoc]
  exact eq_neg_of_add_eq_zero_left h1

variable [I.Boundaryless] (hA : F.cylinder.IsConnection A)
include hA

/-- The inequality which follows from the equation. -/
theorem norm_sum_deriv_le (p : ℝ × N) :
    ‖∑ k, valueSymbol ℍ[ℝ] k (F.cylinder.forms.deriv k a p)‖ ≤
      32 * (‖A p‖ * ‖a p‖) + 16 * ‖a p‖ ^ 2 + 2 * S.bound := by
  have h1 (B : ℝ × N → FormSpace) (hB : F.cylinder.IsConnection B) :
      ‖S.toFun (timeSlice B p.1) p.2‖ ≤ S.bound :=
    enorm_le_coe.1 (S.enorm_le p.2 (hB.isConnectionPath_timeSlice.isConnection p.1))
  rw [h.sum_deriv_eq, norm_neg]
  refine norm_add_le_of_le (norm_add_le_of_le (norm_formBracket_le _ _) ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_formBracket_le (a p) (a p)]
  · rw [norm_headForm, two_mul]
    exact norm_sub_le_of_le (h1 _ (hA.add h.isConnection)) (h1 _ hA)

omit hA [I.Boundaryless] in
/-- Translations in time carry solutions to solutions. -/
theorem comp_translate (c : ℝ) :
    S.IsNearSolution (A ∘ translate N c) (a ∘ translate N c) := by
  have hj := (F.toMetricBundle.isIdentification_translate c).forms
  refine ⟨h.isConnection.comp_translate c, fun p => ?_⟩
  have h1 (i : Fin 4) := hj.deriv_comp (mem_univ p) (h.isConnection.1.isDiffAt _) i
  have h2 : F.cylinder.deformation (A ∘ translate N c) (a ∘ translate N c) p =
      F.cylinder.deformation A a (translate N c p) := by
    rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ (h1 i))
  rw [h2]
  exact h.equation (translate N c p)

end SliceTerm.IsNearSolution

/-- **Solutions which are small in `L⁴` are small.** -/
theorem SliceTerm.exists_norm_le_of_isNearSolution [I.Boundaryless] [T2Space N] [CompactSpace N]
    (S : SliceTerm F) (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ A a, F.cylinder.IsConnection A → (∀ p, ‖A p‖ ≤ K) →
      S.IsNearSolution A a → eLpNorm a 4 T.cylinder.volume ≤ ε → ∀ p, ‖a p‖ ≤ δ := by
  set B : ℝ := 32 * K + 16 + 2 * S.bound
  obtain ⟨ε, hε, h⟩ := F.cylinder.isParallelSymbol_valueSymbol.exists_norm_le_of_eLpNorm_le
    isDiracSymbol_valueSymbol (K := {(0 : ℝ)} ×ˢ (univ : Set N))
    (O := Ioo (-1 : ℝ) 1 ×ˢ univ) (isCompact_singleton.prod isCompact_univ)
    (isOpen_Ioo.prod isOpen_univ) (prod_mono (by simp) Subset.rfl) (B := B) (by positivity) hδ
  refine ⟨ε, hε, fun A a hA hK ha haε p => ?_⟩
  have h1 := ha.comp_translate p.1
  have h2 := h (a ∘ translate N p.1) (fun x _ => h1.isConnection.1.isSmoothAt x) (fun x _ => ?_) ?_
    (0, p.2) ⟨rfl, mem_univ _⟩
  · simpa [translate] using h2
  · have h3 := h1.norm_sum_deriv_le (hA.comp_translate p.1) x
    have h4 : ‖(A ∘ translate N p.1) x‖ ≤ K := hK _
    set r := ‖(a ∘ translate N p.1) x‖
    have hr : 0 ≤ r := norm_nonneg _
    have h5 := mul_le_mul_of_nonneg_right h4 hr
    refine h3.trans ?_
    have hK0 := K.coe_nonneg
    have hS0 := S.bound.coe_nonneg
    simp only [B]
    nlinarith [mul_nonneg hK0 hr, mul_nonneg hS0 hr, mul_nonneg hK0 (sq_nonneg r),
      mul_nonneg hS0 (sq_nonneg r)]
  · refine le_trans ?_ haε
    have h3 := (T.isIdentification_translate p.1).eLpNorm_indicator_comp (p := 4)
      ha.isConnection.1.stronglyMeasurable.aestronglyMeasurable
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
    simpa [translate] using h3

end FurtherProofs.InstantonKnot
