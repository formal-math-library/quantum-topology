/-
The perturbed equation on the left half of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class

/-!
# The perturbed equation on the left half

If the perturbations on a manifold with a long neck and on the manifold on the left agree on the left
half, then so do the equations and the linearised equations, for connections and forms which agree
before some time.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfTerm`: the perturbation on the left half.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfTerm.equation_eq`: the equation.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfTerm.deriv_eq`: the derivative of the perturbation.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T : MetricFrame I M 4}
  {T' : MetricFrame I' L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {A a : M → FormSpace} {A' a' : L → FormSpace} {x : L}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ}
  {r t : ℝ} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]

namespace LongNeck

/-- On the left half the perturbation `P` is `P'`. -/
structure IsHalfTerm (X : LongNeck T' s T'' s' T r) (P : Perturbation F) (P' : Perturbation F') :
    Prop where
  isIdentification : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left
  toFun_eq ⦃A : M → FormSpace⦄ ⦃A' : L → FormSpace⦄ ⦃x : L⦄ : F.IsConnection A →
    F'.IsConnection A' → s x < 2 * r → (∀ y, max 0 (s y) = max 0 (s x) → A (X.left y) = A' y) →
      P.toFun A (X.left x) = P'.toFun A' x

variable {X : LongNeck T' s T'' s' T r} {P : Perturbation F} {P' : Perturbation F'}

/-- The perturbations of the problems on a long neck and on its left half. -/
theorem IsHalfProblem.isHalfTerm {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {c : Λ → (M → FormSpace) → Φ}
    {c' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ) :
    X.IsHalfTerm P P' where
  isIdentification := h.isIdentification
  toFun_eq A A' x hA hA' hx hAA' := by
    have h1 : (P.family Λ).term 0 A (X.left x) = (P'.family Λ').term (π 0) A' x :=
      h.term_eq 0 hA hA' hx hAA'
    rwa [P.family_term, P'.family_term] at h1

namespace IsHalfTerm

theorem isIdentification_imaginaryForms (h : X.IsHalfTerm P P') :
    F'.imaginaryForms.IsIdentification F.imaginaryForms X.left :=
  h.isIdentification.forms.restrict _ _

variable (h : X.IsHalfTerm P P') (hA : F.IsConnection A) (hA' : F'.IsConnection A') (ht : 0 < t)
  (htr : t ≤ 2 * r) (hAA' : ∀ y, s y < t → A (X.left y) = A' y)
include h hA hA' ht htr hAA'

/-- **The perturbations** of connections which agree before the time `t`. -/
theorem toFun_eq_of_lt (hx : s x < t) : P.toFun A (X.left x) = P'.toFun A' x :=
  h.toFun_eq hA hA' (hx.trans_le htr) fun y hy => hAA' y
    ((le_max_right 0 (s y)).trans_lt (hy.trans_lt (max_lt ht hx)))

/-- **The equations** of connections which agree before the time `t`. -/
theorem equation_eq [BoundarylessManifold I M] [BoundarylessManifold I' L] (hx : s x < t) :
    P.equation A (X.left x) = P'.equation A' x := by
  have hxj : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans_le htr
  have h1 := QuaternionBundle.equation_comp (G := 1) (G' := 1) h.isIdentification (fun _ _ => rfl)
    hxj (hA.1.isSmoothAt _) (A' := A') (by
      filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds
        hx] with y hy using hAA' y hy)
  rw [QuaternionBundle.equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt _),
    QuaternionBundle.equation_of_eq_one (fun _ => rfl) (hA'.1.isSmoothAt _)] at h1
  exact congrArg₂ (· + ·) h1.symm (h.toFun_eq_of_lt hA hA' ht htr hAA' hx)

/-- **The derivatives of the perturbations** in the direction of forms which agree before the
time `t`. -/
theorem deriv_eq [BoundarylessManifold I M] [BoundarylessManifold I' L] [T2Space L]
    [SigmaCompactSpace L] (ha : F.IsConnection a)
    (ha' : F'.IsConnection a') (h2 : eLpNorm a 2 T.volume ≠ ⊤) (h2' : eLpNorm a' 2 T'.volume ≠ ⊤)
    (haa' : ∀ y, s y < t → a (X.left y) = a' y) (hx : s x < t) :
    P.deriv A a (X.left x) = P'.deriv A' a' x := by
  have hj {y : L} (hy : s y < t) : y ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hy.trans_le htr
  refine MetricBundle.eqOn_of_ae_eq (F := F'.values) (f := P.deriv A a ∘ X.left)
    (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const) (fun y hy => ?_)
    (fun y _ => (P'.isSmooth_deriv hA' ha').isSmoothAt y) ?_ hx
  · exact (h.isIdentification.values.isSmoothAt_comp_iff (hj hy)).2
      ((P.isSmooth_deriv hA ha).isSmoothAt _)
  · filter_upwards [h.isIdentification.toIsIdentification.ae_comp
      (Perturbation.ae_majorant_ne_top (P := P) ha.1 h2),
      Perturbation.ae_majorant_ne_top (P := P') ha'.1 h2'] with y h3 h4 hy
    refine (Perturbation.hasDerivAt_toFun hA ha _ (h3 (hj hy))).unique
      ((Perturbation.hasDerivAt_toFun hA' ha' _ h4).congr_of_eventuallyEq (.of_forall fun u => ?_))
    refine h.toFun_eq_of_lt (hA.add (ha.const_smul u)) (hA'.add (ha'.const_smul u)) ht htr
      (fun z hz => ?_) hy
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hAA' z hz, haa' z hz]

end IsHalfTerm

end LongNeck

end FurtherProofs.InstantonKnot
