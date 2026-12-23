/-
Operators over a four-orbifold whose limits at the ends are moved by a weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimits

/-!
# Weights move the operators

A weight moves the limits of the operators over a four-orbifold at all ends, and the operators move
along.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isMoving_operators`
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsMoving IsSplitting core)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- A weight changes the operator over the cylinder by a multiple of the identity. -/
theorem SliceDatum.line_sub_smul {N : SliceDatum J} (β : N.ZeroTerm) (c : ℝ) :
    N.line (.const ℝ (β - c • .id ℝ _)) =
      N.line (.const ℝ β) - c • N.bundle.cylinder.imaginaryForms.jetValue := by
  have h1 : BoundedContinuousFunction.const ℝ (β - c • .id ℝ _ : N.ZeroTerm) =
      .const ℝ β + (-c) • 1 := by
    ext1 t
    exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_smul c _).symm)
  rw [h1, line_add, valueTerm_smul, valueTerm_one]
  exact ContinuousLinearMap.ext fun K => (congrArg _ (neg_smul c _)).trans (sub_eq_add_neg _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {κ : Type*}

/-- Multiples of the values are cut and glued like the sections. -/
private theorem isSplitting_smul_jetValue {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
    {k : κ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {F' : MetricBundle (Φ k).frame.cylinder V}
    (hF' : ∀ c, F'.IsIdentification F' (InstantonKnot.translate (Φ k).Slice c))
    (hF : F'.IsIdentification F (Φ k).map) (c : ℝ) :
    IsSplitting atTop (h.pieces k V hF' hF) (fun _ => c • F.jetValue)
      ((c • F.jetValue).prodMap (c • F'.jetValue)) := fun δ hδ => .of_forall fun r => by
  set X := h.neck k r.2
  have h1 (K : F.jets) : (h.pieces k V hF' hF r).cutF (F.jetValue K) =
      F.jetValue.prodMap F'.jetValue ((h.pieces k V hF' hF r).cut K) :=
    Prod.ext (X.isSharedCutoff.jetValue_cutJets (h.isIdentification_neck_left k r.2 F) K).symm
      (X.swap.isSharedCutoff.jetValue_cutJets (h.isIdentification_neck_right k r.2 hF' hF) K).symm
  have h2 (K : F.jets × F'.jets) : F.jetValue ((h.pieces k V hF' hF r).glue K) =
      (h.pieces k V hF' hF r).glueF (F.jetValue.prodMap F'.jetValue K) :=
    (map_add F.jetValue _ _).trans (congrArg₂ (· + ·)
      (X.isSharedCutoff.symm.jetValue_cutJets (h.isIdentification_neck_left k r.2 F).symm K.1)
      (X.swap.isSharedCutoff.symm.jetValue_cutJets
        (h.isIdentification_neck_right k r.2 hF' hF).symm K.2))
  refine ⟨fun u => ?_, fun v => ?_⟩
  · refine (norm_eq_zero.2 (sub_eq_zero.2 ?_)).trans_le (mul_nonneg hδ.le (norm_nonneg u))
    exact ((map_smul _ c _).trans (congrArg (c • ·) (h1 u))).symm
  · refine (norm_eq_zero.2 (sub_eq_zero.2 ?_)).trans_le (mul_nonneg hδ.le (norm_nonneg v))
    exact (congrArg (c • ·) (h2 v)).trans (map_smul _ c _).symm

variable {F : QuaternionBundle T} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **A weight** moves the limits, and the operators move along. -/
theorem QuaternionBundle.Ends.isMoving_operators [Fintype κ] (W : F.Ends N ε) {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f)
    {β : ∀ k, (N k).ZeroTerm}
    (hβ : ∀ z k, ((N k).line (.const ℝ (β k - f z • .id ℝ _))).IsInvertible) :
    IsMoving (fun z => -f z • F.imaginaryForms.jetValue) fun z =>
      W.operators fun k => β k - f z • .id ℝ _ where
  continuous := hf.neg.smul continuous_const
  isOperatorClass z := W.isOperatorClass_operators (hβ z)
  add_mem {z L} hL z' := by
    have h1 : -f z' • F.imaginaryForms.jetValue - -f z • F.imaginaryForms.jetValue =
        (f z - f z') • F.imaginaryForms.jetValue := by module
    rw [h1]
    refine ⟨hL.1.mono fun a ha => ?_, fun k => ?_⟩
    · have h2 : (((f z - f z') • ContinuousLinearMap.id ℝ (Lp (ImaginaryForm 4) 2 T.volume)) ∘L
          F.imaginaryForms.jetValue) ∘L core W.pieces a ∈ approximable _ _ :=
        W.isEndSystem.comp_core_mem _ _ _ a
      rw [add_sub_right_comm, ContinuousLinearMap.add_comp]
      exact add_mem ha h2
    · have h2 := (hL.2 k).add (isSplitting_smul_jetValue W.isEndSystem _ _ (f z - f z'))
      have h3 : L.prodMap ((N k).line (.const ℝ (β k - f z • .id ℝ _))) +
          ((f z - f z') • F.imaginaryForms.jetValue).prodMap
            ((f z - f z') • (N k).bundle.cylinder.imaginaryForms.jetValue) =
          (L + (f z - f z') • F.imaginaryForms.jetValue).prodMap
            ((N k).line (.const ℝ (β k - f z' • .id ℝ _))) := by
        rw [SliceDatum.line_sub_smul, SliceDatum.line_sub_smul]
        refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
        change (N k).line (.const ℝ (β k)) v.2 -
          f z • (N k).bundle.cylinder.imaginaryForms.jetValue v.2 +
            (f z - f z') • (N k).bundle.cylinder.imaginaryForms.jetValue v.2 =
          (N k).line (.const ℝ (β k)) v.2 -
            f z' • (N k).bundle.cylinder.imaginaryForms.jetValue v.2
        module
      exact h3 ▸ h2

end FurtherProofs.Orbifold
