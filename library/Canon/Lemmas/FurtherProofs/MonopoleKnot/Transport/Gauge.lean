/-
Gauge transformations on four-manifolds with isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Basic

/-!
# Gauge transformations which correspond to each other

An isomorphism of spin-c structures carries gauge transforms of pairs to gauge transforms, and the
action of bounded gauge transformations on pairs of class `L²_1` to such an action.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.pullTurn`: the gauge transformation over the
  first manifold which corresponds to one over the second.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.carry_gauge`: gauge transforms of pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.apply_turnJets`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Transport.apply_turnLp`: the actions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Transport

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} (F : S'.Transport S)

/-- **Gauge transforms** correspond to each other. -/
theorem carry_gauge {g : M → ℂ} (hg : MDifferentiable I 𝓘(ℝ, ℂ) g) (u : M → PairSpace) :
    F.carry (gauge T g u) = gauge T' (fun x => g (F.map x)) (F.carry u) := by
  have h1 := F.isGlobalIso.gauge_eq hg fun y => F.rotation.pair y (stretchPair F.metric u y)
  rw [SpincBundle.gauge_regauge, ← stretchPair_gauge] at h1
  rw [funext (F.carry_apply u), funext (F.carry_apply (gauge T g u))]
  exact h1.symm

/-- Isomorphisms are complex linear on the spinors. -/
private theorem linear_turnPair (x : M') (z : ℂ) (p : PairSpace) :
    F.linear x (turnPair z p) = turnPair z (F.linear x p) := by
  refine (F.linear_apply (fun _ => turnPair z p) x).trans (.trans ?_
    (congrArg (turnPair z) (F.linear_apply (fun _ => p) x)).symm)
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  refine Eq.trans ?_ (phase_comm _ _ _)
  exact congrArg (MonopoleKnot.phase (F.phase x)) (mul_assoc _ _ _).symm

private theorem value_turnPair (x : M') (z : ℂ) (p : PairSpace) :
    F.value x (turnPair z p) = turnPair z (F.value x p) := by
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  refine Eq.trans ?_ (phase_comm _ _ _)
  exact congrArg (MonopoleKnot.phase (F.phase x)) (mul_assoc _ _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' M']

/-- The gauge transformation over the first manifold which corresponds to `g`. -/
def pullTurn (g : boundedGaugeGroup T) : boundedGaugeGroup T' :=
  ⟨fun x => g.1 (F.map x), g.2.1.comp (contMDiffOn_univ.1 (F.isGlobalIso.source_eq ▸
    F.isGlobalIso.contMDiffOn)), by
    have h0 : S.theory.IsField 0 := ⟨MetricBundle.isSmooth_zero, 0, fun _ => norm_zero.le⟩
    obtain ⟨C, hC⟩ := (F.isField_carry_iff.2 h0).2
    obtain ⟨D, hD⟩ := (F.isField_carry_iff.2 (isField_turn g h0)).2
    refine ⟨C + D, fun x => ?_⟩
    have h1 := congrFun (F.carry_gauge (g.2.1.mdifferentiable (by simp)) 0) x
    have h2 : gaugeForm T' (fun x => (g.1 (F.map x) : ℂ)) x =
        (F.carry 0 x).fst - (F.carry (turn g 0) x).fst :=
      (sub_sub_cancel (F.carry 0 x).fst _).symm.trans
        (congrArg (fun p : PairSpace => (F.carry 0 x).fst - p.fst) h1.symm)
    rw [h2]
    exact norm_sub_le_of_le ((WithLp.norm_fst_le _ _).trans (hC x))
      ((WithLp.norm_fst_le _ _).trans (hD x))⟩

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M']
  [BoundarylessManifold I' M'] in
theorem carry_turn (g : boundedGaugeGroup T) (u : M → PairSpace) :
    F.carry (turn g u) = turn (F.pullTurn g) (F.carry u) :=
  F.carry_gauge (g.2.1.mdifferentiable (by simp)) u

variable {F}

/-- **The actions on pairs of class `L²_1`** correspond to each other. -/
theorem apply_turnJets [T2Space M'] {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
    (ha : ∀ (J : S.pairs.jets) (w : M → PairSpace),
      S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
    (g : boundedGaugeGroup T) (J : S.pairs.jets) :
    a (turnJets S g J) = turnJets S' (F.pullTurn g) (a J) := by
  refine MetricBundle.jets_induction
    (P := fun J => a (turnJets S g J) = turnJets S' (F.pullTurn g) (a J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Subtype.ext (MetricBundle.IsJet.eq
      ((ha _ _).2 (isJet_turnJets g hJ)) ?_)) J
  simp only [linear_turnPair]
  exact isJet_turnJets (F.pullTurn g) ((ha J w).2 hJ)

/-- **The actions on square integrable values** correspond to each other. -/
theorem apply_turnLp [SigmaCompactSpace M']
    {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}
    (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x))) (g : boundedGaugeGroup T)
    (f : Lp PairSpace 2 T.volume) : b (turnLp g f) = turnLp (F.pullTurn g) (b f) := by
  refine Lp.ext ?_
  filter_upwards [hb (turnLp g f), hb f, coeFn_turnLp (F.pullTurn g) (b f),
    (F.ae_iff _).2 (coeFn_turnLp g f)] with x h1 h2 h3 h4
  rw [h1, h3, h2, h4]
  exact F.value_turnPair x _ _

end FurtherProofs.MonopoleKnot.SpincBundle.Transport
