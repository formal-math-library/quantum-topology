/-
Monopoles and zeros of the slice map with self-dual forms as parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.AddedForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalSlices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.BoundedZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Equation

/-!
# Zeros of the slice map with self-dual forms as parameters

Let self-dual forms with compact support be parameters of the Seiberg-Witten equations on a
four-manifold with cylindrical ends.  At a monopole with limits the zeros of the equation with gauge
fixing are bounded, and near monopoles are such zeros, up to gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasEnds.eventually_exists_universal`: near
  monopoles.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Module MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : W →ₗ[ℝ] M → PairSpace}
  (hη : ∀ w, S.IsForm (η w)) {w : W} {Φ : Type*} {f : Λ → Φ} {l : Λ} {u : M → PairSpace}

/-- The equation for another form at a monopole. -/
private theorem hasCompactSupport_equation (hz : (P.universal b η f).equation ((w, l), u) = 0)
    (w' : W) :
    HasCompactSupport (((P.addForm hb (hη (w + w'))).problem fun l _ => f l).equation (l, u)) := by
  have h1 : ((P.addForm hb (hη (w + w'))).problem fun l _ => f l).equation (l, u) =
      fun x => b l • η w' x := by
    funext x
    have h2 : S.theory.equation (P.metric l) u x + (P.term l u x + b l • η w x) = 0 := congrFun hz x
    refine (congrFun (universal_equation hb (hη (w + w')) l u) x).symm.trans ?_
    show S.theory.equation (P.metric l) u x + (P.term l u x + b l • η (w + w') x) = b l • η w' x
    rw [map_add, Pi.add_apply, smul_add, ← add_assoc (P.term l u x), ← add_assoc, h2, zero_add]
  rw [h1]
  exact (hη w').hasCompactSupport.smul_left (f := fun _ => b l)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {κ : Type*} [Finite κ] {e : κ → S.End} {τ : M → ℝ}
include hb hη

/-- Zeros of the slice map are bounded. -/
private theorem HasEnds.exists_isSecondJet_universal (hP : P.HasEnds e)
    (he : IsEndSystem τ fun k => (e k).toMetricEnd) {x : ∀ k, MonopoleFloer.Field (e k).datum.Slice}
    (hx : ∀ k, IsSmoothField (x k)) (hu : IsAsymptotic e u x)
    (hz : (P.universal b η f).equation ((w, l), u) = 0)
    {Ψ : (W × Λ) × S.pairs.secondJets → S.targets.jets × Φ}
    (hΨ : (P.universal b η f).IsSecondSliceMap S.targets ((w, l), u) Ψ) (hΨc : ContDiff ℝ ∞ Ψ)
    {y : W × Λ} {J : S.pairs.secondJets} (h0 : Ψ (y, J) = 0) :
    ∃ a, S.pairs.IsSecondJet J.1 a ∧ S.pairs.IsBounded a :=
  ((hP.addForm hb he (hη (w + y.1))).isAdapted.exists_isSecondJet_isBounded he hx hu
    (hasCompactSupport_equation hb hη hz y.1)
    (isSecondEquation_of_universal hb hΨ hΨc (hη (w + y.1))) (l := y.2)
    (congrArg Prod.fst h0)).imp fun _ h => ⟨h.1, h.2.1⟩

/-- **Monopoles near a given one** are sums with bounded small zeros of the slice map, up to gauge
transformations. -/
theorem HasEnds.eventually_exists_universal (hP : P.HasEnds e) (hE : finrank ℝ E = 4)
    (he : IsEndSystem τ fun k => (e k).toMetricEnd) (hf : ContDiff ℝ ∞ f)
    {x : ∀ k, MonopoleFloer.Field (e k).datum.Slice} (hx : ∀ k, IsSmoothField (x k))
    {v a : M → PairSpace} {y : (W × Λ) × S.pairs.secondJets} (ha : S.pairs.IsSecondJet y.2.1 a)
    (hva : IsAsymptotic e (v + a) x) (hu : P.IsCentre (v + a))
    (hz : (P.universal b η f).equation (y.1, v + a) = 0) {C : ℝ≥0}
    (hC : HasPhaseGap T (fun x => ((v + a) x).snd) C)
    (hb' : S.plus.forms.IsBounded (S.plus.gradient fun x => ((v + a) x).snd))
    {Ψ : (W × Λ) × S.pairs.secondJets → S.targets.jets × Φ}
    (hΨ : (P.universal b η f).IsSecondSliceMap S.targets (y.1, v + a) Ψ) (hΨc : ContDiff ℝ ∞ Ψ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y' in 𝓝 y, ∀ a', S.pairs.IsSecondJet y'.2.1 a' →
      (P.universal b η f).IsSolution (y'.1, v + a') → ∃ J : S.pairs.secondJets, ‖J‖ < ε ∧
        Ψ (y'.1 - y.1, J) = 0 ∧ ∃ w, S.pairs.IsSecondJet J.1 w ∧ S.pairs.IsBounded w ∧
          IsGaugeEquivalent T (v + a') (v + a + w) :=
  have hG : MetricFrame.IsSmoothFamily (P.universal b η f).metric :=
    P.isSmoothFamily_metric.comp (φ := Prod.snd) contDiff_snd
  (eventually_exists_isGaugeEquivalent (P := P.universal b η f) hE he hG P.isCompact_core
    (fun l _ hx => P.metric_eq_one l.2 hx) (isGaugeInvariant_universal hb hη hf) ha hu.isBounded hC
    hb' hΨ hε).mono fun _ h1 a' ha' hs => (h1 a' ha' hs).imp fun _ h2 =>
      ⟨h2.1, h2.2.1, h2.2.2.elim fun w h3 =>
        (hP.exists_isSecondJet_universal hb hη he hx hva hz hΨ hΨc h2.2.1).elim fun _ h4 =>
          ⟨w, h3.1, (h4.1.fst.section_eq h3.1.fst) ▸ h4.2, h3.2⟩⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
