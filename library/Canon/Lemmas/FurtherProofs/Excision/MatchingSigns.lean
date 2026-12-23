/-
The signs of the two framings of a critical connection which stand for one orientation.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SourceOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MatchingSigns

/-!
# Signs of matching framings over a bifold

A critical connection over a closed bifold is oriented by framings of the operator which ends in the
complex linear part of the linearised equation, or of the operator with the end `∂̄ + ∂̄*`.  If two
such framings match, then they have the same coherent sign after each small weight.

## Main results

* `FarTopology.Excision.TwistedFloerData.eventually_realises_dolbeaultEndOperator`: the operator
  with the end `∂̄ + ∂̄*` over the cylinder.
* `FarTopology.Excision.TwistedFloerData.Matches.eventually_exists_hasWeightedSign`: **the common
  sign.**
-/

open scoped BoundedContinuousFunction Manifold Quaternion Topology
open Filter InstantonWeb Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsPathOperator switchTime)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision

section Slice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {w : Set N.Space}
  {π : Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}
  {S : SliceTerm N.quaternions}
  (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
  {α : FrameOneForm N.atlas} (hα : N.bundle.IsConnection α) {A : {B // S.IsCritical B}}
  (h : BifoldSlice.read α = A.1)
include hα h

/-- The operators with two switches of a critical connection over the orbifold. -/
private theorem isPathOperator_of_read (p q : EReal) :
    IsPathOperator (-N.quaternions.hessian N.quaternions.isConnection_zero.1)
      (fun t => (BifoldSlice.isSmooth_unitForm ξ S).splitTerm A
        ((BifoldSlice.isSmooth_unitForm ξ S).dolbeaultHessian A.2.1.1) (t + p) (t + q))
      (BifoldSlice.slowOperators ξ hS).path (splitOperator ξ π L α p q) := by
  obtain ⟨_, hc⟩ := A
  subst h
  exact isPathOperator_splitOperator ξ hS hα hc p q

variable {β : (N.datum S).ZeroTerm}
  (hβ : ∀ u : SmoothSection (N.datum S).bundle.imaginaryPairs, β u =
    (((N.datum S).bundle.hessian A.2.1.1 u -
      (N.datum S).bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection (N.datum S).bundle.imaginaryPairs) :
      UniformSpace.Completion (SmoothSection (N.datum S).bundle.imaginaryPairs)))
  {c₀ : ℝ →ᵇ (N.datum S).ZeroTerm} (hc₀ : ∀ t, c₀ t =
    (1 - switchTime t) • (N.datum S).term.limitTerm A.2.1 +
      switchTime t • (BifoldSlice.unitForm ξ S).dolbeaultPart β)
include hβ hc₀

/-- The operator with the end `∂̄ + ∂̄*` over the cylinder. -/
private theorem eventually_realises_dolbeaultEndOperator : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε,
    ((BifoldSlice.slowOperators ξ hS).fasterSpaces hε).Realises (dolbeaultEndOperator ξ π L α)
      ((N.datum S).pairLine (c₀ - .const ℝ (ε • .id ℝ _))) := by
  rw [← splitOperator_neg_one]
  exact (BifoldSlice.slowOperators ξ hS).eventually_realises_dolbeaultPart
    (isPathOperator_of_read ξ hS hα h) hβ hc₀

/-- Framings which match have the same coherent sign. -/
private theorem eventually_exists_hasWeightedSign (hr : S.IsRegular)
    {b f c : Border (PairPaths N.atlas) (PairPaths N.atlas)}
    (hb : b.IsFraming (endOperator ξ π L α) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas))
    (hf : f.IsFraming (dolbeaultEndOperator ξ π L α) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas))
    (hc : c.IsComplexFraming (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections N.bundle) (orientingSections N.bundle)
      (pointEvaluations N.atlas))
    (hs : SplitsWithSign (splitOperator ξ π L α) translate (orientingSections N.bundle)
      (pointEvaluations N.atlas) (-1) f c b 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {𝓛 : Type} {γ : 𝓛 → (N.datum S).ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction (N.datum S).bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 (N.datum S).frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns (BifoldSlice.unitForm ξ S) γ 𝒞 σ →
      ∀ {x y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 → γ x = (N.datum S).term.limitTerm A.2.1 - ε • .id ℝ _ →
        γ y = (BifoldSlice.unitForm ξ S).complexPart
          ((N.datum S).term.limitTerm A.2.1) - ε • .id ℝ _ →
        γ z = (BifoldSlice.unitForm ξ S).dolbeaultPart β - ε • .id ℝ _ → ∃ s,
          (BifoldSlice.slowOperators ξ hS).HasWeightedSign hε
            ((BifoldSlice.unitForm ξ S).switch ((N.datum S).term.limitTerm A.2.1)) (σ x y) b s ∧
          (BifoldSlice.slowOperators ξ hS).HasWeightedSign hε c₀ (σ x z) f s := by
  rw [← splitOperator_top] at hb
  rw [← splitOperator_neg_one] at hf
  rw [← splitOperator_bot] at hc
  exact (BifoldSlice.slowOperators ξ hS).eventually_exists_hasWeightedSign
    (isPathOperator_of_read ξ hS hα h) hβ hc₀ hr hb hf hc hs

end Slice

namespace TwistedFloerData

variable {X : TwistedLink} [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}
  {a : TwistedFloerData X φ}
  {hA : ∀ i, Convex ℝ (a.atlas.domain i)} {c : MarkedConnection a.atlas univ X.curve}
  {S : SliceTerm (a.bundleSlice hA c).quaternions} {p : a.OrientedPoint}
  {f : Border (PairPaths a.atlas) (PairPaths a.atlas)}

variable (hS : IsTerm S) {A : {B // S.IsCritical B}}
  (hp : p.point = ofCritical (a := a.webData) hS A) {β : ((a.bundleSlice hA c).datum S).ZeroTerm}
  (hβ : ∀ u : SmoothSection ((a.bundleSlice hA c).datum S).bundle.imaginaryPairs, β u =
    ((((a.bundleSlice hA c).datum S).bundle.hessian A.2.1.1 u -
      ((a.bundleSlice hA c).datum S).bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection ((a.bundleSlice hA c).datum S).bundle.imaginaryPairs) :
      UniformSpace.Completion
        (SmoothSection ((a.bundleSlice hA c).datum S).bundle.imaginaryPairs)))
  {c₀ : ℝ →ᵇ ((a.bundleSlice hA c).datum S).ZeroTerm} (hc₀ : ∀ t, c₀ t =
    (1 - switchTime t) • ((a.bundleSlice hA c).datum S).term.limitTerm A.2.1 +
      switchTime t • (BifoldSlice.unitForm a.field S).dolbeaultPart β)
include hp hβ hc₀

/-- **The operator with the end `∂̄ + ∂̄*`** over the cylinder after each small weight. -/
theorem eventually_realises_dolbeaultEndOperator : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε,
    ((BifoldSlice.slowOperators a.field hS).fasterSpaces hε).Realises
      (dolbeaultEndOperator a.field a.perturbation p.connection.spin p.connection.form)
      (((a.bundleSlice hA c).datum S).pairLine (c₀ - .const ℝ (ε • .id ℝ _))) := by
  obtain ⟨x, b, hb⟩ := p
  obtain rfl : x = _ := hp
  exact Excision.eventually_realises_dolbeaultEndOperator (N := a.bundleSlice hA c) a.field hS
    (ofCritical (a := a.webData) hS A).1.isConnection (BifoldSlice.read_form_add_ofForm A.2.1) hβ
      hc₀

/-- **Framings which match** have the same coherent sign after each small weight. -/
theorem Matches.eventually_exists_hasWeightedSign (h : Matches f p) (hr : S.IsRegular) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {𝓛 : Type}
      {γ : 𝓛 → ((a.bundleSlice hA c).datum S).ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction
        ((a.bundleSlice hA c).datum S).bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 ((a.bundleSlice hA c).datum S).frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns (BifoldSlice.unitForm a.field S) γ 𝒞 σ →
      ∀ {x y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 →
        γ x = ((a.bundleSlice hA c).datum S).term.limitTerm A.2.1 - ε • .id ℝ _ →
        γ y = (BifoldSlice.unitForm a.field S).complexPart
          (((a.bundleSlice hA c).datum S).term.limitTerm A.2.1) - ε • .id ℝ _ →
        γ z = (BifoldSlice.unitForm a.field S).dolbeaultPart β - ε • .id ℝ _ → ∃ s,
          (BifoldSlice.slowOperators a.field hS).HasWeightedSign hε
            ((BifoldSlice.unitForm a.field S).switch
              (((a.bundleSlice hA c).datum S).term.limitTerm A.2.1)) (σ x y) p.framing s ∧
          (BifoldSlice.slowOperators a.field hS).HasWeightedSign hε c₀ (σ x z) f s := by
  obtain ⟨x, b, hb⟩ := p
  obtain rfl : x = _ := hp
  exact ((matches_iff h.1).1 h).elim fun _ h' => Excision.eventually_exists_hasWeightedSign
    (N := a.bundleSlice hA c) a.field hS (ofCritical (a := a.webData) hS A).1.isConnection
      (BifoldSlice.read_form_add_ofForm A.2.1) hβ hc₀ hr hb h.1 h'.1 h'.2

end TwistedFloerData

end FarTopology.Excision
