/-
The sign with which the borders of a trajectory are glued.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchFamily

/-!
# Borders which are glued along a path

The sign of a trajectory compares its border and those of its two ends with a complex border.  Let
coherent signs be given for the operators over the cylinder, after a small exponential weight.  Then
each of the four borders has a sign, and the sign of the trajectory is their product.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.sliceTerms`,
  `FurtherProofs.MonopoleKnot.SliceDatum.cylinderOperator`: operators over the cylinder after an
  exponential weight.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreSigns`: coherent signs for these operators.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsSigned`: the sign of a border.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_gluesWithSign_iff`
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border TransportSign)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

attribute [local instance] normedSections innerSections

section Terms

variable (D : SliceDatum)
  (B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))) (δ : ℝ)

/-- The terms `B` over the slice after the weight `exp (δ t)`. -/
def sliceTerms : C(EReal × EReal,
    Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs)) :=
  weightedTerms (Ψ := D.metric.earlyEnd) D.sectionEquiv B δ

/-- The operator over the cylinder with the terms `B (t + p, t + q)` after the weight. -/
def cylinderOperator (p q : EReal) :
    D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume :=
  diagonalOperator (Ψ := D.metric.earlyEnd) (F := D.pairs) (cylinderSymbol slicePairSymbol)
    (D.sliceTerms B δ) p q

/-- These operators are evolution operators. -/
theorem cylinderOperator_eq (p q : EReal) : D.cylinderOperator B δ p q =
    D.pairs.evolution slicePairSymbol
      (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B p q)) :=
  (evolution_weightedTerm (Ψ := D.metric.earlyEnd) slicePairSymbol δ p q).symm

end Terms

variable (D : SliceDatum) in
/-- **Coherent signs** `σ s t` for the operators over the cylinder with the late limit `β s` and the
early limit `β t`. -/
abbrev AreSigns {𝓛 : Type*}
    (β : 𝓛 → Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs))
    (σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets
      (Lp SlicePair 2 D.metric.cylinder.volume)) : Prop :=
  AreLineSigns (Ψ := D.metric.earlyEnd) (F := D.pairs) (cylinderSymbol slicePairSymbol)
    (.id ℝ SlicePair) (.id ℝ SlicePair) D.pairs.isIdentification_translate β σ

variable {D : SliceDatum}

/-- The border `b` of the operator `L` on the slow paths of the rate `δ` has the sign `s`. -/
structure IsSigned {δ : ℝ} (hδ : 0 < δ)
    (L : D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume)
    (σ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume))
    (b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) (s : ℤ) : Prop where
  mem_evalForms (k) : (fun u => b.Q u k) ∈ evalForms D.Slice
  hasSign : (D.slowSpaces hδ (hasRates_mul δ)).HasSign L σ b s

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- **The sign with which borders are glued** is the product of their signs. -/
theorem eventually_gluesWithSign_iff (h₀ : HaveOperators q γ hn 0 K)
    (h₁ : HaveOperators q γ hn 1 N)
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {β : 𝓛 → Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs)}
      {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns β σ → ∀ {x x' y y' : 𝓛}, β x = D.sliceTerms B δ (⊤, ⊥) →
      β x' = D.sliceTerms B δ (⊥, ⊥) → β y = D.sliceTerms B δ (⊤, ⊤) →
      β y' = D.sliceTerms B δ (⊥, ⊤) →
      ∀ {b c f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {sb sc sf sg : ℤ},
        IsSigned hδ (D.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
        IsSigned hδ (D.cylinderOperator B δ ⊥ 0) (σ y' x') c sc →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤) (σ y y') g sg →
        Even c.m → Even c.n → ∀ s,
          GluesWithSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b c f g s ↔
            s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg)) := by
  have h0 := switchedOperator_eq_iff (δ := 0) h₀ h₁
  filter_upwards [eventually_isSwitched_switchedOperator h₀ h₁ h h',
    eventually_transportSign_zero h h' hgap (fun a b => (h0 a b).1) fun a b => (h0 a b).2]
    with δ h1 h2 hδ 𝓛 β σ hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc hf hg hcm hcn s
  have hfar (w : slowPaths D.Slice δ) : Tendsto (fun t => Real.exp (δ * t) *
      D.largestSize (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn δ) w t))
        (Bornology.cobounded ℝ) (𝓝 0) :=
    (tendsto_exp_mul_largestValue hδ w).congr fun t => congrArg
      (Real.exp (δ * t) * largestValue D.isLocalFrameOn SpinorPair ·)
        (D.sectionEquiv.symm_apply_apply _).symm
  have h3 b c f g sb sc sf sg := hσ.eventually_transportSign_iff (τ := shift)
    (Q₀ := evalForms D.Slice) (b := b) (c := c) (f := f) (g := g) (sb := sb) (sc := sc) (sf := sf)
    (sg := sg) (h1 hδ) rfl (arePaths_slowSections.congr D.sectionEquiv)
    (areLocalForms_evalForms.congr D.sectionEquiv) (fun l hl c => comp_shift_mem_evalForms hl c)
    (fun v _ hv => eq_zero_of_evalForms hv) hfar hx hx' hy hy'
  obtain ⟨h4, h5⟩ := h3 b c f g sb sc sf sg hb.hasSign hc.hasSign hf.hasSign hg.hasSign
    hb.mem_evalForms hc.mem_evalForms hf.mem_evalForms hg.mem_evalForms
  rw [pow_add, pow_add, (hcm.mul_right _).neg_one_pow, ((hcm.add hcn).mul_right _).neg_one_pow,
    mul_one, mul_one] at h5
  have h6 : ∀ᶠ T : ℝ in atTop, TransportSign (switchFamily D.isLocalFrameOn D.field q
      (fun t : ℝ => γ t) T) (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)
        ((b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
        ((c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T))))
          ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg))) := by
    filter_upwards [h5] with T hT
    have h6 := (hT _).2 rfl
    obtain ⟨h7, h8⟩ := h6.isFraming (mul_ne_zero (by simp) h4)
    exact transportSign_switchFamily_iff.2 (h2 (p := fun x => 2 * T * (1 - x))
      (q := fun x => 2 * T * x) (by fun_prop) (by fun_prop) h7 h8 h6)
  constructor
  · rintro ⟨T₀, hT₀⟩
    obtain ⟨T, hT, hT'⟩ := (h6.and (eventually_ge_atTop T₀)).exists
    exact (hT₀ T hT').eq_sign hT
  · rintro rfl
    exact eventually_atTop.1 h6

end SliceDatum

end FurtherProofs.MonopoleKnot
