/-
Signs for the limits of operators which depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexPaths

/-!
# Signs for the limits of switched operators

The operators along a path of points of the blow-up, which switch from complex linear operators to
the linearised equations, have four limits.  After each small exponential weight there are coherent
signs for them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_exists_areSigns`
-/

open Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- **The limits are invertible** over the cylinder after each small exponential weight. -/
theorem eventually_isInvertible_sliceTerms (h : IsSquareTerm hT k B)
    (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v) (z : EReal × EReal) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (D.pairs.evolution slicePairSymbol (.const ℝ (D.sliceTerms B δ z))).IsInvertible := by
  obtain ⟨η, hη, h1⟩ := exists_isHyperbolic_sub_smul hT.toRegularOperator.neg
    (h.apply_coe z.1 z.2) (h' z.1 z.2)
  filter_upwards [Ioc_mem_nhdsGT hη] with δ hδ
  obtain ⟨c, hc, h2⟩ := h1 δ hδ.1 hδ.2
  have h3 := h2.termCongr (U := D.sectionEquiv) (A := D.isParallelSymbol_slicePairSymbol.operator)
    fun v => by rw [LinearMap.neg_apply, map_neg, sectionEquiv_freeOperator, neg_neg]
  have h4 : D.sliceTerms B δ z = termCongr D.sectionEquiv (B z - δ • .id ℝ _) :=
    weightedTerms_apply (Ψ := D.metric.earlyEnd) (F := D.pairs) δ z
  rw [h4]
  exact D.isParallelSymbol_slicePairSymbol.isInvertible_evolution inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol hc h3

theorem coeFn_lpI_isComplexField (f : Lp SlicePair 2 D.metric.cylinder.volume) :
    D.isComplexField.lpI f =ᵐ[D.metric.cylinder.volume] fun p => slicePairI (f p) := by
  have h : D.isComplexField.lpI f = slicePairI.compLpL 2 D.metric.cylinder.volume f := by
    refine D.pairs.cylinder.denseRange_jetValue.induction_on f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
    rw [← D.isComplexField.jetValue_jetsI]
    exact Lp.ext ((D.isComplexField.coeFn_jetValue_jetsI K).trans (slicePairI.coeFn_compLpL _).symm)
  exact h ▸ slicePairI.coeFn_compLpL f

variable (D) in
/-- The operators over the cylinder whose terms converge to `β₀` late and to `β₁` early. -/
abbrev cylinderOperators (β₀ β₁ : D.ZeroTerm) :
    Set (D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume) :=
  D.pairs.lineOperators D.pairs.cylinder (Ψ := D.metric.earlyEnd)
    (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) β₀ β₁

/-- **Coherent signs are complex signs** up to one sign if both limits are complex linear. -/
theorem AreSigns.exists_isMultiple {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm}
    {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    (hσ : D.AreSigns β σ) {s t : 𝓛} (hs : D.IsComplexTerm (β s)) (ht : D.IsComplexTerm (β t)) :
    ∃ e : ℤ, IsMultiple e (D.cylinderOperators (β s) (β t))
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) (σ s t) := by
  have h1 (s) (hs : s ∈ {s | D.IsComplexTerm (β s)}) :=
    D.isComplexField.evolution_comp_jetsI D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
      slicePairSymbol_slicePairSymbol (b := .const ℝ (β s)) fun _ => hs
  have h2 := D.isComplexField.coeFn_jetValue_jetsI
  have h3 := D.isComplexField.jetsI_comp_jetsI
  have h4 := D.isComplexField.lpI_comp_lpI
  exact AreLineSigns.exists_isMultiple_complexSigns (Ψ := D.metric.earlyEnd) (F := D.pairs)
    (β := slicePairSymbol) (b := β) (σ := σ) hσ (A := D.isComplexField.jetsI)
      (A' := D.isComplexField.lpI) (Y := fun _ => slicePairI) h2 coeFn_lpI_isComplexField h3 h4
        (C := {s | D.IsComplexTerm (β s)}) h1 hs ht

/-- **Coherent signs** for the limits after each small exponential weight. -/
theorem eventually_exists_areSigns (h : IsSquareTerm hT k B)
    (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v) {𝓛 : Type*} [Finite 𝓛]
    (z : 𝓛 → EReal × EReal) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, D.AreSigns (fun s => D.sliceTerms B δ (z s)) σ := by
  filter_upwards [eventually_all.2 fun s => eventually_isInvertible_sliceTerms h h' (z s)] with δ h2
  exact exists_areLineSigns (Ψ := D.metric.earlyEnd) (F := D.pairs) (β := slicePairSymbol)
    (b := fun s => D.sliceTerms B δ (z s)) h2

end SliceDatum

end FurtherProofs.MonopoleKnot
