/-
Equations on slow paths whose terms depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FasterPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SquareTerms

/-!
# Switched equations on slow paths

The terms of an equation on slow paths may depend on two times, which run with the same speed from
different beginnings.  After each small exponential weight, these equations are realised over the
cylinder by operators with slice terms, and where their times are near they look like each other.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isSwitched`
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Each time ends early in a limit. -/
private theorem exists_tendsto_coe_add_atBot (p : EReal) :
    ∃ a ∈ ({⊥, ⊤} : Set EReal), Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 a) := by
  by_cases hp : p = ⊤
  · exact ⟨⊤, by simp, by simp [hp]⟩
  · exact ⟨⊥, by simp, tendsto_coe_add_atBot hp⟩

/-- Each time ends late in a limit. -/
private theorem exists_tendsto_coe_add_atTop (p : EReal) :
    ∃ a ∈ ({⊥, ⊤} : Set EReal), Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 a) := by
  by_cases hp : p = ⊥
  · exact ⟨⊥, by simp, by simp [hp]⟩
  · exact ⟨⊤, by simp, tendsto_coe_add_atTop hp⟩

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator hn)} {k : EReal → EReal → End ℝ (FrameFields he SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields he SpinorPair) →L[ℝ]
    Completion (FrameFields he SpinorPair))} {δ : ℝ}

include hu hu0

/-- **Equations on slow paths** with near times look like each other. -/
theorem IsSquareTerm.looksLike_slowSections (h : IsSquareTerm hT k B)
    {P : EReal → EReal → ExtendedPath Y → ExtendedPath Y}
    (hP : ∀ p q (v w : slowPaths Y δ), P p q v = w → SolvesPath (freeOperator hn)
      (fun t => k (t + p) (t + q)) (slowSections he δ w) (slowSections he δ v))
    {ι : Type*} {l : Filter ι} {p q c : ι → ℝ} {p₀ q₀ : EReal} (r : ι → ℝ)
    (hp : Tendsto (fun i => ((p i + c i : ℝ) : EReal)) l (𝓝 p₀))
    (hq : Tendsto (fun i => ((q i + c i : ℝ) : EReal)) l (𝓝 q₀)) :
    LooksLike (slowSections he δ) (largestValue he SpinorPair) l (fun i => P (p i) (q i)) c r
      (slowPaths Y δ) (P p₀ q₀) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  exact h.looksLike isCliffordSystem_neg_sliceSymbol hA hD (isJetScale_freeOperator hu hu0 hn hT)
    (hasSmoothCore_freeOperator hu hu0 hn hT) isSmoothFamily_slowSections hP r hp hq

end Paths

namespace SliceDatum

variable {D : SliceDatum}

attribute [local instance] normedSections innerSections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

variable (h : IsSquareTerm hT k B)
  (h' : ∀ p q (v : FrameFields D.isLocalFrameOn SpinorPair),
    ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)

include h h'

/-- **Solutions gain decay** from the right hand side up to each small rate. -/
theorem eventually_gains :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q) (P : ExtendedPath D.Slice → ExtendedPath D.Slice),
      (∀ v w : slowPaths D.Slice 0, P v = w → SolvesPath (freeOperator hn)
        (fun t => k (t + p) (t + q)) (slowSections D.isLocalFrameOn 0 w)
          (slowSections D.isLocalFrameOn 0 v)) →
      Gains (slowPaths D.Slice 0) (slowPaths D.Slice δ) P := by
  choose δ₀ hδ₀ h1 using fun z : EReal × EReal =>
    exists_gains D.contMDiff_field D.field_ne_zero hT (h' z.1 z.2)
  have hE : ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)).Finite := Set.toFinite _
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finite hE).2 fun z _ =>
    Ioo_mem_nhdsGT (hδ₀ z)] with δ hδ h2 p q P hP
  obtain ⟨p₁, hp₁, hp⟩ := exists_tendsto_coe_add_atTop p
  obtain ⟨q₁, hq₁, hq⟩ := exists_tendsto_coe_add_atTop q
  exact (h1 (p₁, q₁) δ hδ (h2 _ ⟨hp₁, hq₁⟩).2).2 (h.isOrderZero p q) (tendsto_diagonal hp hq) P hP

/-- The terms have gaps after each small exponential weight. -/
private theorem eventually_isGappedTerm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q,
    ∃ z ∈ ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)),
      IsGappedTerm hT δ (B z) (fun t => k (t + p) (t + q)) (diagonal B p q) := by
  choose δ₀ hδ₀ h1 using fun z : EReal × EReal =>
    exists_gains D.contMDiff_field D.field_ne_zero hT (h' z.1 z.2)
  have hE : ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)).Finite := Set.toFinite _
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finite hE).2 fun z _ =>
    Ioo_mem_nhdsGT (hδ₀ z)] with δ hδ h2 p q
  obtain ⟨p₀, hp₀, hp⟩ := exists_tendsto_coe_add_atBot p
  obtain ⟨q₀, hq₀, hq⟩ := exists_tendsto_coe_add_atBot q
  obtain ⟨p₁, hp₁, hp'⟩ := exists_tendsto_coe_add_atTop p
  obtain ⟨q₁, hq₁, hq'⟩ := exists_tendsto_coe_add_atTop q
  exact ⟨(p₀, q₀), ⟨hp₀, hq₀⟩, h.isOrderZero p q, tendsto_diagonal hp hq, B (p₁, q₁), k p₁ q₁,
    k' p₁ q₁, tendsto_diagonal hp' hq', h.apply_coe p₁ q₁, h' p₁ q₁,
      (h1 (p₁, q₁) δ hδ (h2 _ ⟨hp₁, hq₁⟩).2).1⟩

/-- **Equations whose terms depend on two times** are realised on slow paths by Fredholm operators
after each small exponential weight. -/
theorem eventually_realises :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (p q),
      (D.pairs.evolution slicePairSymbol
        (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B p q))).IsFredholm ∧
      ∀ P : ExtendedPath D.Slice → ExtendedPath D.Slice,
        (IsLinearMap ℝ fun v : slowPaths D.Slice δ => P v) →
        (∀ v w : slowPaths D.Slice δ, P v = w ↔ SolvesPath (freeOperator hn)
          (fun t => k (t + p) (t + q)) (slowSections D.isLocalFrameOn δ w)
            (slowSections D.isLocalFrameOn δ v)) →
        (D.slowSpaces hδ (hasRates_mul δ)).Realises P (D.pairs.evolution slicePairSymbol
          (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B p q))) := by
  choose η hη h1 using fun z => exists_realises hT (B z)
  choose η' hη' h2 using fun z => exists_isFredholm hT (B z) (h.apply_coe z.1 z.2) (h' z.1 z.2)
  have hE : ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)).Finite := Set.toFinite _
  filter_upwards [eventually_isGappedTerm h h', (eventually_all_finite hE).2 fun z _ =>
    Ioo_mem_nhdsGT (lt_min (hη z) (hη' z))] with δ h3 h4 hδ p q
  obtain ⟨z, hz, h5⟩ := h3 p q
  have h6 := (h4 z hz).2.le
  exact ⟨h2 z δ _ _ h5 δ hδ (h6.trans (min_le_right _ _)) (hasRates_mul δ),
    h1 z δ _ _ h5 δ hδ (h6.trans (min_le_left _ _)) (hasRates_mul δ)⟩

omit h h'

variable (D) in
/-- The largest value of a section. -/
def largestSize : Seminorm ℝ (SmoothSection D.pairs) :=
  (largestValue D.isLocalFrameOn SpinorPair).comp D.sectionEquiv.symm.toLinearEquiv.toLinearMap

include h h' in
/-- **Equations on slow paths are switched** after each small exponential weight. -/
theorem eventually_isSwitched :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ)
      (P : EReal → EReal → ExtendedPath D.Slice → ExtendedPath D.Slice),
      (∀ p q, IsLinearMap ℝ fun v : slowPaths D.Slice δ => P p q v) →
      (∀ p q (v w : slowPaths D.Slice δ), P p q v = w ↔ SolvesPath (freeOperator hn)
        (fun t => k (t + p) (t + q)) (slowSections D.isLocalFrameOn δ w)
          (slowSections D.isLocalFrameOn δ v)) →
      IsSwitched (Ψ := D.metric.earlyEnd) (F := D.pairs) (cylinderSymbol slicePairSymbol)
        (weightedTerms D.sectionEquiv B δ) (isSquareSpace_slowSections hδ (hasRates_mul δ))
        (hasRates_mul δ).contDiff D.largestSize P := by
  filter_upwards [eventually_realises h h'] with δ h1 hδ P hlin hP
  exact isSwitched_earlyEnd (fun p q => (h1 hδ p q).2 _ (hlin p q) (hP p q)) fun r hp hq =>
    (h.looksLike_slowSections D.contMDiff_field D.field_ne_zero (fun p q v w => (hP p q v w).1)
      r hp hq).congr D.sectionEquiv

end SliceDatum

end FurtherProofs.MonopoleKnot
