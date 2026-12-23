/-
Transport along equations on slow paths which decay at a smaller rate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedOperators

/-!
# Transport on slow paths

The borders which orient monopoles live on paths that decay late at some rate.  Transport along
equations whose late limit has no imaginary eigenvalue gives the same sign on the paths which decay
at a fixed small rate.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_realisesFamily`: equations with moving times are a
  continuous family.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_transportSign_zero`: transport.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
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

variable {D : SliceDatum}

attribute [local instance] normedSections innerSections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))} (h : IsSquareTerm hT k B)
  (h' : ∀ p q (v : FrameFields D.isLocalFrameOn SpinorPair),
    ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)

include h h'

/-- Equations for finite times have a gap late. -/
private theorem isGappedTerm
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (p q : ℝ) : IsGappedTerm hT 0 (B (⊥, ⊥)) (fun t => k (t + p) (t + q)) (diagonal B p q) :=
  ⟨h.isOrderZero p q, tendsto_diagonal (tendsto_coe_add_atBot (EReal.coe_ne_top p))
    (tendsto_coe_add_atBot (EReal.coe_ne_top q)), B (⊤, ⊤), k ⊤ ⊤, k' ⊤ ⊤,
      tendsto_diagonal (tendsto_coe_add_atTop (EReal.coe_ne_bot p))
        (tendsto_coe_add_atTop (EReal.coe_ne_bot q)), h.apply_coe ⊤ ⊤, h' ⊤ ⊤, hgap⟩

variable {P : EReal → EReal → ExtendedPath D.Slice → ExtendedPath D.Slice}

/-- **Equations with moving times** are a continuous family. -/
theorem exists_realisesFamily
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hlin : ∀ p q, IsLinearMap ℝ fun v : slowPaths D.Slice 0 => P p q v)
    (hP : ∀ p q (v w : slowPaths D.Slice 0), P p q v = w ↔ SolvesPath (freeOperator hn)
      (fun t => k (t + p) (t + q)) (slowSections D.isLocalFrameOn 0 w)
        (slowSections D.isLocalFrameOn 0 v)) :
    ∃ (η : ℝ) (hη : 0 < η), ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q →
      (D.slowSpaces hη (hasRates_weightExponent η 0)).RealisesFamily (evalForms D.Slice) (Icc 0 1)
        (fun x => P (p x) (q x)) fun x => D.pairs.evolution slicePairSymbol
          (weightedTerm D.sectionEquiv (hasRates_weightExponent η 0) (diagonal B (p x) (q x))) := by
  obtain ⟨η₁, hη₁, h1⟩ := exists_isFredholm hT (B (⊥, ⊥)) (h.apply_coe ⊥ ⊥) (h' ⊥ ⊥)
  obtain ⟨η₂, hη₂, h2⟩ := exists_realises hT (B (⊥, ⊥))
  have hη := lt_min hη₁ hη₂
  refine ⟨min η₁ η₂, hη, fun {p q} hp hq => ?_⟩
  have hg x := isGappedTerm h h' hgap (p x) (q x)
  refine (isSquareSpace_slowSections hη (hasRates_weightExponent _ 0)).realisesFamily _
    (fun x _ => h2 0 _ _ (hg x) _ hη (min_le_right _ _) (hasRates_weightExponent _ 0) _
      (hlin _ _) (hP _ _)) (fun x _ => h1 0 _ _ (hg x) _ hη (min_le_left _ _)
        (hasRates_weightExponent _ 0)) ?_ (areLocalForms_evalForms.congr D.sectionEquiv)
          (arePaths_slowSections.congr D.sectionEquiv).continuous_size fun x _ l hl => ?_
  · have h3 : Continuous fun x => weightedTerm D.sectionEquiv
        (hasRates_weightExponent (min η₁ η₂) 0) (diagonal B (p x) (q x)) :=
      (((termCongr D.sectionEquiv).compLeftContinuousBounded ℝ).continuous.comp
        ((continuous_diagonal B).comp (hp.prodMk hq))).sub continuous_const
    exact (continuous_const.add ((D.pairs.sliceTerm.continuous.comp h3).clm_comp
      continuous_const)).continuousOn
  · have h3 {f : ℝ → ℝ} (hf : Continuous f) : Tendsto (fun i => ((f i + 0 : ℝ) : EReal)) l
        (𝓝 (f x)) := by
      simp only [add_zero]
      exact ((continuous_coe_real_ereal.comp hf).tendsto x).mono_left
        (hl.trans nhdsWithin_le_nhds)
    exact (h.looksLike_slowSections D.contMDiff_field D.field_ne_zero
      (fun p q v w => (hP p q v w).1) _ (h3 hp) (h3 hq)).congr D.sectionEquiv

omit h h' in
/-- **Paths with a faster decay are dense.** -/
theorem denseRange_value {η δ δ' : ℝ} {φ : ℝ → ℝ} (hη : 0 < η) (hφ : HasRates φ η δ') (hδ : 0 < δ)
    (hle : slowPaths D.Slice δ ≤ slowPaths D.Slice δ') :
    DenseRange fun u : slowPaths D.Slice δ => (D.slowSpaces hη hφ).value ⟨u, hle u.2⟩ := by
  have h0 := isSquareSpace_slowSections (D := D) hη hφ
  have h1 : IsSquareSpace (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn δ)) φ :=
    ⟨(isSquareSpace_slowSections hδ (hasRates_mul δ)).injective,
      (isSquareSpace_slowSections hδ (hasRates_mul δ)).continuous, fun u => h0.memLp ⟨u, hle u.2⟩,
      (isSquareSpace_slowSections hδ (hasRates_mul δ)).exists_eq_smul⟩
  exact (h1.weakSpaces hφ.contDiff).denseRange_value

/-- **Transport on paths with a fixed small rate** gives the same sign on all slow paths. -/
theorem eventually_transportSign_zero
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hlin : ∀ p q, IsLinearMap ℝ fun v : slowPaths D.Slice 0 => P p q v)
    (hP : ∀ p q (v w : slowPaths D.Slice 0), P p q v = w ↔ SolvesPath (freeOperator hn)
      (fun t => k (t + p) (t + q)) (slowSections D.isLocalFrameOn 0 w)
        (slowSections D.isLocalFrameOn 0 v)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q →
      ∀ {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ},
        f.IsFraming (P (p 0) (q 0)) (slowPaths D.Slice δ) (slowPaths D.Slice δ)
          (evalForms D.Slice) →
        g.IsFraming (P (p 1) (q 1)) (slowPaths D.Slice δ) (slowPaths D.Slice δ)
          (evalForms D.Slice) →
        TransportSign (fun x => P (p x) (q x)) (slowPaths D.Slice δ) (slowPaths D.Slice δ)
          (evalForms D.Slice) f g s →
        TransportSign (fun x => P (p x) (q x)) (slowPaths D.Slice 0) (slowPaths D.Slice 0)
          (evalForms D.Slice) f g s := by
  obtain ⟨η, hη, h1⟩ := exists_realisesFamily h h' hgap hlin hP
  obtain ⟨δ₀, hδ₀, h2⟩ := exists_gains D.contMDiff_field D.field_ne_zero hT (h' ⊤ ⊤)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ p q hp hq f g s hf hg hs
  have hle : slowPaths D.Slice δ ≤ slowPaths D.Slice 0 := fun v hv =>
    ⟨hv.1, hv.2.1, hv.2.2.1.imp fun r hr => ⟨hδ.1.trans hr.1, hr.2⟩, hv.2.2.2⟩
  refine (h1 hp hq).transportSign_of_le (fun x _ => ?_) hle (denseRange_value hη _ hδ.1 hle) hf hg
    hs
  exact (h2 δ hδ.1 hδ.2).2 (h.isOrderZero (p x) (q x))
    (tendsto_diagonal (tendsto_coe_add_atTop (EReal.coe_ne_bot (p x)))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot (q x)))) _ fun v w => (hP (p x) (q x) v w).1

end SliceDatum

end FurtherProofs.MonopoleKnot
