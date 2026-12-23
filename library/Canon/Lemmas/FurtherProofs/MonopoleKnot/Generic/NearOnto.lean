/-
Monopoles near those at which the linearised problem is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConditionMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.HasSlices

/-!
# Monopoles near regular ones

The linearised problem of a family of Seiberg-Witten equations is onto at all monopoles near those
at which it is onto.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.TendsToPair z z'`: convergence of pairs with parameters
  after gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.Problem.HasSlices.eventually_surjective`: nearby solutions.
* `SpincBundle.Family.HasRegularSlices.eventually_surjective`: limits of monopoles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [CompleteSpace Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Problem 𝒯 Λ Φ} {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 Λ X Y} [PseudoEMetricSpace S]
  [Group G] [MulAction G S] {K : Set (Λ × (M → V))} {f : S → Λ × (M → V)}

/-- **Solutions near a solution at which the linearised problem is onto.** -/
theorem HasSlices.eventually_surjective (h : P.HasSlices W K G f)
    (hG : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
      Function.Surjective (P.linearization z) → Function.Surjective (P.linearization z')) {z : S}
    (hz : Function.Surjective (P.linearization (f z)))
    [FiniteDimensional ℝ (P.linearization (f z)).ker] :
    ∀ᶠ y in 𝓝 z, Function.Surjective (P.linearization (f y)) := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  have h1 := FloerAnalysis.eventually_surjective_of_closedComplemented hz
    (Submodule.ClosedComplemented.of_finiteDimensional _)
  refine (hΨ.eventually_exists _ (hΨ.eventually_linearization_mem _ h1)).mono fun y hy => ?_
  obtain ⟨x, hx, hx0, g, hg⟩ := hy
  obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 ⟨g, rfl⟩
  exact hG _ (h.mem_solutions _) _ (h.mem_solutions y) h2.symm (𝒯.equivalence.symm h3)
    (hx hx0 _ hg)

end FurtherProofs.InstantonKnot.Problem

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

variable (S) in
/-- The pairs with parameters `z n` tend to `z'` after gauge transformations. -/
def SpincBundle.TendsToPair (z : ℕ → Λ × (M → PairSpace)) (z' : Λ × (M → PairSpace)) : Prop :=
  Tendsto (fun n => (z n).1) atTop (𝓝 z'.1) ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
    ∃ v, IsGaugeEquivalent T (z n).2 v ∧ S.distance v z'.2 ≤ δ

variable [I.Boundaryless] [T2Space M] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The linearised problems at gauge transforms are onto at the same time. -/
theorem IsGaugeInvariant.surjective_linearization {P : Problem S.theory Λ Φ}
    (hP : IsGaugeInvariant P) {l : Λ} {u v : M → PairSpace} (hu : S.theory.IsField u)
    (hv : S.theory.IsField v) (h : IsGaugeEquivalent T u v)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ} (hL : P.IsLinearization (l, u) L)
    (hLs : Function.Surjective L) : Function.Surjective (P.linearization (l, v)) := by
  obtain ⟨g, rfl⟩ := exists_turn_eq hu hv h
  rw [(hP.isLinearization hu g hL).linearization_eq]
  exact (EquivLike.surjective ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))).comp
    (hLs.comp (EquivLike.surjective
      ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (turnJets S g)).symm))

namespace SpincBundle.Family.HasRegularSlices

variable [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {κ : Type*}
  [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ} (hP : P.HasRegularSlices W C) {x : ∀ k, (N k).CriticalClass} {d : ℤ}
  {z : ℕ → Λ × (M → PairSpace)} {z' : Λ × (M → PairSpace)}
include hP

omit [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] [Finite κ] in
private theorem isInvariant : (P.problem C).IsInvariant (W.ofDimension (P.problem C) x d) := by
  simpa only [mem_univ, and_true, ofPred_mem_eq] using
    W.isInvariant_ofDimension hP.isCondition (P := P) x d univ

private theorem hasSecondSlices_ofDimension :
    HasSecondSlices (P.problem C) (W.ofDimension (P.problem C) x d) := by
  simpa only [mem_univ, and_true, ofPred_mem_eq] using hP.hasSecondSlices x d isOpen_univ

variable (hE : finrank ℝ E = 4)
  (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
  (hz' : z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d)) (h : S.TendsToPair z z')
include hE hz hz' h

/-- Bounded transforms of the members of a converging sequence converge. -/
private theorem exists_tendsto [(P.problem C).IsInvariant (W.ofDimension (P.problem C) x d)] :
    ∃ (y : ℕ → boundedSolutions (P.problem C) (W.ofDimension (P.problem C) x d))
      (w : boundedSolutions (P.problem C) (W.ofDimension (P.problem C) x d)),
      Tendsto y atTop (𝓝 w) ∧ ((boundedPair w).1 = z'.1 ∧
        IsGaugeEquivalent T z'.2 (boundedPair w).2) ∧ ∀ n, (boundedPair (y n)).1 = (z n).1 ∧
          IsGaugeEquivalent T (z n).2 (boundedPair (y n)).2 := by
  set K := W.ofDimension (P.problem C) x d
  have ht := equivalence_isGaugeEquivalent T
  have hb {y} (hy : y ∈ (P.problem C).solutions K) : ∃ w : boundedSolutions (P.problem C) K,
      (boundedPair w).1 = y.1 ∧ IsGaugeEquivalent T y.2 (boundedPair w).2 := by
    obtain ⟨w, hw, hwb⟩ := W.exists_isBounded hP hy.1
    have h1 := Problem.IsInvariant.mem_solutions (K := K) hy
      ⟨hwb.isSmooth, hwb.exists_bound.imp fun C hC x => (hC x).1⟩ hw
    exact ⟨⟨⟨(y.1, w), h1⟩, hwb⟩, rfl, hw⟩
  choose y hy hyz using fun n => hb (hz n)
  obtain ⟨w, hw, hwz⟩ := hb hz'
  obtain ⟨g, hg⟩ := hP.hasSecondSlices_ofDimension.exists_tendsto_smul hE W.isEndSystem
    P.isSmoothFamily_metric P.isCompact_core (fun l _ hx => P.metric_eq_one l hx)
    (P.isGaugeInvariant_problem hP.isCondition) (y := y) (z := w) hz'.1.isField hwz
    (by simpa only [hy, hw] using h.1) fun δ hδ => (h.2 δ hδ).mono fun n ⟨v, hv, hvδ⟩ =>
      ⟨v, ht.trans (ht.symm (hyz n)) hv, hvδ⟩
  refine ⟨fun n => g n • y n, w, hg, ⟨hw, hwz⟩, fun n => ?_⟩
  obtain ⟨h3, h4⟩ := exists_smul_eq_iff_boundedPair.1 ⟨g n, (rfl : g n • y n = _)⟩
  exact ⟨h3.symm.trans (hy n), ht.trans (hyz n) h4⟩

/-- **If the linearised problem is onto at a limit of monopoles** of a given dimension, then it is
onto at almost all of them. -/
theorem eventually_surjective (h1 : Function.Surjective ((P.problem C).linearization z')) :
    ∀ᶠ n in atTop, Function.Surjective ((P.problem C).linearization (z n)) := by
  have := FiniteDimensional.complete ℝ Λ
  have := FiniteDimensional.complete ℝ Φ
  have := hP.isInvariant (x := x) (d := d)
  set K := W.ofDimension (P.problem C) x d
  have ht := equivalence_isGaugeEquivalent T
  have hG {y y'} (hy : y ∈ (P.problem C).solutions K) (hy' : y' ∈ (P.problem C).solutions K)
      (h : y.1 = y'.1) (h' : IsGaugeEquivalent T y.2 y'.2)
      (hys : Function.Surjective ((P.problem C).linearization y)) :
      Function.Surjective ((P.problem C).linearization y') := by
    obtain ⟨l, u⟩ := y
    obtain ⟨l', u'⟩ := y'
    obtain rfl : l = l' := h
    obtain ⟨L, hL⟩ := W.exists_isLinearization hP.isRegular hP.hasEnds hy.1 hP.isCondition
    exact (P.isGaugeInvariant_problem hP.isCondition).surjective_linearization hy.1.isField
      hy'.1.isField h' hL (hL.linearization_eq ▸ hys)
  have hm (y : boundedSolutions (P.problem C) K) : boundedPair y ∈ (P.problem C).solutions K :=
    ⟨y.1.isSolution, y.1.mem⟩
  obtain ⟨y, w, hyw, ⟨hw, hwz⟩, hy⟩ := hP.exists_tendsto hE hz hz' h
  obtain ⟨L, hL, hF, -⟩ := (hm w).2.2
  have : FiniteDimensional ℝ ((P.problem C).linearization (boundedPair w)).ker :=
    hL.linearization_eq ▸ hF.finite_ker
  have h2 := (Ends.hasSlices_problem hE hP hP.hasSecondSlices_ofDimension).eventually_surjective
    (fun z hz z' hz' => hG ⟨hz.1, hz.2.1⟩ ⟨hz'.1, hz'.2.1⟩) (hG hz' (hm w) hw.symm hwz h1)
  exact (hyw.eventually h2).mono fun n hn => hG (hm _) (hz n) (hy n).1 (ht.symm (hy n).2) hn

omit hP hz hz' h

/-- **If a limit of monopoles is regular** for a fixed value of the second parameter, then almost
all of them are so. -/
theorem eventually_isRegularAt {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] {P : S.Family (Λ × Λ')} {C : Λ × Λ' → (M → PairSpace) → Φ}
    (hP : P.HasRegularSlices W C) {z : ℕ → (Λ × Λ') × (M → PairSpace)}
    {z' : (Λ × Λ') × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (hz' : z' ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (h : S.TendsToPair z z') (h1 : (P.problem C).IsRegularAt z') :
    ∀ᶠ n in atTop, (P.problem C).IsRegularAt (z n) := by
  have := FiniteDimensional.complete ℝ Λ
  have := FiniteDimensional.complete ℝ Λ'
  have := FiniteDimensional.complete ℝ Φ
  have := hP.isInvariant (x := x) (d := d)
  set K := W.ofDimension (P.problem C) x d
  have ht := equivalence_isGaugeEquivalent T
  have hG {y y'} (hy : y ∈ (P.problem C).solutions K) (hy' : y' ∈ (P.problem C).solutions K)
      (h : y.1 = y'.1) (h' : IsGaugeEquivalent T y.2 y'.2) (hr : (P.problem C).IsRegularAt y) :
      (P.problem C).IsRegularAt y' := by
    obtain ⟨⟨l, w⟩, u⟩ := y
    obtain ⟨⟨l', w'⟩, u'⟩ := y'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ((P.comp (f := fun l : Λ => (l, w)) (by fun_prop)).isGaugeInvariant_problem
      (hP.isCondition.precomp (f := fun l : Λ => (l, w)) (by fun_prop))).isRegular
        hy.1.isField hy'.1.isField h' hr
  have hm (y : boundedSolutions (P.problem C) K) : boundedPair y ∈ (P.problem C).solutions K :=
    ⟨y.1.isSolution, y.1.mem⟩
  obtain ⟨y, w, hyw, ⟨hw, hwz⟩, hy⟩ := hP.exists_tendsto hE hz hz' h
  have h2 := (Ends.hasSlices_problem hE hP hP.hasSecondSlices_ofDimension).eventually_isRegularAt
    (fun z hz z' hz' => hG ⟨hz.1, hz.2.1⟩ ⟨hz'.1, hz'.2.1⟩) (hG hz' (hm w) hw.symm hwz h1)
  exact (hyw.eventually h2).mono fun n hn => hG (hm _) (hz n) (hy n).1 (ht.symm (hy n).2) hn

end SpincBundle.Family.HasRegularSlices

end FurtherProofs.MonopoleKnot
