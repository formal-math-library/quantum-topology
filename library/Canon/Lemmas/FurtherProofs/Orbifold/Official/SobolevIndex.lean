/-
The index of a trajectory over a bifold and the completions of the smooth sections.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ChartNorms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CompactCovers
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SobolevOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TestJets
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Completions of the smooth sections with compact support

The completions of the smooth sections with compact support over the cylinder on a closed bifold, in
norms which are equivalent to those of class `L²_k`, are isomorphic.  So the linearised flow
equation along a trajectory between non-degenerate critical connections is a Fredholm operator
between any of them, and has the index of the trajectory.

## Main definition

* `FurtherProofs.Orbifold.Official.IsTestCompletion`: the completions.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isFredholm_of_convex`: the Fredholm operator, over
  charts with convex domains.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis
open ContinuousLinearMap (IsFredholm)
open InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A A' : BifoldAtlas 3 I M K}
  {P : BifoldBundle A} {P' : BifoldBundle A'} {k : ℕ} {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The smooth sections with compact support are dense in the normed space `E`, and its norm is on
them equivalent to that of class `L²_k`. -/
structure IsTestCompletion (k : ℕ) (J : testSubmodule P →ₗ[ℝ] E) : Prop where
  denseRange : DenseRange J
  exists_enorm_sq_le : ∃ C ∈ compactCovers A, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u : testSubmodule P,
    ‖J u‖ₑ ^ 2 ≤ c * totalNormSq C 0 k u ∧ totalNormSq C 0 k u ≤ c * ‖J u‖ₑ ^ 2

namespace IsTestCompletion

variable {J : testSubmodule P →ₗ[ℝ] E} {J' : testSubmodule P →ₗ[ℝ] E'} [T2Space M]

/-- The norm is equivalent to those of all covers. -/
theorem exists_of_mem (h : IsTestCompletion k J) {C : Finset A.Index × (A.Index → Set (Coord 3))}
    (hC : C ∈ compactCovers A) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u : testSubmodule P,
      ‖J u‖ₑ ^ 2 ≤ c * totalNormSq C 0 k u ∧ totalNormSq C 0 k u ≤ c * ‖J u‖ₑ ^ 2 := by
  obtain ⟨C', hC', c, hc, h1⟩ := h.exists_enorm_sq_le
  obtain ⟨a, ha, h2⟩ := exists_totalNormSq_le P hC' hC 0 k
  obtain ⟨b, hb, h3⟩ := exists_totalNormSq_le P hC hC' 0 k
  refine ⟨c * a + b * c, by finiteness, fun u => ⟨(h1 u).1.trans ?_, (h3 u u.2).trans ?_⟩⟩
  · refine (mul_le_mul_right (h2 u u.2) c).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · refine (mul_le_mul_right (h1 u).2 b).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_add_self _

/-- The norms of two completions. -/
private theorem exists_norm_le (h : IsTestCompletion k J) (h' : IsTestCompletion k J') :
    ∃ r : ℝ, ∀ u, ‖J' u‖ ≤ r * ‖J u‖ := by
  obtain ⟨C, hC, c, hc, h1⟩ := h.exists_enorm_sq_le
  obtain ⟨c', hc', h2⟩ := h'.exists_of_mem hC
  refine ⟨√(c' * c).toReal, fun u => ?_⟩
  have h3 : ‖J' u‖ₑ ^ 2 ≤ c' * c * ‖J u‖ₑ ^ 2 := by
    rw [mul_assoc]
    exact (h2 u).1.trans (mul_le_mul_right (h1 u).2 _)
  have h4 := ENNReal.toReal_mono (by finiteness) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h4
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h4.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- **Two completions are isomorphic.** -/
theorem exists_equiv [CompleteSpace E] [CompleteSpace E'] (h : IsTestCompletion k J)
    (h' : IsTestCompletion k J') : ∃ e : E ≃L[ℝ] E', ∀ u, e (J u) = J' u :=
  ⟨(LinearEquiv.refl ℝ (testSubmodule P)).extend J J' h.denseRange (h.exists_norm_le h')
    h'.denseRange (h'.exists_norm_le h), LinearEquiv.extend_eq (LinearEquiv.refl ℝ _) _ _ _ _ _ _⟩

/-- Isomorphic spaces of sections with equal norms have the same completions. -/
theorem comp_equiv (h : IsTestCompletion k J) (e : testSubmodule P' ≃ₗ[ℝ] testSubmodule P)
    (he : ∃ C ∈ compactCovers A, ∃ C' ∈ compactCovers A', ∀ u : testSubmodule P',
      totalNormSq C 0 k (e u) = totalNormSq C' 0 k u) :
    IsTestCompletion k (J ∘ₗ e.toLinearMap) := by
  obtain ⟨C, hC, C', hC', he⟩ := he
  obtain ⟨c, hc, h1⟩ := h.exists_of_mem hC
  refine ⟨?_, C', hC', c, hc, fun u => he u ▸ h1 (e u)⟩
  rw [DenseRange, LinearMap.coe_comp, LinearEquiv.coe_coe, e.surjective.range_comp]
  exact h.denseRange

/-- A norm which is equivalent to the norms over the compact parts of the charts. -/
theorem of_normSq [CompactSpace M] (hJ : DenseRange J)
    (h : ∀ i C, IsCompact C → C ⊆ A.domain i →
      ∃ c : ℝ≥0, ∀ u : testSubmodule P, normSq 0 k i C u.1 ≤ c * ‖J u‖ₑ ^ 2)
    {s : Finset A.Index} {D : A.Index → Set (Coord 3)} {d : ℝ≥0}
    (hD : ∀ i ∈ s, IsCompact (D i) ∧ D i ⊆ A.domain i)
    (h' : ∀ u : testSubmodule P, ‖J u‖ₑ ^ 2 ≤ d * ∑ i ∈ s, normSq 0 k i (D i) u.1) :
    IsTestCompletion k J := by
  obtain ⟨C, hC⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  have h1 (i) (hi : i ∈ C.1) := h i (C.2 i) (hC.1 i hi).1 (hC.1 i hi).2
  choose! a ha using h1
  have h2 (i) (hi : i ∈ s) := exists_normSq_le_sum P hC.1 (hD i hi).1 (hD i hi).2 0 k
  choose! b hb hb' using h2
  refine ⟨hJ, C, hC, ∑ i ∈ C.1, (a i : ℝ≥0∞) + d * ∑ i ∈ s, b i, ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.sum_ne_top.2 hb)⟩, fun u => ⟨(h' u).trans ?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_left le_add_self _)
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_right (Finset.sum_le_sum fun i hi => hb' i hi u u.2.1 u.2.2.1
      fun t x _ hx => absurd ?_ hx) _
    obtain ⟨l, hl, y, hy, e⟩ := hC.2 (A.chart i x)
    exact mem_iUnion₂.2 ⟨l, hl, y, hy, e⟩
  · refine le_trans ?_ (mul_le_mul_left le_self_add _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => ha i hi u

end IsTestCompletion

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The sections of class `L²_1` over the cylinder are a completion. -/
private theorem exists_isTestCompletion [MeasurableSpace M] [BorelSpace M] :
    ∃ J : testSubmodule P →ₗ[ℝ] (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets,
      (∀ φ : testSubmodule P, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
        fun q => toPair g hA (φ.1 q.1) q.2) ∧ IsTestCompletion 1 J ∧
      IsTestCompletion 0
        ((quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue.toLinearMap ∘ₗ J) := by
  obtain ⟨J, h1, h2, h3, s, D, c, hD, h4⟩ := exists_testJet g ho hA hB
  exact ⟨J, h2, .of_normSq h1 (fun i C hC hCi => (h3 i C hC hCi).imp fun _ h u => (h u).1) hD
    fun u => (h4 u).1, .of_normSq ((quaternionBundle g ho hA hB).imaginaryPairs.cylinder
      |>.denseRange_jetValue.comp h1 (ContinuousLinearMap.continuous _))
        (fun i C hC hCi => (h3 i C hC hCi).imp fun _ h u => (h u).2) hD fun u => (h4 u).2⟩

include ho hA in
/-- **The linearised flow equation on completions**: along a trajectory between non-degenerate
connections, over charts with convex domains, it is a Fredholm operator which has the index of the
trajectory and is onto exactly if the trajectory is regular. -/
theorem exists_isFredholm_of_convex [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {U w : Set M}
    {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))} {α β : FrameOneForm A}
    {C : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β)
    (h : InstantonWeb.IsFlowLine g π L α β C) {J : testSubmodule P →ₗ[ℝ] E}
    {J' : testSubmodule P →ₗ[ℝ] F} (hJ : IsTestCompletion 1 J) (hJ' : IsTestCompletion 0 J') :
    ∃ T : E →L[ℝ] F, IsFredholm T ∧ HasIndex g π L C T.toLinearMap.index ∧
      (IsRegular g π L C ↔ Function.Surjective T) ∧ ∀ u : testSubmodule P, ∃ v : testSubmodule P,
        AgreeOnCharts (linearizedOperator g π L C u) v ∧ T (J u) = J' v := by
  borelize M
  cases isEmpty_or_nonempty M
  · have : IsEmpty A.Index := ⟨fun i => IsEmpty.false (A.chart i 0)⟩
    have h0 : Subsingleton (ℝ → FramePair A) :=
      inferInstanceAs (Subsingleton (ℝ → (A.Index → _) × (A.Index → _)))
    have : Subsingleton E := subsingleton_of_forall_eq 0 fun x =>
      hJ.denseRange.induction_on x isClosed_singleton fun u =>
        (congrArg J (Subsingleton.elim u 0)).trans (map_zero J)
    have : Subsingleton F := subsingleton_of_forall_eq 0 fun x =>
      hJ'.denseRange.induction_on x isClosed_singleton fun u =>
        (congrArg J' (Subsingleton.elim u 0)).trans (map_zero J')
    let e : E ≃L[ℝ] F := (0 : E ≃ₗ[ℝ] F).toContinuousLinearEquiv
    refine ⟨e, .of_isQuasiInverse (v := (e.symm : F →L[ℝ] E)) e.isQuasiInverse, ?_,
      iff_of_true (fun v hv => ⟨v, hv, fun _ i => isEmptyElim i⟩) e.surjective, fun u =>
        ⟨0, fun _ i => isEmptyElim i, Subsingleton.elim _ _⟩⟩
    exact ⟨0, 0, Fin.elim0, Fin.elim0, e.toLinearEquiv.index_eq_zero.symm,
      linearIndependent_empty_type, fun j => j.elim0,
      fun u _ _ => Subsingleton.elim 0 u ▸ Submodule.zero_mem _, fun j => j.elim0, fun y hy =>
        ⟨0, ⟨y, hy, fun _ i => isEmptyElim i⟩, fun _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨J₀, h0, h1, h2⟩ := exists_isTestCompletion g ho hA hα
  obtain ⟨T, hT, h3, h4, h5⟩ := exists_isFredholm_of_isFlowLine g ho hA hα hα hβ hnα hnβ h h0
  obtain ⟨e, he⟩ := hJ.exists_equiv h1
  obtain ⟨f, hf⟩ := h2.exists_equiv hJ'
  obtain ⟨h6, h7⟩ := FloerAnalysis.isFredholm_equiv_comp hT e f
  exact ⟨_, h6, h7 ▸ h3, h4.trans ((EquivLike.comp_surjective _ f).trans
    (EquivLike.surjective_comp e _)).symm, fun u => (h5 u).imp fun v hv =>
      ⟨hv.1, (congrArg f ((congrArg T (he u)).trans hv.2)).trans (hf v)⟩⟩

end FurtherProofs.Orbifold.Official
