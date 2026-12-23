/-
The orientation operators over the cylinder on a closed bifold are of first order.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CylinderOperators
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.TrajectoryOperators

/-!
# The orientation operators are of first order

The operators that orient connections and trajectories in instanton Floer homology, with a link as
singular set or none, differ from the derivative with respect to the time by operators on the slices
of the cylinder, so they are of first order in the time.  For small weights they act on the sections
of class `L²₁`, so they are bounded from `L²₁` to `L²`.

## Main results

* `FurtherProofs.InstantonKnot.Official.isCylinderOperator_endOperator`: the operators of
  connections are of first order over the cylinder.
* `FurtherProofs.InstantonKnot.Official.isCylinderOperator_switchedOperator`: those along
  trajectories.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (IsSlowSpace SolvesPath hasSmoothCore_of_isDirac isDirac_neg)
open FurtherProofs.InstantonKnot.Official (closedPath switchedOperator switchedOperator_zero_zero
  testSections_subset testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

/-- **Products with functions of the time** solve the equation with one more term. -/
theorem InstantonKnot.SolvesPath.mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : End ℝ V} {K : ℝ → End ℝ V} {f p : ℝ → V} (h : SolvesPath T K f p) {θ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) :
    SolvesPath T K (fun t => θ t • f t + deriv θ t • p t) fun t => θ t • p t := fun t => by
  refine ((hθ t).hasDerivAt.smul (h t)).congr_deriv ?_ |>.congr_of_eventuallyEq
    (.of_forall fun s => Completion.coe_smul _ _)
  rw [← Completion.coe_smul, ← Completion.coe_smul, ← Completion.coe_add]
  congr 1
  simp only [map_smul]
  module

namespace Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)}

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Combinations of sections at one time as paths. -/
private theorem orientingPath_add_smul {B : FrameOneForm A} {hB : P.IsConnection B}
    {u v w : orientingSubmodule P} {a b t : ℝ} (h : w.1 t = a • u.1 t + b • v.1 t) :
    orientingPath g ho hA hB w t =
      a • orientingPath g ho hA hB u t + b • orientingPath g ho hA hB v t := by
  have h1 : (⟨w.1 t, apply_mem_pairForms w t⟩ : pairForms P) =
      a • ⟨u.1 t, apply_mem_pairForms u t⟩ + b • ⟨v.1 t, apply_mem_pairForms v t⟩ := Subtype.ext h
  refine (congrArg (pairEquiv g ho hA hB) h1).trans ?_
  rw [map_add, map_smul, map_smul]
  rfl

/-- **Operators that are realised** on the fast sections are bounded from `L²₁` to `L²`. -/
private theorem exists_le_of_realises {B : FrameOneForm A} {hB : P.IsConnection B}
    {T : End ℝ (SmoothPair g ho hA hB)} {hT : SolvableOperator T}
    (hΦ : IsSlowSpace hT (orientingPath g ho hA hB) 0) {δ : ℝ} (hδ : 0 < δ)
    {D : FramePairPath A → FramePairPath A} {L : PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
    (hD : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D L)
    (hm : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    {C : Finset A.Index × (A.Index → Set (Coord 3))} (hC : C ∈ compactCovers A) :
    ∃ c : ℝ≥0, ∀ φ ∈ testSections P, totalNormSq C δ 0 (D φ) ≤ c * totalNormSq C δ 1 φ := by
  obtain ⟨J, -, hJ, hn, s, E, c, hE, hc⟩ := exists_weightedTestJet (P := P) g ho hA hB δ
  have h1 (i) (hi : i ∈ C.1) := hn i _ (hC.1 i hi).1 (hC.1 i hi).2
  have h2 (i) (hi : i ∈ s) : ∃ b : ℝ≥0, ∀ φ ∈ testSections P,
      normSq δ 1 i (E i) φ ≤ b * totalNormSq C δ 1 φ := by
    obtain ⟨C', hC', h3⟩ := exists_normSq_le_totalNormSq ⟨C, hC⟩ (hE i hi).1 (hE i hi).2
    obtain ⟨b, hb, h4⟩ := exists_totalNormSq_le P hC' hC δ 1
    lift b to ℝ≥0 using hb
    exact ⟨b, fun φ hφ => (h3 _ _ _).trans (h4 φ hφ)⟩
  choose! a ha using h1
  choose! b hb using h2
  refine ⟨(∑ i ∈ C.1, a i) * (‖L‖₊ ^ 2 * (c * ∑ i ∈ s, b i)), fun φ hφ => ?_⟩
  have h3 := ((hD.eq_iff (jetValue_testSection hΦ hδ (hJ ⟨φ, hφ⟩))
    ⟨_, testSections_subset_fasterPart hΦ (hm φ hφ)⟩).1 rfl).trans
      (jetValue_testSection hΦ hδ (hJ ⟨_, hm φ hφ⟩)).symm
  have h4 : ‖J ⟨φ, hφ⟩‖ₑ ^ 2 ≤ c * ((∑ i ∈ s, b i : ℝ≥0) * totalNormSq C δ 1 φ) := by
    refine (hc ⟨φ, hφ⟩).1.trans (mul_le_mul' le_rfl ?_)
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => hb i hi φ hφ
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => (ha i hi ⟨_, hm φ hφ⟩).2.trans (mul_le_mul' le_rfl ?_)
  rw [← h3]
  refine (pow_le_pow_left' (L.le_opENorm _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul' le_rfl (by simpa using h4)

namespace IsSlidingFamily

variable {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
    Completion (SmoothPair g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A} (h : IsSlidingFamily g ho hA hB K D)
  (p q : EReal)

include h

/-- **Products with functions of the time**: the operators differ from the derivative by operators
on the slices. -/
theorem apply_timeMul {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {φ : FramePairPath A}
    (hφ : φ ∈ testSections P) :
    D p q (timeMul θ φ) = timeMul θ (D p q φ) + timeMul (deriv θ) φ := by
  have hm := h.mem_testSections p q hφ
  obtain ⟨hT, k, k', h1, -, h2⟩ := h
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle g ho hA hB).isConnection_zero.1
  let u : orientingSubmodule P := ⟨φ, testSections_subset hφ⟩
  let w : orientingSubmodule P := ⟨D p q φ, testSections_subset hm⟩
  have h3 := (((isSlowSpace_referenceOperator hT).solvesPath_iff (u := u) (w := w)
    (hasSmoothCore_of_isDirac (isDirac_neg hd)) (h1.isOrderZero p q) (h2 p q)).2 rfl).mul
      (hθ.differentiable (by simp))
  let u' : orientingSubmodule P :=
    ⟨timeMul θ φ, testSections_subset (timeMul_mem_testSections hθ hφ)⟩
  let w' : orientingSubmodule P := ⟨timeMul θ (D p q φ) + timeMul (deriv θ) φ,
    testSections_subset ((testSubmodule P).add_mem (timeMul_mem_testSections hθ hm)
      (timeMul_mem_testSections (contDiff_infty_iff_deriv.1 hθ).2 hφ))⟩
  refine h2 p q u' w' ?_
  have h4 : orientingPath g ho hA hB w' =
      fun t => θ t • orientingPath g ho hA hB w t + deriv θ t • orientingPath g ho hA hB u t :=
    funext fun t => orientingPath_add_smul rfl
  have h5 : orientingPath g ho hA hB u' = fun t => θ t • orientingPath g ho hA hB u t :=
    funext fun t => by
      simpa using orientingPath_add_smul (w := u') (u := u) (v := u) (a := θ t) (b := 0) (t := t)
        (by simp [u, u', timeMul])
  rwa [h4, h5]

/-- **The operators are of first order** over the cylinder. -/
theorem isCylinderOperator : IsCylinderOperator P (D p q) := by
  obtain ⟨C, hC⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  have hm (φ) (hφ : φ ∈ testSections P) := h.mem_testSections p q hφ
  have ht (φ) (hφ : φ ∈ testSections P) : timeSymbol (D p q) φ = φ := by
    rw [timeSymbol, h.apply_timeMul p q contDiff_id hφ, add_sub_cancel_left, deriv_id']
    exact funext fun t => one_smul ℝ (φ t)
  obtain ⟨δ, c, hc⟩ : ∃ (δ : ℝ) (c : ℝ≥0), ∀ φ ∈ testSections P,
      totalNormSq C δ 0 (D p q φ) ≤ c * totalNormSq C δ 1 φ := by
    obtain ⟨hT, -⟩ := id h
    obtain ⟨δ, h1, hδ⟩ := ((h.eventually_realises_fasterSpaces
      (isSlowSpace_referenceOperator hT)).and self_mem_nhdsWithin).exists
    exact ⟨δ, exists_le_of_realises (isSlowSpace_referenceOperator hT) hδ (h1 hδ p q).2 hm hC⟩
  refine .of_le hm ⟨fun φ ψ => ?_, fun r φ => ?_⟩ (fun θ hθ φ hφ => ?_) hC hc
  · exact (h.isLinearMap p q).map_add ⟨φ, testSections_subset φ.2⟩ ⟨ψ, testSections_subset ψ.2⟩
  · exact (h.isLinearMap p q).map_smul r ⟨φ, testSections_subset φ.2⟩
  · rw [ht φ hφ]
    exact h.apply_timeMul p q hθ hφ

end IsSlidingFamily

end Orbifold.Official

namespace InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas 3 I M S} (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {g : BifoldMetric A} (ξ : UnitField g) {w : Set M}
  {π : InstantonWeb.Perturbation A univ w} {P : BifoldBundle A} {L : SpinLift P (univ \ (S ∪ w))}
  {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}

include ho hA

/-- **The operator of a connection** is of first order over the cylinder. -/
theorem isCylinderOperator_endOperator (hα : P.IsConnection α) :
    IsCylinderOperator P (endOperator ξ π L α) := by
  rw [← switchedOperator_zero_zero]
  exact (Orbifold.Official.exists_isSlidingFamily ho hA ξ π L
    hα).choose_spec.isCylinderOperator 0 0

/-- **The operators along a trajectory** are of first order over the cylinder. -/
theorem isCylinderOperator_switchedOperator (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : IsFlowLine g π L α β B) (p q : EReal) :
    IsCylinderOperator P (switchedOperator ξ π L (closedPath α β B) p q) :=
  (Orbifold.Official.exists_isSlidingFamily_of_isFlowLine ho hA ξ hα hβ
    h).choose_spec.isCylinderOperator p q

end InstantonKnot.Official

end FurtherProofs
