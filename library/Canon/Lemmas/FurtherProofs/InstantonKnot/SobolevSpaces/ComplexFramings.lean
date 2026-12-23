/-
Complex framings of the orientation operators on weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ComplexBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DenseSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings

/-!
# Complex framings on weighted Sobolev spaces

A unit vector field makes the pairs of a section and a 1-form a complex space.  The complex
framings of an operator on the weighted Sobolev spaces are, for all small weights, its complex
framings on smooth sections.  They exist if the operator is complex linear.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.isComplexFraming_iff`: smooth sections.
* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.exists_isComplexFraming`: existence.
* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.hasRelSign_iff`: relative signs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {g : BifoldMetric A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

section Structure

variable (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B) (ξ : UnitField g)

include ho hA hB

/-- The complex structure squares to minus one. -/
private theorem pairI_pairI {u : FramePair A} (hu : u ∈ pairForms P) :
    ξ.pairI (ξ.pairI u) = -u := by
  obtain ⟨v, hv⟩ := (pairEquiv (I := I) g ho hA hB).symm.surjective ⟨u, hu⟩
  obtain rfl : _ = u := congrArg Subtype.val hv
  rw [← symm_fieldEnd, ← symm_fieldEnd, fieldEnd_fieldEnd, map_neg]
  rfl

/-- The complex structure keeps the sections of the orientation operators. -/
private theorem pairI_mem_weightedSections {u : FramePairPath A} (hu : u ∈ weightedSections P) :
    (fun t => ξ.pairI (u t)) ∈ weightedSections P := by
  obtain ⟨a, b, h⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1
  have h1 := isPathSpace_weightedSections (I := I) g ho hA hB h
  obtain ⟨k, hk⟩ := ((isFunctionLinear_of_field (fieldEnd_apply ho hA ξ hB)).isBoundedTerm
    h).exists_isScaleBounded
  obtain ⟨i, hi⟩ := (h1.mem_range_iff _).1 ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨w, hw⟩ := (h1.mem_range_iff fun t => fieldEnd ho hA ξ hB
    (sectionPath (I := I) g ho hA hB ⟨u, hu⟩ t)).2 ⟨i, fun j n m => by
      have h3 := ((hi j (n + k) m).map (SpectralFlow.SolvableOperator.scaleMap
        (hk (n + k) (by omega)))).map (h.solvableOperator.inclusion ^ k)
      simpa only [SpectralFlow.SolvableOperator.scaleMap_embed,
        h.solvableOperator.inclusion_pow_embed, map_smul] using h3⟩
  have h2 (q : weightedSubmodule (P := P)) (t : ℝ) :
      ((pairEquiv g ho hA hB).symm (sectionPath g ho hA hB q t)).1 = q.1 t :=
    congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply _)
  have h3 : (fun t => ξ.pairI (u t)) = w.1 := funext fun t => by rw [← h2 w, hw, symm_fieldEnd, h2]
  exact h3 ▸ w.2

/-- The smooth sections are a complex space. -/
private theorem pairI_mem_and (u : FramePairPath A) (hu : u ∈ weightedSections P) :
    (fun t => ξ.pairI (u t)) ∈ weightedSections P ∧ (fun t => ξ.pairI (ξ.pairI (u t))) = -u :=
  ⟨pairI_mem_weightedSections ho hA hB ξ hu, funext fun t => pairI_pairI ho hA hB ξ (hu.1 t)⟩

end Structure

variable {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A}
  {hB : P.IsConnection B} {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}
  {b c : Border (FramePairPath A) (FramePairPath A)}

namespace IsSlidingFamily

variable [Nonempty M] (h : IsSlidingFamily (I := I) g ho hA hB K D)

include h

/-- **Complex framings** on the Sobolev spaces are complex framings on smooth sections. -/
theorem isComplexFraming_iff (ξ : UnitField g) (p q : EReal) :
    IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) b ↔ IsTestBorder P b ∧
      b.IsComplexFraming (D p q) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
        (weightedSections P) (weightedSections P) (testForms A) :=
  isComplexFraming_iff_of_isFraming_iff ho
    (fun ε _ => testForms_eq_zero_iff (I := I) g ho hA hB ε) (h.isFraming_iff p q)

/-- **Complex framings exist** if the operator is complex linear. -/
theorem exists_isComplexFraming (ξ : UnitField g) {p q : EReal}
    (hD : ∀ u ∈ weightedSections P, D p q (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D p q u t)) :
    ∃ b, IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) b := by
  obtain ⟨b, hb⟩ := h.exists_isFraming p q
  obtain ⟨h1, h2⟩ := (h.isFraming_iff p q).1 hb
  exact (exists_isComplexFraming_weightedSections (pairI_mem_and ho hA hB ξ) (h.isLinearMap p q) hD
    ho h1 h2).imp fun _ => (h.isComplexFraming_iff ξ p q).2

/-- **Relative signs** on the Sobolev spaces are those on smooth sections. -/
theorem hasRelSign_iff {p q : EReal} (hb : IsFraming P (D p q) b)
    (hc : IsFraming P (D p q) c) {s : ℤ} : HasRelSign P (D p q) b c s ↔
      relSign (D p q) (weightedSections P) (weightedSections P) (testForms A) b c = s :=
  (eventually_congr (h.eventually_relSign_eq.mono fun δ h => by rw [h p q hb.1 hc.1])).trans
    eventually_const

/-- **Two complex framings** of a complex linear operator have the relative sign one. -/
theorem hasRelSign_of_isComplexFraming (ξ : UnitField g) {p q : EReal}
    (hD : ∀ u ∈ weightedSections P, D p q (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D p q u t))
    (hb : IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) b)
    (hc : IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) c) :
    HasRelSign P (D p q) b c 1 :=
  (h.hasRelSign_iff hb.isFraming.1 hc.isFraming.1).2
    (relSign_weightedSections_eq_one (pairI_mem_and ho hA hB ξ) (h.isLinearMap p q) hD
      ((h.isComplexFraming_iff ξ p q).1 hb).2 ((h.isComplexFraming_iff ξ p q).1 hc).2)

end IsSlidingFamily

end FurtherProofs.InstantonKnot.Official
