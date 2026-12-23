/-
Complex framings of the orientation operators on weighted Sobolev spaces over a bifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ComplexPath
import Canon.Lemmas.InstantonFloer.Admissible.SingularFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ComplexBorders
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Framings

/-!
# Complex framings on weighted Sobolev spaces over a bifold

A unit vector field makes the pairs of a section and a 1-form of a bifold a complex space.  The
complex framings of an operator on the weighted Sobolev spaces are, for all small weights, its
complex framings on smooth sections.  They exist if the operator is complex linear.

## Main results

* `FurtherProofs.Orbifold.Official.IsSlidingFamily.isComplexFraming_iff`: smooth sections.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.exists_isComplexFraming`: existence.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.hasRelSign_iff`: relative signs.
-/

open scoped Manifold ContDiff
open Set Filter UniformSpace InstantonWeb InstantonFloer.Admissible
open SingularInstanton (Border relSign)
open FurtherProofs.InstantonKnot.Official (exists_isComplexFraming_weightedSections
  isComplexFraming_iff_of_isFraming_iff relSign_weightedSections_eq_one)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {g : BifoldMetric A}

/-- The smooth sections are a complex space. -/
private theorem pairI_mem_and (ho : A.IsOriented) (ξ : UnitField g) (u : FramePairPath A)
    (hu : u ∈ weightedSections P) : (fun t => ξ.pairI (u t)) ∈ weightedSections P ∧
      (fun t => ξ.pairI (ξ.pairI (u t))) = -u :=
  ⟨FarTopology.Excision.pairI_mem_orientingSections (Supplements.unitFieldEquiv ξ) ho hu,
    funext fun t => FarTopology.Excision.pairI_pairI (Supplements.unitFieldEquiv ξ) (hu.1 t)⟩

variable [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
    Completion (SmoothPair g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}
  {b c : Border (FramePairPath A) (FramePairPath A)}

namespace IsSlidingFamily

variable (h : IsSlidingFamily g ho hA hB K D)

include h

/-- **Complex framings** on the Sobolev spaces are complex framings on smooth sections. -/
theorem isComplexFraming_iff (ξ : UnitField g) (p q : EReal) :
    IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) b ↔ IsTestBorder P b ∧
      b.IsComplexFraming (D p q) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
        (weightedSections P) (weightedSections P) (testForms A) :=
  isComplexFraming_iff_of_isFraming_iff ho
    (fun ε _ => testForms_eq_zero_iff g ho hA hB ε) (h.isFraming_iff p q)

/-- **Complex framings exist** if the operator is complex linear. -/
theorem exists_isComplexFraming (ξ : UnitField g) {p q : EReal}
    (hD : ∀ u ∈ weightedSections P, D p q (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D p q u t)) :
    ∃ b, IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) b := by
  obtain ⟨b, hb⟩ := h.exists_isFraming p q
  obtain ⟨h1, h2⟩ := (h.isFraming_iff p q).1 hb
  exact (exists_isComplexFraming_weightedSections (pairI_mem_and ho ξ) (h.isLinearMap p q) hD ho h1
    h2).imp fun _ => (h.isComplexFraming_iff ξ p q).2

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
    (relSign_weightedSections_eq_one (pairI_mem_and ho ξ) (h.isLinearMap p q) hD
      ((h.isComplexFraming_iff ξ p q).1 hb).2 ((h.isComplexFraming_iff ξ p q).1 hc).2)

end IsSlidingFamily

end FurtherProofs.Orbifold.Official
