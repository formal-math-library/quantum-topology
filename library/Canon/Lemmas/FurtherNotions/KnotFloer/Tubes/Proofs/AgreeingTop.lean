/-
Lemmas only: the greatest degree of the homology after a change of the lower circles.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.AgreeingCircles
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.KeptSigns
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TopParity
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedDiagram

/-!
# The greatest degree after a change of the lower circles

The lower circles of a diagram with one basepoint are replaced by joined ones, which agree with them
near the upper circles.  The generators stay, with their signs.  So the greatest degrees of the hat
homologies of both diagrams have the same parity.

## Main results

* `FurtherNotions.KnotFloer.exists_isGreatest_of_agreeNear`: the greatest degree.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels FurtherProofs.FloerNaturality
  FurtherNotions.LinkKnotFloer Manifold3
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower isDiagramFamily_upper)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {E : PointedDiagram} {b : Fin E.d → Circle → E.Surface}

/-- Joined systems are families of circles. -/
theorem isDiagramFamily_of_systemsJoined (hk : E.k = 1)
    (h : MOV.SystemsJoined (range E.w) E.lower b) : IsDiagramFamily E b := by
  obtain h | ⟨_, -, h⟩ := Relation.ReflTransGen.cases_tail h
  · exact h ▸ isDiagramFamily_lower E
  · exact (isDiagramFamily_iff_isSystem hk).2 h.2.1

/-- The diagram with the lower circles `b`, which agree with the old ones near the upper circles. -/
abbrev withLower (hb : IsDiagramFamily E b) (h : AgreeNear (circleSet E.upper) E.lower b) :
    PointedDiagram :=
  withCircles hb (isDiagramFamily_upper E) (h.crosses E.crosses)

/-- The generators stay. -/
def lowerEquiv (hb : IsDiagramFamily E b) (h : AgreeNear (circleSet E.upper) E.lower b) :
    E.Generator ≃ (withLower hb h).Generator :=
  Equiv.setCongr h.torus_inter_eq.symm

/-- **The parity of the greatest degree stays** when the lower circles are replaced by joined ones
that agree with them near the upper circles. -/
theorem exists_isGreatest_of_agreeNear (hk : E.k = 1) (hE : E.IsAdmissible)
    (hb : IsDiagramFamily E b) (h : AgreeNear (circleSet E.upper) E.lower b)
    (hj : MOV.SystemsJoined (range E.w) E.lower b)
    (hu : ∀ i, b i = E.lower i ∨ ∃ u : C(E.Surface, Circle),
      (∀ j, Circle.degree (u.comp ⟨b j, (hb.isSmoothEmbedding j).isEmbedding.continuous⟩) =
        Circle.degree
          (u.comp ⟨E.lower j, (E.lower_isSmoothEmbedding j).isEmbedding.continuous⟩)) ∧
      ∀ j, Circle.degree
        (u.comp ⟨E.lower j, (E.lower_isSmoothEmbedding j).isEmbedding.continuous⟩) ≠ 0 ↔ j = i)
    (hE' : (withLower hb h).IsAdmissible) {M A : E.Generator → ℤ} {y : Set E.Surface}
    (hM : IsBigraded E y M A)
    (hM' : ∀ x x' m, (withLower hb h).HasDegreeDifference x x' m →
      M ((lowerEquiv hb h).symm x) - M ((lowerEquiv hb h).symm x') = m)
    (hjoin : ∀ x x', ∃ m, (withLower hb h).HasDegreeDifference x x' m) {𝒜 : AnalyticData E}
    {J : PlusPath E} (hJ : IsPlusRegular 𝒜 J) {𝒜' : AnalyticData (withLower hb h)}
    {J' : PlusPath (withLower hb h)} (hJ' : IsPlusRegular 𝒜' J') {c' : ℤ}
    (hc : IsGreatest (classDegrees ((withLower hb h).hatDifferential J')
      (M ∘ (lowerEquiv hb h).symm)) c') :
    ∃ c, IsGreatest (classDegrees (E.hatDifferential J) M) c ∧ c.negOnePow = c'.negOnePow := by
  obtain ⟨δ, hδ, hp⟩ := exists_hasProductDegree
  have key := changesSigns_one hδ hp hk (isDiagramFamily_lower E) hb hj hu (isDiagramFamily_upper E)
    E.crosses (h.crosses E.crosses) hE hE'
  refine exists_isGreatest_classDegrees (D' := withLower hb h) hδ hk hk hE hE' (fun q r η => ?_)
    (lowerEquiv hb h) (fun x => ?_) (fun x => by simp) (fun x y m => sub_eq_of_isBigraded hM) hM'
    (exists_hasDegreeDifference hM) hjoin hJ hJ' hc
  · have := key (isDiagramFamily_lower E) hb (isDiagramFamily_upper E) E.crosses
      (h.crosses E.crosses) q r η
    rwa [one_mul] at this
  · exact h.torusSign_eq E.isCurveFamily_upper E.isCurveFamily_lower
      (withLower hb h).isCurveFamily_lower x.2

end FurtherNotions.KnotFloer
