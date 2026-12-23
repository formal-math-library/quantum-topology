/-
Domains of a glued diagram that end at a chord-free generator of the left piece.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedCorners
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners

/-!
# Shielded generators

A set of generators of a bordered diagram is shielded when a positive domain can end at one of them
only if it starts at one and has nothing in the sectors at the puncture.  In a glued diagram with
such a left piece a non-negative domain free of the basepoint that ends at a pair with a shielded
left part starts at such a pair, and its multiplicities at the neck vanish.  So the pairs with a
shielded left part span a chain quotient.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsShielded`: shielded sets of generators.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.exists_pieces`: domains that end at a shielded pair.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing Manifold3
open FloerTheory.BorderedPairing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The generators `eL a` are shielded: a positive domain that ends at one of them starts at one
and vanishes in the sectors at the puncture. -/
def IsShielded {k : ℕ} {Z : PointedMatchedCircle k} (L : AnalyticBorderedDiagram Z) {A : Type*}
    (eL : A → L.Generator) : Prop :=
  ∀ x a n, Boundedness.IsPositiveDomain L x (eL a) n →
    x ∈ range eL ∧ ∀ j, n (L.sectorPoint j) = 0

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The parts of a pair have equal idempotents. -/
theorem leftIdem_eq_rightIdem {x : L.Generator} {y : H.Generator}
    (h : L.occupied x = (H.occupied y)ᶜ) : leftIdem L x = rightIdem H y := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y)
  rw [leftIdem, rightIdem, h, hi]
  fin_cases i <;> simp

/-- Every generator of the glued diagram is a pair with equal idempotents. -/
theorem exists_isGluedPair (z : (gluedBased L H).Generator) :
    ∃ x y, IsGluedPair L H z x y ∧ leftIdem L x = rightIdem H y := by
  obtain ⟨e, he⟩ := exists_generator_equiv L H
    (by simp only [AnalyticBorderedDiagram.genus]; omega)
  exact ⟨(e z).1.1, (e z).1.2, he z, leftIdem_eq_rightIdem (e z).2⟩

/-- A pair determines the generator of the glued diagram. -/
theorem IsGluedPair.eq {z z' : (gluedBased L H).Generator} {x : L.Generator} {y : H.Generator}
    (h : IsGluedPair L H z x y) (h' : IsGluedPair L H z' x y) : z = z' := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv (gluedBased L H).lower_disjoint
    (gluedBased L H).upper_disjoint
  obtain ⟨t, -, ht⟩ := z.2.1
  obtain ⟨t', -, ht'⟩ := z'.2.1
  exact e.injective (Subtype.ext ((he z t ht).trans
    ((h t ht).trans ((h' t' ht').symm.trans (he z' t' ht').symm))))

variable {A : Type*} {eL : A → L.Generator}

/-- **Domains that end at a shielded pair.**  A non-negative domain free of the basepoint to a pair
with a shielded left part starts at such a pair; its two pieces are positive domains between the
parts, and it vanishes in the sectors at both punctures and in the neck. -/
theorem IsShielded.exists_pieces (hL : IsShielded L eL) {z w : (gluedBased L H).Generator}
    {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) z.1 w.1}
    {f : GluedSurface L H → ℤ}
    (hf : IsDomain (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) φ f)
    (hpos : ∀ p ∉ circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper, 0 ≤ f p)
    (hbp : f (gluedBasepoint L H) = 0) {a' : A} {y' : H.Generator}
    (hw : IsGluedPair L H w (eL a') y') :
    ∃ a y, IsGluedPair L H z (eL a) y ∧ leftIdem L (eL a) = rightIdem H y ∧
      Boundedness.IsPositiveDomain L (eL a) (eL a') (pieceDomain L (left L H) f) ∧
      Boundedness.IsPositiveDomain H y y' (pieceDomain H (right L H) f) ∧
      (∀ j, pieceDomain L (left L H) f (L.sectorPoint j) = 0) ∧
      (∀ j, pieceDomain H (right L H) f (H.sectorPoint j) = 0) ∧
      ∀ r ∈ Ioo (1 / 16 : ℝ) 1, ∀ θ j, InSector (neckAngle L H · r) j θ →
        f (neckAt L H r θ) = 0 := by
  obtain ⟨x, y, hz, hxy⟩ := exists_isGluedPair z
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  let D := gluedDiagram L H hd
  have hreg' : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, ∀ p' ∈ connectedComponentIn
      (circleSet D.lower ∪ circleSet D.upper)ᶜ p, f p' = f p :=
    fun p hp => FloerAnalysis.BP.eq_on_regions (D := D)
      (fun q hq => hf.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hq) p hp
  have hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) f z.1 w.1 :=
    hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  have hl : circleSet D.lower = circleSet (lowerCircle L H) := circleSet_lower_eq L H hd
  have hu : circleSet D.upper = circleSet (upperCircle L H) := circleSet_upper_eq L H hd
  have hreg : ∀ p ∉ circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H),
      ∀ p' ∈ connectedComponentIn
        (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ p, f p' = f p :=
    hl ▸ hu ▸ hreg'
  have he₁ : IsPieceOf L (left L H) (circleSet D.lower) (circleSet D.upper) :=
    hl ▸ hu ▸ isPieceOf_left L H
  have he₂ : IsPieceOf H (right L H) (circleSet D.lower) (circleSet D.upper) :=
    hl ▸ hu ▸ isPieceOf_right L H
  obtain ⟨hb₁, hb₂⟩ := pieceDomain_baseRay L H hreg hbp
  have hP₁ : Boundedness.IsPositiveDomain L x (eL a') (pieceDomain L (left L H) f) :=
    he₁.isPositiveDomain (D := D) hreg' (fun p hp => left_mem_points_iff L H hd z hz hp)
      (fun p hp => left_mem_points_iff L H hd w hw hp) hpos hb₁ hK
  have hP₂ : Boundedness.IsPositiveDomain H y y' (pieceDomain H (right L H) f) :=
    he₂.isPositiveDomain (D := D) hreg' (fun p hp => right_mem_points_iff L H hd z hz hp)
      (fun p hp => right_mem_points_iff L H hd w hw hp) hpos hb₂ hK
  obtain ⟨⟨a, rfl⟩, h0⟩ := hL x a' _ hP₁
  refine ⟨a, y, hz, hxy, hP₁, hP₂, h0, fun j => ?_, fun r hr θ j hj => ?_⟩
  · rw [← Fin.rev_rev j, pieceDomain_sectorPoint_rev L H hreg]
    exact h0 _
  · rw [apply_neck L H hreg hr hj]
    exact h0 _

/-- In particular it starts at one of the numbered pairs. -/
theorem IsShielded.mem_range {A : Type} {eL : A → L.Generator} (hL : IsShielded L eL)
    {e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (gluedBased L H).Generator}
    (he : ∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) {z : (gluedBased L H).Generator}
    {q : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2}}
    {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) z.1 (e q).1}
    {f : GluedSurface L H → ℤ}
    (hf : IsDomain (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) φ f)
    (hpos : ∀ p ∉ circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper, 0 ≤ f p)
    (hbp : f (gluedBasepoint L H) = 0) : z ∈ range e := by
  obtain ⟨a, y, hz, hxy, -⟩ := hL.exists_pieces hf hpos hbp (he q)
  exact ⟨⟨(a, ⟨y, a, hxy⟩), hxy⟩, (he _).eq hz⟩

end FloerTheory.BorderedUniqueness

end
