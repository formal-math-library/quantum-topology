/-
Matched fingers of based diagrams: one triangle on partners, and the pairs born at a finger.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.WaveTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# Matched fingers

On the triple of the lower circles of a based diagram and two waves of its bands a relation of
the generators of the two diagrams matches them when, near the complex structure, related
generators have one rigid triangle through the top of the waves, along families of any
corner size.  A finger from one wave to another is a birth when the generators of the second are
partners of those of the first and pairs, the partners are matched in either order, the pairs
count one, and the non-negative domains form no cycle along this matching, read as a birth from
the first wave or as a death from the second.

## Main definitions

* `FloerTheory.BorderedUniqueness.Finger.IsFingerMatched`: a matched triple.
* `FloerTheory.BorderedUniqueness.Finger.DeathArrow`: the non-negative domains of a death.
* `FloerTheory.BorderedUniqueness.Finger.IsFingerBirth`: a finger that bears pairs.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (bandCurve topPoint)
open FarFloer.Based (BasedDiagram MultiDiagram MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {D : BasedDiagram}

/-- On the triple `(lower, bandCurve G v, bandCurve G v')`: near the complex structure the
generators related by `R` have one rigid triangle through the top. -/
structure IsFingerMatched (D : BasedDiagram)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (v v' : ℝ × ℝ)
    (hb : IsDiagramFamily D (bandCurve G v)) (hc : IsDiagramFamily D (bandCurve G v'))
    (hab : CurveFamily.Crosses D.lower (bandCurve G v))
    (hac : CurveFamily.Crosses D.lower (bandCurve G v'))
    (hbc : CurveFamily.Crosses (bandCurve G v) (bandCurve G v'))
    (h3 : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop) :
    Prop where
  units : ∀ Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3),
    ∀ T : ℝ, 1 ≤ T →
    ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v')
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, ∀ (x : (withCircles (isDiagramFamily_lower D) hb hab).Generator)
          (y : (withCircles (isDiagramFamily_lower D) hc hac).Generator), R x.1 y.1 →
          (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v') D.w
            (L n) x.1 (SymmetricProductSpace.mk (topPoint G v v')) y.1).ncard = 1
  generic : ∀ Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3),
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ D.lower) (range ∘ bandCurve G v)
            (range ∘ bandCurve G v') Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ (x : (withCircles (isDiagramFamily_lower D) hb hab).Generator)
            (y : (withCircles (isDiagramFamily_lower D) hc hac).Generator), R x.1 y.1 →
            (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v') D.w
              K x.1 (SymmetricProductSpace.mk (topPoint G v v')) y.1).ncard = 1

section Birth

open Slide (CoreGenerator SlideArrow)

variable {b c : Fin D.d → Circle → D.Surface} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses D.lower b} {hac : CurveFamily.Crosses D.lower c} {E : Type}
  (e : CoreGenerator hb hab ⊕ (E ⊕ E) ≃ CoreGenerator hc hac)
  (θ : SymmetricProductSpace D.Surface D.d)

/-- A non-negative domain that vanishes at the basepoints, against a birth from `b` to `c`: of
triangles through `θ` from a partner or the first of a pair to a generator with `b` other than its
own, or of discs of `c` from one of these to the second of another pair. -/
def DeathArrow (p q : CoreGenerator hb hab ⊕ E) : Prop :=
  p ≠ q ∧ ∃ f : D.Surface → ℤ,
    ((∃ x, q = .inl x ∧
        HS.IsTriangleDomain D.lower c b (e (Sum.map id Sum.inl p)).1 θ x.1 f) ∨
      ∃ i φ, q = .inr i ∧
        IsDomain (range ∘ D.lower) (range ∘ c) (x := (e (Sum.map id Sum.inl p)).1)
          (y := (e (.inr (.inr i))).1) φ f) ∧
    (∀ u ∈ range D.w, f u = 0) ∧
    ∀ u ∈ (univ \ (circleSet D.lower ∪ circleSet b)) \ circleSet c, 0 ≤ f u

end Birth

/-- **A finger that bears pairs** from the wave `v` to the wave `v'`, by `e`. -/
structure IsFingerBirth (D : BasedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface) (v v' : ℝ × ℝ)
    (hb : IsDiagramFamily D (bandCurve G v)) (hc : IsDiagramFamily D (bandCurve G v'))
    (hab : CurveFamily.Crosses D.lower (bandCurve G v))
    (hac : CurveFamily.Crosses D.lower (bandCurve G v')) {E : Type}
    (e : Slide.CoreGenerator hb hab ⊕ (E ⊕ E) ≃ Slide.CoreGenerator hc hac) : Prop where
  /-- Partners are matched from the first wave to the second. -/
  matched : ∀ hbc h3, IsFingerMatched D G v v' hb hc hab hac hbc h3
    fun x y => ∃ g, g.1 = x ∧ (e (.inl g)).1 = y
  /-- Partners are matched from the second wave to the first. -/
  matched_death : ∀ hcb h3, IsFingerMatched D G v' v hc hb hac hab hcb h3
    fun y x => ∃ g, g.1 = x ∧ (e (.inl g)).1 = y
  /-- The pairs count one modulo two. -/
  unitsPair : ∀ A : FarFloer.Based.AnalyticData (withCircles (isDiagramFamily_lower D) hc hac),
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ i, hatMatrix (withCircles (isDiagramFamily_lower D) hc hac) J (e (.inr (.inl i)))
        (e (.inr (.inr i))) = 1
  /-- No cycle as a birth. -/
  acyclic : ∀ θ p, ¬ Relation.TransGen (Slide.SlideArrow e θ) p p
  /-- No cycle as a death. -/
  acyclic_death : ∀ θ p, ¬ Relation.TransGen (DeathArrow e θ) p p

end FloerTheory.BorderedUniqueness.Finger

end
