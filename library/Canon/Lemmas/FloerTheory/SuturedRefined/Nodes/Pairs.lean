/-
Pairs of circle families of a based diagram that keep off the cap.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Signs.Finger.StepMoves

/-!
# Pairs of families inside the surface of a sutured diagram

On a capped surface the sutured diagram lives off the cap, a connected closed set `X` that holds
the basepoint.  A pair of families is inner when it is an admissible diagram whose circles miss
`X`.  A relation of pairs can be traced through inner moves when it is symmetric, transitive and
blind to parametrisations; the small moves are translates by the sine and fingers at tangencies,
in bands off `X` and a witness.  Moves of the lower circles are those of the interchanged pairs.

## Main definitions

* `FarFloer.Sutured.Nodes.IsInnerPair`: admissible pairs off `X`.
* `FarFloer.Sutured.Nodes.IsInnerMoveRelation`: relations that can be traced through moves.
* `FarFloer.Sutured.Nodes.IsInnerTranslateInvariant`, `IsInnerFingerInvariant`: the small moves.
* `FarFloer.Sutured.Nodes.IsInnerMove`: a move of one family off `X` and a witness.
-/

noncomputable section

open Set Filter HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness IsBandFamily bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isAdmissible_withCircles)
open scoped Manifold ContDiff Topology

namespace FarFloer.Sutured.Nodes

/-- Two families of circles on the surface of a based diagram. -/
abbrev CirclePair (D : BasedDiagram) : Type :=
  (Fin D.d → Circle → D.Surface) × (Fin D.d → Circle → D.Surface)

/-- The pair `p` is an admissible diagram with the basepoints of `D` whose circles miss `X`. -/
structure IsInnerPair (D : BasedDiagram) (X : Set D.Surface) (p : CirclePair D) : Prop where
  lower : IsDiagramFamily D p.1
  upper : IsDiagramFamily D p.2
  crosses : CurveFamily.Crosses p.1 p.2
  disjoint : Disjoint X (circleSet p.1 ∪ circleSet p.2)
  admissible : (withCircles lower upper crosses).IsAdmissible

variable {D : BasedDiagram} {X : Set D.Surface} {R : CirclePair D → CirclePair D → Prop}
  {a c : Fin D.d → Circle → D.Surface}

/-- The interchanged pair is inner. -/
theorem IsInnerPair.swap {p : CirclePair D} (h : IsInnerPair D X p) :
    IsInnerPair D X p.swap :=
  ⟨h.upper, h.lower, MOV.crosses_symm h.crosses, union_comm (circleSet p.1) _ ▸ h.disjoint,
    Based.BasedDiagram.isAdmissible_dual h.admissible⟩

/-- A witness makes crossing families off `X` an inner pair. -/
theorem IsInnerPair.of_witness (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c) (hXa : Disjoint X (circleSet a))
    (hXc : Disjoint X (circleSet c)) {Q : Set D.Surface}
    (h : IsCircleWitness (range D.w) Q a c) : IsInnerPair D X (a, c) :=
  ⟨ha, hc, hx, disjoint_union_right.2 ⟨hXa, hXc⟩, isAdmissible_withCircles ha hc hx h⟩

/-- An inner pair has a finite witness. -/
theorem IsInnerPair.exists_witness {p : CirclePair D} (h : IsInnerPair D X p) :
    ∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q p.1 p.2 :=
  Based.exists_isCircleWitness (D := withCircles h.lower h.upper h.crosses) h.admissible

/-- A relation of pairs that can be traced through inner moves: it is symmetric and transitive,
and it holds between inner pairs with the same circles as point sets. -/
structure IsInnerMoveRelation (X : Set D.Surface) (R : CirclePair D → CirclePair D → Prop) :
    Prop where
  /-- Symmetry. -/
  symm : ∀ {p q}, R p q → R q p
  /-- Transitivity. -/
  trans : ∀ {p q s}, R p q → R q s → R p s
  /-- Parametrisations and numberings do not matter. -/
  range_eq : ∀ {p q}, IsInnerPair D X p → IsInnerPair D X q →
    range (range ∘ p.1) = range (range ∘ q.1) → range (range ∘ p.2) = range (range ∘ q.2) → R p q

/-- The relation of the interchanged pairs. -/
abbrev swapRel (R : CirclePair D → CirclePair D → Prop) : CirclePair D → CirclePair D → Prop :=
  fun p q => R p.swap q.swap

/-- The relation of the interchanged pairs can be traced as well. -/
theorem IsInnerMoveRelation.swap (hR : IsInnerMoveRelation X R) :
    IsInnerMoveRelation X (swapRel R) :=
  ⟨fun h => hR.symm h, fun h h' => hR.trans h h',
    fun hp hq h₁ h₂ => hR.range_eq hp.swap hq.swap h₂ h₁⟩

/-- `R` holds from upper circles, the cores of bands off `X` and a witness, to their small
translates by the sine. -/
def IsInnerTranslateInvariant (X : Set D.Surface) (R : CirclePair D → CirclePair D → Prop) :
    Prop :=
  ∀ (a : Fin D.d → Circle → D.Surface) (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface),
    IsInnerPair D X (a, bandCurve G 0) → Q.Finite →
    IsCircleWitness (range D.w) Q a (bandCurve G 0) → IsBandFamily (X ∪ Q) G →
    (∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet a) →
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), IsInnerPair D X (a, bandCurve G (c, 0)) →
      R (a, bandCurve G 0) (a, bandCurve G (c, 0))

/-- `R` holds across small fingers at a tangency of cores off `X` and a witness. -/
def IsInnerFingerInvariant (X : Set D.Surface) (R : CirclePair D → CirclePair D → Prop) : Prop :=
  ∀ (a : Fin D.d → Circle → D.Surface) (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface)
    (s : ℝ) (i₀ : Fin D.d) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ),
    IsDiagramFamily D a → IsDiagramFamily D (bandCurve G 0) →
    Disjoint X (circleSet a ∪ circleSet (bandCurve G 0)) → Q.Finite →
    IsCircleWitness (range D.w) Q a (bandCurve G 0) → IsBandFamily (X ∪ Q) G →
    Signs.IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ →
    ∀ᶠ c in 𝓝[>] (0 : ℝ), IsInnerPair D X (a, bandCurve G (-(c * s), 0)) →
      IsInnerPair D X (a, bandCurve G (c * s, 0)) →
      R (a, bandCurve G (-(c * s), 0)) (a, bandCurve G (c * s, 0))

/-- An *inner move* of `c` to `c'` with `a` fixed keeps off `X` and some finite witness of `a`
and `c`. -/
def IsInnerMove (X : Set D.Surface) (a c c' : Fin D.d → Circle → D.Surface) : Prop :=
  ∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q a c ∧
    IsSmoothCircleIsotopy (X ∪ Q) c c'

end FarFloer.Sutured.Nodes
