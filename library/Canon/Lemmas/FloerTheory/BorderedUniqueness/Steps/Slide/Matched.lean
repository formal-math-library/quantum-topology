/-
The partners and pairs of a thin slide of upper circles on a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# Thin slides, matched

Let `b` be upper circles of the lower ones of a based diagram and `c` further upper circles, as
the thin family of a slide of `b`.  The generators with `b` have partners with `c` and the other
generators with `c` are pairs, all on the lower circles of crossings with `b` and near them.  The
slide is matched when near the complex structure partners have one rigid triangle through a point
of both tori, the pairs count one, and the non-negative domains of the triangles and of the discs
of `c` form no cycle along this matching.

## Main definitions

* `FloerTheory.BorderedUniqueness.Slide.SlideArrow`: the non-negative domains between partners.
* `FloerTheory.BorderedUniqueness.Slide.IsThinMatched`: a matched slide.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based (BasedDiagram AnalyticData MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {D : BasedDiagram} {b c : Fin D.d → Circle → D.Surface}
  {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c} {hab : CurveFamily.Crosses D.lower b}
  {hac : CurveFamily.Crosses D.lower c} {E : Type}

/-- The generators of the lower circles with the circles `b`. -/
abbrev CoreGenerator (hb : IsDiagramFamily D b) (hab : CurveFamily.Crosses D.lower b) : Type :=
  (withCircles (isDiagramFamily_lower D) hb hab).Generator

variable (e : CoreGenerator hb hab ⊕ (E ⊕ E) ≃ CoreGenerator hc hac)
  (θ : SymmetricProductSpace D.Surface D.d)

/-- A non-negative domain that vanishes at the basepoints: of triangles through `θ` from a
generator to a target other than its own, or of discs of `c` from the first of a pair to a target
other than its second. -/
def SlideArrow (p q : CoreGenerator hb hab ⊕ E) : Prop :=
  p ≠ q ∧ ∃ f : D.Surface → ℤ,
    ((∃ x, p = .inl x ∧
        HS.IsTriangleDomain D.lower b c x.1 θ (e (Sum.map id Sum.inr q)).1 f) ∨
      ∃ i φ, p = .inr i ∧
        IsDomain (range ∘ D.lower) (range ∘ c) (x := (e (.inr (.inl i))).1)
          (y := (e (Sum.map id Sum.inr q)).1) φ f) ∧
    (∀ u ∈ range D.w, f u = 0) ∧
    ∀ u ∈ (univ \ (circleSet D.lower ∪ circleSet b)) \ circleSet c, 0 ≤ f u

/-- **A matched thin slide** from the circles `b` to the circles `c`. -/
structure IsThinMatched (hbc : CurveFamily.Crosses b c)
    (h3 : circleSet D.lower ∩ circleSet b ∩ circleSet c = ∅)
    (U : D.Surface → Set D.Surface) : Prop where
  /-- The point through which the triangles go is on both tori. -/
  top : θ ∈ torus (range ∘ b) ∧ θ ∈ torus (range ∘ c)
  /-- The triple is admissible. -/
  admissible : (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).IsAdmissible
  /-- Both ends of every match lie near crossings with `b`, on the same lower circles. -/
  near : ∀ i : CoreGenerator hb hab ⊕ E, ∃ p y y' : Fin D.d → D.Surface,
    (∀ k, p k ∈ range (D.lower k) ∩ circleSet b ∧ y k ∈ range (D.lower k) ∩ U (p k) ∧
      y' k ∈ range (D.lower k) ∩ U (p k)) ∧
    (Sum.elim (fun x => x.1) (fun m => (e (.inr (.inl m))).1) i : SymmetricProductSpace _ _) =
      SymmetricProductSpace.mk y ∧
    (e (Sum.map id Sum.inr i)).1 = SymmetricProductSpace.mk y' ∧
    ∀ x, i = .inl x → y = p
  /-- One triangle at each pair of partners, along families tending to the structure. -/
  units : ∀ Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3),
    ∀ T : ℝ, 1 ≤ T →
    ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ D.lower) (range ∘ b) (range ∘ c)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, ∀ x : CoreGenerator hb hab,
          (rigidTriangles (range ∘ D.lower) (range ∘ b) (range ∘ c) D.w
            (L n) x.1 θ (e (.inl x)).1).ncard = 1
  /-- The pairs count one modulo two. -/
  unitsPair : ∀ A : AnalyticData (withCircles (isDiagramFamily_lower D) hc hac),
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ i, hatMatrix (withCircles (isDiagramFamily_lower D) hc hac) J (e (.inr (.inl i)))
        (e (.inr (.inr i))) = 1
  /-- No cycle. -/
  acyclic : ∀ p, ¬ Relation.TransGen (SlideArrow e θ) p p

end FloerTheory.BorderedUniqueness.Slide

end
