/-
The laws of a degree of generators under the moves of pointed diagrams.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.HS.SlideTopCorners
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Shift
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws.Basic

/-!
# Degrees that the moves keep

A rational degree of the generators of pointed diagrams with one basepoint is kept by the moves
when, at generators all whose classes to themselves have `μ = 2 n`, it has the differences
`μ - 2 n` of the classes, is carried by pointed diffeomorphisms and stabilisations, changes its
sign when the two systems are interchanged, and a class of triangles through the top of a short
step or of a slide from `x` to `y`, of index `μ` and multiplicity `n`, has
`δ y - δ x = -(μ - 2 n)`, the degree of the map of a product cobordism.  These are the hypotheses
under which `HF⁺` with this degree is an invariant.

## Main definitions

* `FloerTheory.AbsoluteGrading.HasTriangle D a b c x θ y μ n`: a class of triangles with index `μ`
  and multiplicity `n`.
* `FloerTheory.AbsoluteGrading.IsMoveDegree δ`: the laws.

## Main results

* `FloerTheory.AbsoluteGrading.IsMoveDegree.sub_eq`: the differences on a graded set.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The relative degree of a diagram is a degree law on every set. -/
theorem isDegreeLaw_setDegree (D : PointedDiagram) (S : Set D.Generator) :
    IsDegreeLaw (setDegree D S) where
  refl x := D.hasDegreeDifference_self x.1
  symm _ _ _ h := h.symm
  trans _ _ _ _ _ h h' := h.trans h'

/-- A class of triangles from `x` and `θ` to `y` of index `μ` and multiplicity `n`. -/
def HasTriangle (D : PointedDiagram) (a b c : Fin D.d → Circle → D.Surface)
    (x θ y : SymmetricProductSpace D.Surface D.d) (μ n : ℤ) : Prop :=
  ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y,
    IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ∧
      ∀ i, IsTriangleMultiplicity (D.w i) ψ n

/-- The degree is kept by the moves of pointed diagrams with one basepoint, at generators with
torsion. -/
structure IsMoveDegree (δ : PointedDegree) : Prop where
  /-- It has the differences of the relative degree. -/
  classes : ∀ (E : PointedDiagram), E.k = 1 → ∀ (x y : E.Generator) (m : ℤ),
    IsTorsionAt E x → E.HasDegreeDifference x y m → δ E x - δ E y = m
  /-- It is carried by pointed diffeomorphisms. -/
  diffeomorphism : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
    E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
      (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
      y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
      δ E' y = δ E x
  /-- Interchanging the two systems changes its sign. -/
  dual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
    IsTorsionAt E (Duality.dualGenerator E x) →
      δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x)
  /-- Triangles through the top crossings of a short step have the degree of a product. -/
  step : ∀ (D : PointedDiagram) {a c c' : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a c')
    (G : Fin D.d → ℝ × ℝ → D.Surface), D.k = 1 → IsBandFamily (range D.w) G →
    (∀ i, range (c i) = range fun t => G i (t, 0)) →
    (∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t)) →
    (∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a) →
    ∀ (x : (withCircles ha hc hx).Generator) (y : (withCircles ha hc' hx').Generator) (μ n : ℤ),
      IsTorsionAt (withCircles ha hc hx) x → HasTriangle D a c c' x.1
        (SymmetricProductSpace.mk (topPoint G 0 ((1 / 4 : ℝ), (0 : ℝ)))) y.1 μ n →
      δ (withCircles ha hc' hx') y - δ (withCircles ha hc hx) x = -((μ - 2 * n : ℤ) : ℚ)
  /-- Triangles through the top corners of a slide model have the degree of a product. -/
  slide : ∀ (D : PointedDiagram) {a₀ c₀ : Fin D.d → Circle → D.Surface}
    (ha₀ : IsDiagramFamily D a₀) (hc₀ : IsDiagramFamily D c₀) (hx₀ : CurveFamily.Crosses a₀ c₀)
    {K : Set D.Surface} (B : HS.SlideBase (withCircles ha₀ hc₀ hx₀) K) (η : ℝ)
    (a : Fin D.d → Circle → D.Surface) (top : Fin D.d → D.Surface)
    (hG : ∀ i, IsDiagramFamily D (B.families a η i))
    (hX : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)),
    D.k = 1 → range D.w ⊆ K → η ∈ Ioc (0 : ℝ) (1 / 16) → B.IsTopCorners top →
    (∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (B.slidFamily k) = ∅) →
    (∃ c c', IsDiagramFamily D c ∧ IsDiagramFamily D c' ∧
      IsSmoothCircleIsotopy (range D.w) c B.coreCurve ∧ IsSmoothHandleslide (range D.w) c c' ∧
      IsSmoothCircleIsotopy (range D.w) c' B.slidFamily) →
    ∀ (x : (withCircles (hG 0) (hG 1) (hX 0 1 (by decide))).Generator)
      (y : (withCircles (hG 0) (hG 2) (hX 0 2 (by decide))).Generator) (μ n : ℤ),
      IsTorsionAt (withCircles (hG 0) (hG 1) (hX 0 1 (by decide))) x →
      HasTriangle D a B.coreCurve B.slidFamily x.1 (SymmetricProductSpace.mk top) y.1 μ n →
      δ (withCircles (hG 0) (hG 2) (hX 0 2 (by decide))) y -
        δ (withCircles (hG 0) (hG 1) (hX 0 1 (by decide))) x = -((μ - 2 * n : ℤ) : ℚ)
  /-- Stabilisations next to the basepoint keep it. -/
  stabilisation : ∀ (E E' : PointedDiagram) (p : E.Surface)
    (f : OpenPartialHomeomorph E.Surface E'.Surface), E.k = 1 →
    PointedDiagram.IsStabilisationMap E E' p f → f '' range E.w = range E'.w →
    (∃ m, p ∈ connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m)) →
    ∀ (x : E.Generator) (y : E'.Generator),
      (∀ a ∈ SymmetricProductSpace.points x.1, f a ∈ SymmetricProductSpace.points y.1) →
      IsTorsionAt E x → δ E' y = δ E x

/-- The degree on a set of generators. -/
abbrev setPotential (δ : PointedDegree) (D : PointedDiagram) (S : Set D.Generator) (x : S) : ℚ :=
  δ D x.1

/-- The differences of the degree on a graded set. -/
theorem IsMoveDegree.sub_eq {δ : PointedDegree} (hδ : IsMoveDegree δ) {D : PointedDiagram}
    (hk : D.k = 1) {S : Set D.Generator} (hS : IsGradedSet D S) (x y : S) (d : ℤ)
    (h : setDegree D S x y d) : setPotential δ D S x - setPotential δ D S y = d :=
  hδ.classes D hk x.1 y.1 d (hS.isTorsionAt x.2) h

end FloerTheory.AbsoluteGrading

end
