/-
The partners and pairs of a slide of lower circles on a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.WaveTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# Slides of lower circles, matched

Let `G` be bands about the lower circles of a based diagram, `v` a wave of them and `c` further
lower circles, as the band sum of a slide.  The generators of the upper circles with the lower
circles have partners with the wave and with `c`, and the other generators with `c` are pairs.
The slide back to the lower circles is two maps, through the zeros of the wave at `π` from `c` to
the wave and through those at `0` from the wave to the lower circles.  It is matched when near the
complex structure partners have one rigid triangle each, the pairs count one, and the non-negative
domains of these triangles and of the discs of `c` into the second of a pair form no cycle along
this matching.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.halfTurnPoint`, `startPoint`: the two zeros.
* `FloerTheory.BorderedUniqueness.Lower.SlideStep`: the non-negative domains between partners.
* `FloerTheory.BorderedUniqueness.Lower.IsSlideMatched`: a matched slide.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (bandCurve)
open FloerAnalysis.HS (IsTriangleDomain)
open FarFloer.Based (BasedDiagram AnalyticData MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram}

/-- The zero at `π` in every band. -/
def halfTurnPoint (G : Fin D.d → ℝ × ℝ → D.Surface) : SymmetricProductSpace D.Surface D.d :=
  SymmetricProductSpace.mk fun k => G k (π, 0)

/-- The zero at `0` in every band. -/
def startPoint (G : Fin D.d → ℝ × ℝ → D.Surface) : SymmetricProductSpace D.Surface D.d :=
  SymmetricProductSpace.mk fun k => G k (0, 0)

/-- A function is non-negative off three families and vanishes at the basepoints. -/
def IsFreeNonneg (a b c : Fin D.d → Circle → D.Surface) (f : D.Surface → ℤ) : Prop :=
  (∀ u ∈ range D.w, f u = 0) ∧
    ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u

variable {G : Fin D.d → ℝ × ℝ → D.Surface} {v : ℝ × ℝ} {c : Fin D.d → Circle → D.Surface}
  (hM : IsDiagramFamily D (bandCurve G v)) (hc : IsDiagramFamily D c)
  (hMβ : CurveFamily.Crosses (bandCurve G v) D.upper) (hcβ : CurveFamily.Crosses c D.upper)
  {E : Type}

/-- The generators of the upper circles with the wave. -/
abbrev WaveGenerator : Type := (withCircles hM (isDiagramFamily_upper D) hMβ).Generator

/-- The generators of the upper circles with the circles `c`. -/
abbrev SlidGenerator : Type := (withCircles hc (isDiagramFamily_upper D) hcβ).Generator

variable {hM hc hMβ hcβ} (σ : D.Generator ≃ WaveGenerator hM hMβ)
  (e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ)

/-- A non-negative domain off the basepoints: of the first triangles from a partner or the first
of a pair to a partner other than its own, of the second triangles from the partner of a generator
to another generator, or of the discs of `c` from a partner or the first of a pair to the second
of another pair. -/
def SlideStep (p q : D.Generator ⊕ E) : Prop :=
  p ≠ q ∧
    ((∃ x' f, q = .inl x' ∧
        IsTriangleDomain (bandCurve G v) c D.upper (halfTurnPoint G)
          (e (Sum.map id Sum.inl p)).1 (σ x').1 f ∧
        IsFreeNonneg (bandCurve G v) c D.upper f) ∨
      (∃ x x' f, p = .inl x ∧ q = .inl x' ∧
        IsTriangleDomain D.lower (bandCurve G v) D.upper (startPoint G) (σ x).1 x'.1 f ∧
        IsFreeNonneg D.lower (bandCurve G v) D.upper f) ∨
      ∃ i φ f, q = .inr i ∧
        IsDomain (range ∘ c) (range ∘ D.upper) (x := (e (Sum.map id Sum.inl p)).1)
          (y := (e (.inr (.inr i))).1) φ f ∧
        IsFreeNonneg c c D.upper f)

/-- The generators with the wave are near those with the lower circles on the same circles, and
those with `c` are these and the pairs that have a point on the copy at height `η` of the circle
`j` and one on `j`, near two crossings of it, the first of a pair at the greater angle on the
copy. -/
structure IsSlidePartners (U : D.Surface → Set D.Surface) (s j : Fin D.d) (w₀ η : ℝ) : Prop where
  /-- The partners. -/
  partner : ∀ x, (e (.inl x)).1 = x.1 ∧
    ∃ (π' : Equiv.Perm (Fin D.d)) (p y : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk p ∧ (σ x).1 = SymmetricProductSpace.mk y ∧
      ∀ k, p k ∈ range (D.lower k) ∩ range (D.upper (π' k)) ∧
        y k ∈ range (bandCurve G v k) ∩ range (D.upper (π' k)) ∩ U (p k)
  /-- The pairs: `u` and `u'` are the angles on the copy near those of the crossings `w`, `w'`. -/
  pair : ∀ i, ∃ (w w' u u' : ℝ) (p : Fin D.d → D.Surface),
    w₀ < w ∧ w < w' ∧ w' < w₀ + 2 * π ∧
    u ∈ Ioo w₀ (w₀ + 2 * π) ∧ u' ∈ Ioo w₀ (w₀ + 2 * π) ∧
    (∀ m, G j (w, 0) ∈ range (D.upper m) → G j (u, η) ∈ range (D.upper m)) ∧
    (∀ m, G j (w', 0) ∈ range (D.upper m) → G j (u', η) ∈ range (D.upper m)) ∧
    G j (w, 0) ∈ circleSet D.upper ∧ G j (w', 0) ∈ circleSet D.upper ∧
    G j (u, η) ∈ U (G j (w, 0)) ∧ G j (u', η) ∈ U (G j (w', 0)) ∧
    (∀ k, k ≠ s → k ≠ j → p k ∈ range (D.lower k) ∩ circleSet D.upper) ∧
    (e (.inr (.inl i))).1 =
      SymmetricProductSpace.mk (update (update p s (G j (u', η))) j (G j (w, 0))) ∧
    (e (.inr (.inr i))).1 =
      SymmetricProductSpace.mk (update (update p s (G j (u, η))) j (G j (w', 0)))

/-- **A matched slide** back through the wave `v` from the circles `c`. -/
structure IsSlideMatched (hMc : CurveFamily.Crosses (bandCurve G v) c)
    (hlM : CurveFamily.Crosses D.lower (bandCurve G v))
    (hlu : CurveFamily.Crosses D.lower D.upper)
    (h₁ : circleSet (bandCurve G v) ∩ circleSet c ∩ circleSet D.upper = ∅)
    (h₂ : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet D.upper = ∅) : Prop where
  /-- One first triangle at each pair of partners, along families tending to the structure. -/
  units_fst : ∀ Δ : MultiAnalyticData
      (withTriple hM hc (isDiagramFamily_upper D) hMc hcβ hMβ h₁),
    ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ T : ℝ, 1 ≤ T →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ bandCurve G v) (range ∘ c) (range ∘ D.upper)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, ∀ x : D.Generator,
          (rigidTriangles (range ∘ bandCurve G v) (range ∘ c) (range ∘ D.upper) D.w
            (L n) (halfTurnPoint G) (e (.inl x)).1 (σ x).1).ncard = 1
  /-- One second triangle at each pair of partners. -/
  units_snd : ∀ Δ : MultiAnalyticData
      (withTriple (isDiagramFamily_lower D) hM (isDiagramFamily_upper D) hlM hMβ hlu h₂),
    ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ T : ℝ, 1 ≤ T →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ D.upper)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, ∀ x : D.Generator,
          (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ D.upper) D.w
            (L n) (startPoint G) (σ x).1 x.1).ncard = 1
  /-- The pairs count one modulo two. -/
  units_pair : ∀ A : AnalyticData (withCircles hc (isDiagramFamily_upper D) hcβ),
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ i, hatMatrix (withCircles hc (isDiagramFamily_upper D) hcβ) J (e (.inr (.inl i)))
        (e (.inr (.inr i))) = 1
  /-- No cycle. -/
  acyclic : ∀ p, ¬ Relation.TransGen (SlideStep σ e) p p

end FloerTheory.BorderedUniqueness.Lower

end
