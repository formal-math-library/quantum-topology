/-
The shared setting for curves with a moving boundary in a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.Strips.Setup
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Twist

/-!
# The setting for twisted curves

An isotopy of the β-circles of a bordered diagram is carried by a twist `T`, a family of
diffeomorphisms of the surface indexed by the strip.  A twisted curve is a pair `(u, v)` that obeys
the fixed boundary conditions of the diagram and for which `q ↦ T (v q) (u q)` is holomorphic: this
map has the moving boundary conditions.  For the twist that does nothing these are the curves of
the diagram, for one that does not depend on the height those of the diagram with moved circles.
All notions bear the names of the untwisted ones.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram`: a bordered diagram with a twist.
* `BorderedFloer.Isotopy.IsCurveData`, `BorderedFloer.Isotopy.IsSimpleCurve`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsCurve`: twisted curves, with any double points, with
  finitely many, and embedded.
* `BorderedFloer.Isotopy.TwistedDiagram.IsDomain`: the multiplicities of a twisted curve.
* `BorderedFloer.Isotopy.tautMaps`: the tautological maps of the embedded curves of a class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

/-- A bordered diagram with a twist of its surface, such that each of the two sets of curves
together with the support of the twist has a connected complement, and the β-circles moved far down
do not cross the α-curves in the support. -/
structure TwistedDiagram {k : ℕ} (Z : PointedMatchedCircle k) : Type 1 extends
    AnalyticBorderedDiagram Z where
  /-- The twist. -/
  twist : Twist toAnalyticBorderedDiagram
  /-- The complements of the two sets of curves and of the support are connected. -/
  connected_support :
    IsConnected (toAnalyticBorderedDiagram.alphaSet ∪ twist.support)ᶜ ∧
      IsConnected ({puncture} ∪ toAnalyticBorderedDiagram.betaSet ∪ twist.support)ᶜ
  /-- The crossings of the circles moved far down lie off the support. -/
  free_below : ∀ a ∈ toAnalyticBorderedDiagram.alphaSet,
    a ∈ twist.bot 0 '' toAnalyticBorderedDiagram.betaSet → a ∉ twist.support

variable {k : ℕ} {Z : PointedMatchedCircle k}

instance : Coe (TwistedDiagram Z) (AnalyticBorderedDiagram Z) :=
  ⟨TwistedDiagram.toAnalyticBorderedDiagram⟩

/-- A shift does not change the twist far down. -/
theorem Twist.bot_shift {H : AnalyticBorderedDiagram Z} (T : Twist H) (r : ℝ) (z : ℂ) :
    (T.shift r).bot z = T.bot z := by
  refine T.apply_eq_of_re_eq (by simp) (.inr ⟨?_, by simp⟩)
  simpa [shift] using (by linarith [neg_abs_le r] : -|r| + -T.height - r ≤ -T.height)

namespace TwistedDiagram

variable (H : TwistedDiagram Z)

/-- The diagram with the twist moved up by `r`. -/
@[reducible] def shift (r : ℝ) : TwistedDiagram Z where
  toAnalyticBorderedDiagram := H.toAnalyticBorderedDiagram
  twist := H.twist.shift r
  connected_support := H.connected_support
  free_below a ha hb := H.free_below a ha (by rwa [← H.twist.bot_shift r])

/-- The diagram with the static twist far down. -/
@[reducible] def bot : TwistedDiagram Z where
  toAnalyticBorderedDiagram := H.toAnalyticBorderedDiagram
  twist := H.twist.bot
  connected_support := H.connected_support
  free_below a ha hb := H.free_below a ha (by simpa [Twist.bot, Twist.slice] using hb)

/-- The diagram with no twist. -/
@[reducible] def top : TwistedDiagram Z where
  toAnalyticBorderedDiagram := H.toAnalyticBorderedDiagram
  twist := Twist.refl _
  connected_support := by
    refine ⟨?_, ?_⟩
    · show IsConnected (_ ∪ ∅)ᶜ
      rw [union_empty]
      exact H.connected.1
    · show IsConnected (_ ∪ ∅)ᶜ
      rw [union_empty]
      exact H.connected.2
  free_below _ _ _ := notMem_empty _

variable {H}

/-- A crossing that the twist fixes far down lies off its support. -/
theorem notMem_support {a : H.Surface} (hα : a ∈ H.alphaSet) (hβ : a ∈ H.betaSet)
    (h : H.twist.bot 0 a = a) : a ∉ H.twist.support :=
  H.free_below a hα ⟨a, hβ, h⟩

end TwistedDiagram

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

variable (H) in
/-- The data of a twisted curve with neither embeddedness nor immersion asked for: those of a curve
of the diagram, but for the equation, which is that of the twisted map `q ↦ T (v q) (u q)`. -/
structure IsCurveData (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop where
  /-- The source with its punctures filled in is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- Finitely many punctures of three kinds, on the boundary. -/
  punctures : (Pm ∪ Pp ∪ E).Finite ∧ Pm ∪ Pp ∪ E ⊆ (𝓡∂ 2).boundary X ∧
    Disjoint Pm Pp ∧ Disjoint (Pm ∪ Pp) E
  /-- The projections are continuous. -/
  continuous : Continuous u ∧ ContinuousOn v (Pm ∪ Pp)ᶜ
  /-- Inside, the twisted map is holomorphic. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    let U := fun z => H.twist ((v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
      ((u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
    let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))
  /-- The curve lies over the strip. -/
  strip : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ E
  /-- Properness at the punctures at `∓∞`. -/
  tendsto : (∀ q ∈ Pm, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ Pp, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- The asymptotic generators. -/
  asymptotic : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1
  /-- Near them the twist does nothing far down and far up. -/
  fixed : (∀ q ∈ Pm, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.bot z a = a) ∧
    ∀ q ∈ Pp, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.top z a = a
  /-- The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  branchedCover : (∀ q, (connectedComponent q ∩ Pm).Nonempty) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus
  /-- Strong boundary monotonicity. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
    ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
      u q ∈ range (H.arc i)}.Subsingleton
  /-- The ray of the basepoint is not met. -/
  avoids : ∀ q, u q ∉ H.baseRay
  /-- The chords at east infinity, set by set at increasing heights. -/
  chords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
    StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
      ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2

variable (H) in
/-- A twisted curve that may fail to be immersed inside and may have finitely many double
points. -/
structure IsSimpleCurve (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop extends IsCurveData H J x y ρs Pm Pp E u v where
  /-- There are finitely many double points. -/
  simple : {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
    u q.1 = u q.2 ∧ v q.1 = v q.2}.Finite

variable (H) in
/-- An embedded twisted curve, as `AnalyticBorderedDiagram.IsEmbeddedCurve` but for the equation,
which is that of the twisted map. -/
structure TwistedDiagram.IsCurve (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop where
  /-- The source with its punctures filled in is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- Finitely many punctures of three kinds, on the boundary. -/
  punctures : (Pm ∪ Pp ∪ E).Finite ∧ Pm ∪ Pp ∪ E ⊆ (𝓡∂ 2).boundary X ∧
    Disjoint Pm Pp ∧ Disjoint (Pm ∪ Pp) E
  /-- The projections are continuous. -/
  continuous : Continuous u ∧ ContinuousOn v (Pm ∪ Pp)ᶜ
  /-- Inside, the twisted map is holomorphic, and with the projection to the strip immersed. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    let U := fun z => H.twist ((v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
      ((u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
    let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ) : ℂ) ≠ 0 ∨ deriv W z ≠ 0)
  /-- The curve lies over the strip. -/
  strip : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ E
  /-- Properness at the punctures at `∓∞`. -/
  tendsto : (∀ q ∈ Pm, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ Pp, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- The asymptotic generators. -/
  asymptotic : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1
  /-- Near them the twist does nothing far down and far up. -/
  fixed : (∀ q ∈ Pm, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.bot z a = a) ∧
    ∀ q ∈ Pp, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.top z a = a
  /-- The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  branchedCover : (∀ q, (connectedComponent q ∩ Pm).Nonempty) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus
  /-- Strong boundary monotonicity. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
    ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
      u q ∈ range (H.arc i)}.Subsingleton
  /-- The ray of the basepoint is not met. -/
  avoids : ∀ q, u q ∉ H.baseRay
  /-- The curve is embedded. -/
  embedded : InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ
  /-- No set of chords is empty. -/
  nonempty_chords : ∀ ρ ∈ ρs, ρ.Nonempty
  /-- The chords at east infinity, set by set at increasing heights. -/
  chords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
    StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
      ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- An embedded curve is a simple curve without double points. -/
theorem isSimpleCurve_of_isCurve (h : H.IsCurve J x y ρs Pm Pp E u v) :
    IsSimpleCurve H J x y ρs Pm Pp E u v where
  source := h.source
  punctures := h.punctures
  continuous := h.continuous
  holomorphic e he :=
    ⟨(h.holomorphic e he).1, (h.holomorphic e he).2.1,
      fun z hz => ((h.holomorphic e he).2.2 z hz).1⟩
  strip := h.strip
  boundary := h.boundary
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := h.tendsto
  asymptotic := h.asymptotic
  fixed := h.fixed
  branchedCover := h.branchedCover
  monotone := h.monotone
  avoids := h.avoids
  simple := by
    refine finite_empty.subset ?_
    rintro q ⟨hne, h1, h2, hu, hv⟩
    exact hne (h.embedded h1 h2 (Prod.ext hu hv))
  chords := h.chords

variable (H) in
/-- The multiplicities of the domain of a twisted curve: off the curves of the diagram the windings
of its tautological map. -/
def TwistedDiagram.IsDomain (Pm Pp : Set X) (u : X → H.Surface) (v : X → ℂ)
    (n : H.Surface → ℤ) : Prop :=
  ∃ w, Strips.IsTautological (H : AnalyticBorderedDiagram Z) Pm Pp u v w ∧
    ∀ a ∉ H.alphaSet ∪ H.betaSet, FloerAnalysis.HasWindingAt a w (n a)

variable (H) in
/-- The tautological maps of the embedded twisted curves of a class. -/
def tautMaps (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
  {w | (∀ a ∉ H.alphaSet ∪ H.betaSet, FloerAnalysis.HasWindingAt a w (n a)) ∧
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      H.IsCurve J x y ρs Pm Pp E u v ∧
        Strips.IsTautological (H : AnalyticBorderedDiagram Z) Pm Pp u v w}

end BorderedFloer.Isotopy
