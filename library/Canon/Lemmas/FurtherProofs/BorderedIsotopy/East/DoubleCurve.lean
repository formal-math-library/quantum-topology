/-
The twisted curves glued at two merging sheets.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueEmbedded
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueTautological

/-!
# The twisted curves glued at two merging sheets

At a matched zero near a twisted curve with two merging sheets the glued surface with its two
projections has the boundary behaviour of a curve with the chords of the two preimages, and what the
twist makes of its sheets solves the equation of the parameter.  So it is a simple twisted curve, in
the class of the curve near it and, by the count of the ramification, an embedded one.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.eventually_isCurve_gluedCurve`: embedded curves in the
  class of the curve with the merging sheets.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis DiscBranchedCover CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [BorderedRiemannSurface X] [CompactSpace X]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The curves glued at two merging sheets.**  Near the parameter and family of an embedded
curve of index one less, every glued surface of a matched zero is with its two projections an
embedded curve in the same class with the chords which the pair resolves. -/
theorem eventually_isCurve_gluedCurve {n : H.Surface → ℤ} {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))} {t : Fin (ρs.set l τ).length → ℝ}
    {lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k))}
    {i₀ : Fin (ρs.set l τ).length} (D : DoublePair M (t i₀))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (h : H.IsCurve Js x y (ρs.set l τ) Pm Pp E u v) (hn : H.IsDomain Pm Pp u v n)
    (hV : V ∈ 𝓝 H.puncture) {A : H.Surface → ℂ} (hA : IsAngularField H A)
    (hJs : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n (ρs.set l τ) + 1)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (hp : 2 < p) (hp' : p ≠ ⊤) (ht : StrictMono t)
    (hlab : BijOn lab univ {e | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hi₀ : (i₀ : ℕ) = l) (hD : D.HasChords ρs[l] τ cs)
    (hpair : ∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b))
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsMatchedZero hv hbd a.1 a.2 →
      ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
        (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
        H.IsCurve (J a.2.1.1) x y ρs (i '' Pm) (i '' Pp) (D.gluedEast a.1 i j)
            (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) ∧
          H.IsDomain (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) n := by
  by_cases hR : D.radius ≤ 1 / 2
  swap
  · exact .of_forall fun a _ β X' _ _ f i j hg => absurd hg.radius_le hR
  have hs := isSimpleCurve_of_isCurve h
  have hmid : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := fun q hq =>
    h.avoids q (hq ▸ ⟨1 / 2, by norm_num, rfl⟩)
  filter_upwards [D.eventually_innerValue hv hbd hp hp' hmid hδ hc hη₀ hu,
    D.eventually_glueFacts hv hbd hp hp' hs.toIsCurveData hD hδ hc hη₀ hu,
    D.eventually_isSurfaceCurveOn_gluedCurve hv hbd hp hp'
      (fun q hq => h.punctures.2.1 (.inr hq)) hmid hδ hc hη₀ hu,
    D.eventually_monotone_gluedCurve hv hbd hp hp' hs hD hδ hc hη₀ hu,
    eventually_glued_chords hv hbd hs.toIsCurveData hV hp hp' ht hlab hch hi₀ D hD
      hpair hδ hc hη₀ hu,
    D.eventually_isDomain hv hbd hp hp' hR hs hn hδ hc hη₀ hu,
    D.eventually_isCurve hV hA hJs h hn List.length_set.symm hindex hne η₀]
    with a hval hfacts heq hmono hchords hdom hcurve hz β X' _ _ f i j hg
  have hsmall : ∀ z ∈ D.piece a.1, ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius :=
    fun z hz' => (hval hz z hz').1
  obtain ⟨hU, hpunct, hside, hasymp, hmiss, -⟩ := hfacts hz β X' f i j hg
  obtain ⟨B, hB, hsec⟩ := heq hz β X' f i j hg
  have hK := M.split _ hz.regular.1.1
  have := hg.surface.1
  have := hg.surface.2
  have hsimple := isSimpleCurve_of_discMap hg.isDiscMap.1 hg.isDiscMap.2 (fun _ => rfl)
    (fun _ => hg.map_eq_one_iff.symm) (fun _ => hg.map_eq_neg_one_iff.symm) hU hK hV hside hpunct
    hasymp (fixed_gluedCurve hg a.2.2 h.fixed) (hmono hz hsmall β X' f i j hg)
    (hchords hz hsmall β X' f i j hg hU B hB hsec) hmiss hB hsec
  have hdomain := hdom hz β X' f i j hg _ _ _ _ _ hsimple
  exact ⟨hcurve β X' f i j hg _ _ hsimple hdomain, hdomain⟩

end BorderedFloer.Isotopy.East.DoublePair

end
