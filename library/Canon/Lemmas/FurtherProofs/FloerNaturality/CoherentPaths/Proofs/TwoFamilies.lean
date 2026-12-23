/-
A pointed diagram with a small translate of its upper circles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.GuardFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TranslateCorner
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.MarkedTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards

/-!
# A pointed diagram with a small translate of its upper circles

The two families of a pointed diagram are a multi-diagram with two families.  A small translate of
the upper circles is a third one, and a set of generators that is closed under classes has a match
among the points of the lower circles and the translate.

## Main definitions

* `FurtherProofs.FloerNaturality.twoFamiliesData`: the data of the two families of a diagram.
* `FurtherProofs.FloerNaturality.UpperTranslate`: a small translate of the upper circles.

## Main results

* `FurtherProofs.FloerNaturality.nonempty_upperTranslate`: translates exist.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherTheory.FloerNaturality FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} (A : AnalyticData D)

/-- The data of a pointed diagram are data of its two families. -/
def twoFamiliesData : MultiAnalyticData (twoFamilies D) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  exists_isNearlySymmetric := by
    obtain ⟨hfin, hoff, hV, hdiag, hB, hT, hg⟩ := A.isData
    have h := disjoint_union_right.1 hT
    have hoff' := disjoint_iUnion_right.1 hoff
    refine ⟨_, fun i j => ⟨⟨hfin, disjoint_iUnion_right.2 fun k => disjoint_union_right.2 ⟨?_, ?_⟩,
      hV, hdiag, hB, disjoint_union_right.2 ⟨?_, ?_⟩, hg⟩,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag A.metric⟩⟩
    · fin_cases i
      exacts [(disjoint_union_right.1 (hoff' k)).1, (disjoint_union_right.1 (hoff' k)).2]
    · fin_cases j
      exacts [(disjoint_union_right.1 (hoff' k)).1, (disjoint_union_right.1 (hoff' k)).2]
    · fin_cases i
      exacts [h.1, h.2]
    · fin_cases j
      exacts [h.1, h.2]
  meetsEveryRegion p hp := by
    have hcurves : ⋃ i, ⋃ c, range ((twoFamilies D).curve i c) =
        ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
      rw [iUnion_union_distrib]
      ext x
      simp [Fin.exists_fin_two]
    rw [hcurves] at hp ⊢
    exact A.meetsEveryRegion p hp
  w_mem := A.w_mem
  disjoint_closure i := by
    have h := disjoint_union_right.1 A.disjoint_closure
    fin_cases i
    exacts [h.1, h.2]

/-- A small translate of the upper circles, with data for which the structures of the data `A` are
nearly symmetric, and the points of the lower circles and the translate that match the generators in
`S`. -/
structure UpperTranslate (A : AnalyticData D) (S : Set D.Generator) where
  /-- The bands about the upper circles. -/
  bands : Fin D.d → ℝ × ℝ → D.Surface
  /-- The translate in the bands. -/
  wave : ℝ × ℝ
  /-- The translate is a further family. -/
  isFurther : (twoFamilies D).IsFurtherFamily (bandCurve bands wave)
  /-- The data. -/
  data : MultiAnalyticData ((twoFamilies D).addFamily isFurther)
  /-- The top of the translate. -/
  top : ((twoFamilies D).addFamily isFurther).Generator 2 1
  /-- The generators. -/
  gens : Set (((twoFamilies D).addFamily isFurther).Generator 0 2)
  isWaveTranslate : IsWaveTranslate ((twoFamilies D).addFamily isFurther) bands wave 0 0 2 1
  top_eq : top.1 = SymmetricProductSpace.mk (topPoint bands wave 0)
  isClassClosed :
    IsClassClosed (((twoFamilies D).addFamily isFurther).pair 0 2 (by decide)) gens
  hasDomainOrder :
    HasDomainOrder (((twoFamilies D).addFamily isFurther).pair 0 2 (by decide)) gens
  matchesAlong : MatchesAlong (D := (twoFamilies D).addFamily isFurther) (i := 0) top gens S
  metric_eq : data.metric = A.metric
  nearDiagonal_subset : data.nearDiagonal ⊆ A.nearDiagonal

/-- **Small translates exist**, with the points of the lower circles and the translate that match a
closed set of generators. -/
theorem exists_isWaveTranslate_twoFamilies (hk : D.k = 1) {S : Set D.Generator}
    (hS : IsClassClosed D S) :
    ∃ (G : Fin D.d → ℝ × ℝ → D.Surface) (u : ℝ × ℝ)
      (h : (twoFamilies D).IsFurtherFamily (bandCurve G u))
      (Δ : MultiAnalyticData ((twoFamilies D).addFamily h))
      (θ : ((twoFamilies D).addFamily h).Generator 1 2)
      (θ' : ((twoFamilies D).addFamily h).Generator 2 1)
      (S' : Set (((twoFamilies D).addFamily h).Generator 0 2)),
      IsWaveTranslate ((twoFamilies D).addFamily h) G 0 u 0 1 2 ∧
      θ.1 = SymmetricProductSpace.mk (topPoint G 0 u) ∧
      θ'.1 = SymmetricProductSpace.mk (topPoint G u 0) ∧
      MatchesAlong (D := (twoFamilies D).addFamily h) (i := 0) θ S S' ∧
      MatchesAlong (D := (twoFamilies D).addFamily h) (i := 0) θ' S' S ∧
      Δ.metric = A.metric ∧ Δ.nearDiagonal ⊆ A.nearDiagonal := by
  obtain ⟨G, u, h, Δ, -, -, hT, hmet, hV⟩ :=
    exists_wideTranslate (twoFamilies D) 1 (twoFamiliesData A)
  have H : IsWaveTranslate ((twoFamilies D).addFamily h) G 0 u 0 1 2 := hT 0 (by decide)
  obtain ⟨B, -, hwB, hG, -⟩ := H.marks
  have hG' : IsBandFamily (range D.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
  obtain ⟨-, θ, hθ, -⟩ := exists_top_of_lower_upper
    (E := ((twoFamilies D).addFamily h).pair 1 2 (by decide)) hk hG' H.lt_one H.lt_one' H.ne
    H.curve_eq H.curve_eq'
  obtain ⟨-, θ', hθ', -⟩ := exists_top_of_lower_upper
    (E := ((twoFamilies D).addFamily h).pair 2 1 (by decide)) hk hG' H.lt_one' H.lt_one H.ne.symm
    H.curve_eq' H.curve_eq
  obtain ⟨S', hS', hSS⟩ := H.exists_matchesAlong (by decide) (by decide) (by decide) hθ hS
  exact ⟨G, u, h, Δ, θ, θ', S', H, hθ, hθ', hSS,
    H.matchesAlong_swap (by decide) (by decide) (by decide) hθ hθ' hS hSS, hmet, hV⟩

/-- **Translates exist.** -/
theorem nonempty_upperTranslate (hk : D.k = 1) {S : Set D.Generator} (hS : IsClassClosed D S)
    (hord : HasDomainOrder D S) : Nonempty (UpperTranslate A S) := by
  obtain ⟨G, u, h, Δ, θ, θ', S', H, hθ, hθ', hSS, hSS', hmet, hV⟩ :=
    exists_isWaveTranslate_twoFamilies A hk hS
  exact ⟨⟨G, u, h, Δ, θ', S', H.swap, hθ',
    H.isClassClosed (by decide) (by decide) (by decide) hθ hS hSS,
    hasDomainOrder_of_isWaveTranslate H (by decide) (by decide) (by decide) hθ hSS hord, hSS', hmet,
    hV⟩⟩

end FurtherProofs.FloerNaturality
