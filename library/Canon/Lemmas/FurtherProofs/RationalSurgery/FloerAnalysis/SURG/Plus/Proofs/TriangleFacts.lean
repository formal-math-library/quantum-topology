/-
The weighted inputs of the triangle of `+` from bounded charts and the ends of rectangles.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TriangleEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.Assembly

/-!
# The weighted inputs for generic paths and families

Good paths are generic, and over them the regular families are generic.  When bounded energy
gives bounded charts for classes of index at most one, the discs and triangles of each
multiplicity at the basepoint of each triple of an admissible quadruple then have their ends, so
the weighted inputs of the triangles hold at every truncation.  It remains that for
every truncation some family over the rectangles has the ends at it.

## Main results

* `FloerAnalysis.MultiAnalyticData.holdsForGenericTriangleFamily_isRegularFamily`: regular
  families are generic.
* `FloerAnalysis.Surgery.Plus.hasPlusTriangleFacts_of_rectangles`: the inputs.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **Regular families are generic** at paths of the data, once the linearised operators are
Fredholm. -/
theorem MultiAnalyticData.holdsForGenericTriangleFamily_isRegularFamily {N : ℕ}
    {D : MultiDiagram N} (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {J : Fin N → Fin N → D.PathOn} {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hJij : Δ.IsRegularPath p i j hij (J i j))
    (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) (Δ.IsRegularFamily p J i j l) := by
  intro T hT
  obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
    hJij.path hJjl.path hJil.path hp hp'
    (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T) hfred T hT
  exact ⟨hex, U, hU, hd, fun L hL => ⟨hUP L hL, T, hT, L.2⟩⟩

namespace Surgery.Plus

/-- **The weighted inputs of the triangle of `+`.**  It suffices that at good paths and regular
families of admissible quadruples with one basepoint the linearised operators are Fredholm of the
index of their classes, bounded energy gives bounded charts for classes of index at most one,
and, where each triple has the ends of each multiplicity, for every
truncation some family over the rectangles has rigid rectangles non-negative off the circles and
the ends at that truncation. -/
theorem hasPlusTriangleFacts_of_rectangles {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (J : Fin 4 → Fin 4 → M.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ T, 1 ≤ T →
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked
          Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
    (hcharts : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M), M.k = 1 → M.IsAdmissible →
      ∀ J : Fin 4 → Fin 4 → M.PathOn, (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) →
      ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin M.d → ℂ) ∞ (Fin M.d → ℂ)
        fun q : SymmetricProductSpace M.Surface M.d => TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q)
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        {e : SymmetricProductSpace M.Surface M.d → W},
        (∀ a b, a ≠ b → IsStripTarget (E := Fin M.d → ℂ) (torus (range ∘ M.curve b))
          (torus (range ∘ M.curve a)) e) →
      ∀ i j l, i < j → j < l → ∀ K, Δ.IsRegularFamily p J i j l K →
      M.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K 1)
    (hrect : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M), M.k = 1 → M.IsAdmissible →
      ∀ J : Fin 4 → Fin 4 → M.PathOn, (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) →
      ∀ L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn,
      (∀ i j l, i < j → j < l → Δ.IsRegularFamily p J i j l (L i j l)) → ∀ m : Fin M.k,
      (∀ i j l, i < j → j < l → MinusTriangle.LevelEnds (M.curve i) (M.curve j) (M.curve l) (M.w m)
        (J i j) (J j l) (J i l) (L i j l)) →
      ∀ N, ∃ Jr,
        Weighted.RectangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1) (M.curve 2)
          (M.curve 3) (fun _ => M.w m) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3)
          (L 1 2 3) (L 0 1 3) Jr ∧
        ∀ x y z v (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr
            x y z v),
          ∀ q ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding q t.1.1 k → 0 ≤ k) :
    HasPlusTriangleFacts := by
  intro M Δ hk hadm
  have : CompactSpace (SymmetricProductSpace M.Surface M.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace M.Surface M.d)
    (E := Fin M.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  refine ⟨fun i j P => ∀ h : i < j, Δ.IsGoodPath p i j h.ne P, fun i j hij => ?_, fun J hJ => ?_⟩
  · obtain ⟨U, hU, hd, hgood⟩ := Δ.holdsForGenericPath_isGoodPath hp hp' hij.ne (hadm.pair hij.ne)
    exact ⟨U, hU, hd, fun P hP _ => hgood P hP⟩
  have hgood : ∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j) := fun i j h => hJ i j h h
  refine ⟨Δ.IsRegularFamily p J, fun i j l hij hjl => ?_, fun L _ hL _ m => ?_⟩
  · exact Δ.holdsForGenericTriangleFamily_isRegularFamily hp hp' hij.ne hjl.ne (hij.trans hjl).ne
      (hgood i j hij).toIsRegularPath (hgood j l hjl).toIsRegularPath
      (hgood i l (hij.trans hjl)).toIsRegularPath
      fun T hT => (hfred M Δ J hgood i j l hij hjl T hT).1
  have hlev : ∀ i j l, i < j → j < l → MinusTriangle.LevelEnds (M.curve i) (M.curve j) (M.curve l)
      (M.w m) (J i j) (J j l) (J i l) (L i j l) := fun i j l hij hjl =>
    Δ.levelEnds_of_charts hij.ne hjl.ne (hij.trans hjl).ne hp hp' (hgood i j hij) (hgood j l hjl)
      (hgood i l (hij.trans hjl)) (fun T hT => (hfred M Δ J hgood i j l hij hjl T hT).1)
      (fun T hT => (hfred M Δ J hgood i j l hij hjl T hT).2) (hL i j l hij hjl) hk m hadm G he
      (hcharts M Δ hk hadm J hgood G he i j l hij hjl _ (hL i j l hij hjl))
  exact ⟨fun i j l hij hjl => (hlev i j l hij hjl).weightedTriangleEnds,
    hrect M Δ hk hadm J hgood L hL m hlev⟩

end Surgery.Plus

end FurtherProofs.RationalSurgery.FloerAnalysis

end
