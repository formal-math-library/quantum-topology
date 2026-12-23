/-
The weighted ends of rectangles of an admissible quadruple at every truncation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleGrowingSquares
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVanishingSquares
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.RectangleFamilyEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.Proofs.RectangleBubbleExclusion

/-!
# The ends of rectangles at every truncation

With one basepoint, rectangles of index at most zero of bounded energy that wind at most `N` times
about it have little of it on small squares at every height.  So over good paths and four regular
families of an admissible quadruple some family over the rectangles has, for each truncation, the
ends at it (Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.hasSmallSquaresUpTo`: the small squares.
* `FloerAnalysis.Surgery.Plus.exists_rectangleEnds`: the families.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Small squares at every height.**  With one basepoint, discs of positive index and four
regular families over triangles, rectangles up to `β` have small squares. -/
theorem hasSmallSquaresUpTo [Subsingleton (Fin D.k)] (m : Fin D.k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hij : i < j) (hjl : j < l) (hlo : l < o)
    {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b)) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
    (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) (β : ℕ) :
    Δ.HasSmallSquaresUpTo p J i j l o K₁ K₂ K₃ K₄ G e β := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hlow : ∀ (a b c : Fin N) (hab : a < b) (hbc : b < c) {T : ℝ} {K : D.FamilyOn},
      IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
        Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) T K →
      HasRegularTriangles (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) p K →
      ∀ (r : D.Generator a b) (s : D.Generator b c) (w : D.Generator a c) (k : D.TriClass r s w),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).Nonempty → D.IndexAtLeast k 0 := by
    intro a b c hab hbc T K hK hR r s w k ⟨u, hu⟩
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve a)
      (D.isCurveFamily_curve b) (D.isCurveFamily_curve c) (D.transverse a b hab.ne)
      (D.transverse b c hbc.ne) (D.transverse a c (hab.trans hbc).ne) k
    exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K, hK⟩) hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) (Δ.hasTriangleFredholmIndex hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
        (hJ b c) (hJ a c) hp hp' T) hν hR hu⟩
  refine ⟨fun σ Jr hJr hreg x y z v E q h₀ hq hh hh₀ hE => ?_,
    fun T TJ Jr hF₁ hF₂ hlarge x y z v E q hq hh hge hE => ?_,
    fun T lo' Jr hF₃ hF₄ hlo' hsmall x y z v E q hq hh hle hE => ?_⟩
  · exact Δ.hasSmallRectangleSquares_upTo hJr hij.ne hjl.ne hlo.ne hio.ne hil.ne hjo.ne
      (fun a => by fin_cases a <;> exact hJ _ _) (hpos i j hij) (hpos j l hjl) (hpos l o hlo)
      (hpos i o hio) G he m hreg hq hh hh₀ hE
  · exact Δ.hasSmallRectangleSquares_of_growingUpTo m hij hjl hlo hJ hpos
      (hlow i j l hij hjl hF₁ hK₁.1) (hlow i l o hil hlo hF₂ hK₂.1) G he hF₁ hF₂ hlarge hq hh hge
      hE
  · exact Δ.hasSmallFlippedSquares_of_vanishingUpTo m hij hjl hlo hJ hpos
      (hlow j l o hjl hlo hF₃ hK₃.1) (hlow i j o hij hjo hF₄ hK₄.1) G he hF₃ hF₄ hsmall hq hh
      hle hE

end MultiAnalyticData

namespace Surgery.Plus

/-- **The ends of rectangles at every truncation.**  Over good paths and regular families of an
admissible quadruple with one basepoint, whose triples have the ends of each multiplicity, every
truncation has a family over the rectangles with the ends at it, whose rigid rectangles are
nowhere negative off the circles. -/
theorem exists_rectangleEnds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (hk : M.k = 1) (hadm : M.IsAdmissible)
    (J : Fin 4 → Fin 4 → M.PathOn) (hgood : ∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j))
    (L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn)
    (hL : ∀ i j l, i < j → j < l → Δ.IsRegularFamily p J i j l (L i j l)) (m : Fin M.k)
    (hlev : ∀ i j l, i < j → j < l → MinusTriangle.LevelEnds (M.curve i) (M.curve j) (M.curve l)
      (M.w m) (J i j) (J j l) (J i l) (L i j l))
    (N : ℕ) :
    ∃ Jr,
      Weighted.RectangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1) (M.curve 2)
        (M.curve 3) (fun _ => M.w m) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3)
        (L 1 2 3) (L 0 1 3) Jr ∧
      ∀ x y z v (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr
          x y z v),
        ∀ q ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding q t.1.1 k → 0 ≤ k := by
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace M.Surface M.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace M.Surface M.d)
    (E := Fin M.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  -- only the paths of increasing pairs matter
  obtain ⟨J', e', hJ'⟩ : ∃ J' : Fin 4 → Fin 4 → M.PathOn, (∀ a b, a < b → J' a b = J a b) ∧
      ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        (J' a b) := by
    refine ⟨fun a b => if a < b then J a b
      else complexStructurePath (SymmetricProductSpace M.Surface M.d), fun a b h => if_pos h,
      fun a b => ?_⟩
    by_cases h : a < b
    · convert (hgood a b h).path using 1; exact if_pos h
    · simpa [h] using Δ.isNearlySymmetricPathFor_complexStructurePath
  have hgood' : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J' a b) := fun a b h =>
    (e' a b h).symm ▸ hgood a b h
  have hK : ∀ {a b c}, a < b → b < c → Δ.IsRegularFamily p J' a b c (L a b c) := fun hab hbc => by
    have := hL _ _ _ hab hbc
    unfold MultiAnalyticData.IsRegularFamily at this ⊢
    rwa [e' _ _ hab, e' _ _ hbc, e' _ _ (hab.trans hbc)]
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h02 := h01.trans h12
  have h13 := h12.trans h23
  have h03 := h02.trans h23
  have key := Δ.exists_weightedRectangleEnds hp hp' hadm hJ' hgood' h01 h12 h23 (K := L)
    (hK h01 h12) (hK h02 h23) (hK h12 h23) (hK h01 h13) m
  rw [e' _ _ h01, e' _ _ h12, e' _ _ h02, e' _ _ h23, e' _ _ h13, e' _ _ h03] at key
  exact key (hlev _ _ _ h01 h12) (hlev _ _ _ h02 h23) (hlev _ _ _ h12 h23) (hlev _ _ _ h01 h13) G
    he N (Δ.hasSmallSquaresUpTo m hp hp' h01 h12 h23 hJ'
      (fun a b h => (hgood' a b h).toIsRegularPath.hasPositiveIndex hp hp')
      (hK h01 h12) (hK h02 h23) (hK h12 h23) (hK h01 h13) G he N)

end Surgery.Plus

end FurtherProofs.RationalSurgery.FloerAnalysis
