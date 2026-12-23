/-
The signed number of triangles that do not break, for fixed paths at the vertices.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.RigidPairs
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.GLUB.CylinderEnds
import Canon.Lemmas.FurtherNotions.SignedEdges.RegularSigns
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.ExactPath
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.MovingCorners
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.OrientedPath

/-!
# Signed triangles that do not break: families with the same paths at the vertices

In a class of index zero from whose triangles no disc can split off, two regular families over the
triangle with the same paths at the vertices are joined by a path of families whose triangles form
an oriented curve, compact between the two times.  So the signs of their triangles, in one
orientation for all tamed families, have the same sum.

## Main results

* `FurtherNotions.UnbrokenTriangles.finsum_triangleSign_eq_of_path`: the equality of the two sums.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
  (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    x.1 y.1 v.1 u)
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac {K | FarFloer.Signs.IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)

include Δ hij hjl hil hP hk hμ hp hp' hJ hK hreg in
/-- **The signed number of triangles for fixed paths at the vertices.**  Two regular families with
these paths have the same signed number of triangles of the class. -/
theorem finsum_triangleSign_eq_of_path {T' : ℝ}
    {K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T' K')
    (hreg' : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, IsRegularTriangle p K'
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u) :
    ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, o.triangleSign K k u =
      ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, o.triangleSign K' k u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨R, H, hH, hHs, hHc, h₀, h₁, hsurj⟩ :=
    exists_regular_path Δ hij hjl hil k hp hp' hJ hK hreg hK' hreg'
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hang : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m c (Circle.exp θ) :=
    fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  have h𝒦 : ∀ {R F}, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R F → F ∈ {K |
        FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) K} := fun h =>
    FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (hang i) (hang j) (hang l) h
  have hC := isOrientingFamily_path Δ hij hjl hil hJ hH hHs hHc he (fun τ => h𝒦 (hH τ)) hp hp' k
    o.toTriangleDeterminantOrientation hμ hsurj
  -- the signs and, beyond the interval, the time times the sign as a coordinate
  have hend : ∀ {R F} (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R F)
      (hregF : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k, IsRegularTriangle p F
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u), (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k,
        o.triangleSign F k u = 1 ∨ o.triangleSign F k u = -1) ∧
      ∀ a : pathModuli H k, H a.1.1 = F → ∃ U, a ∈ U ∧
        (U, fun b : pathModuli H k => (o.triangleSign F k a.1.2 : ℝ) * b.1.1) ∈
          FarFloer.Signs.positivePairCoordinates o.toTriangleDeterminantOrientation p H k
            (fun a : pathModuli H k => a.1.1) fun a => a.1.2 := fun {R F} hF hregF => by
    refine ⟨fun u hu => ?_, fun a ha => ?_⟩
    · obtain ⟨ε, hε, -, h⟩ := SignedEdges.exists_hasTriangleSign_of_regular Δ hij hjl hil hp hp'
        (hJ 0) (hJ 1) (hJ 2) hF o (h𝒦 hF) hμ hu (hregF u hu)
      rwa [h]
    · subst ha
      obtain ⟨Φ, Ψ, V, W, ρ, R₁, hΦ, ξ, hξ, -, hb⟩ := exists_chart_bijective Δ hij hjl hil hp hp'
        (hJ 0) (hJ 1) (hJ 2) hF hμ a.2 (hregF _ a.2)
      exact FarFloer.Signs.exists_positivePairCoordinate_time o
        (isTrianglePath Δ hij hjl hJ hH hHs hHc he fun τ => h𝒦 (hH τ))
        (isTrianglePathSpace Δ hij hjl hil hJ hH hHs hHc he hp hp' k) hp hp' a hΦ hξ a.2 hb
  refine GLUB.finsum_sign_eq_of_cylinders (M := pathModuli H k)
    (exists_nhds_regular Δ hij hjl hil hP hk hμ hp hp' hJ hK hreg).1
    (exists_nhds_regular Δ hij hjl hil hP hk hμ hp hp' hJ hK' hreg').1
    (fun τ hτ u => by rw [← h₀ τ hτ]; rfl) (fun τ hτ u => by rw [← h₁ τ hτ]; rfl)
    (Δ.exists_realChart_path hij hjl hil (hJ 0) (hJ 1) (hJ 2) hH hHs hHc hp hp'
      (Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' R)
      (Δ.hasTriangleFredholmIndex hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' R) hμ hsurj rfl)
    (isCompact_iff_isSeqCompact.2 fun w hw => ?_) hC (hend hK hreg).1 (hend hK' hreg').1
    (fun a ha => (hend hK hreg).2 a (h₀ _ ha.le)) fun a ha => (hend hK' hreg').2 a (h₁ _ ha.le)
  obtain ⟨s, hs, φ, hφ, hφs⟩ := isCompact_Icc.tendsto_subseq hw
  obtain ⟨ψ, hψ, U, hU, hlim⟩ := exists_subseq_tendsto Δ hij hjl hil hP hk (fun _ => hJ) hJ
    (fun n => hH (w (φ n)).1.1) (hH s) ((hHc.tendsto s).comp hφs) fun n => (w (φ n)).2
  exact ⟨⟨(s, U), hU⟩, hs, φ ∘ ψ, hφ.comp hψ,
    tendsto_subtype_rng.2 ((hφs.comp hψ.tendsto_atTop).prodMk_nhds hlim)⟩

end FurtherNotions.UnbrokenTriangles

end
