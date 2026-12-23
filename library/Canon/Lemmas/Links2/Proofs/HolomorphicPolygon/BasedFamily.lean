/-
Families over the triangle of a based multi-diagram with transverse moduli spaces.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily

/-!
# Regular families over the triangle of a based multi-diagram

The triangle maps of a based multi-diagram are counted in the proofs with the families of
`FarFloer.Based.MultiAnalyticData.IsRegularFamily`: there a triangle is regular when the linearised
equation is onto `L^p` from the fields of class `W^{1,p}`, and the corners have size at least `1`.
For nearly symmetric paths at the vertices and `2 < p < ∞` these are the families whose moduli
spaces of triangles are cut out transversally.

## Main results

* `Published2.Links.HolomorphicPolygon.isTransverse_iff_of_based`: transversality.
* `Published2.Links.HolomorphicPolygon.isRegularFamily_iff_of_based`: regular families.
-/

open scoped Manifold ENNReal

open FloerAnalysis HeegaardFloer Metric Set

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

variable {n : ℕ} {D : FarFloer.Based.MultiDiagram n} (Δ : FarFloer.Based.MultiAnalyticData D)
  {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {J : Fin n → Fin n → D.PathOn}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l))
  {K : D.FamilyOn} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
include Δ hij hjl hil hab hbc hac hp hp'

/-- The moduli spaces of triangles of a family of a based multi-diagram are cut out transversally
exactly when all its triangles are regular in the proofs. -/
theorem isTransverse_iff_of_based {T : ℝ}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K) :
    IsTransverse K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ↔
      HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K := by
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have key {x y v} {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) := by
    obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
    have hS := FarFloer.Signs.isTriangleSetting_of_ends hx hy hv hab.1 hbc.1 hac.1 hK.1
      (fun z hz => (hK.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hK.2.2.1 hK.2.2.2.1
      hK.2.2.2.2 fun Φ Ψ V W ρ R h =>
        (Δ.hasTriangleCoefficients hij hjl (J i j) (J j l) (J i l) T).exists_const h ⟨K, hK⟩ 0
    have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu
    obtain ⟨h1, h2, h3, h4⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac hK (x := ⟨x, hx⟩)
      (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) hu
    have hchart (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ⊤) :=
      Δ.hasTriangleCharts hij hjl hil hab hbc hac (p := p) hp' T ⟨K, hK⟩ x y v u hsm
    have hF (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :=
      Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T ⟨K, hK⟩ x y v u hsm
    exact (isRegular_iff_isSmoothlyRegular_of_setting (he i j hij).contMDiff
      (he i j hij).injective_mfderiv hS hsm (fun p _ _ hp' => hchart p hp')
      fun p _ hp hp' Φ Ψ V W ρ R hc ξ hξ => ⟨FarFloer.Signs.rep_mem_triangleSections_of_triangle hc
        h1 h2 h3 h4 hξ, hF p hp hp' Φ Ψ V W ρ R hc ξ hξ⟩).trans
      (isSmoothlyRegular_iff_of_setting hS hp hp' hsm (hchart p hp')
        fun Φ Ψ V W ρ R hc ξ hξ => ⟨FarFloer.Signs.rep_mem_triangleSections_of_triangle hc h1 h2 h3
          h4 hξ, hF p hp hp' Φ Ψ V W ρ R hc ξ hξ⟩)
  refine ⟨fun h x y v ψ u hu => ?_, fun h x v u hu => ?_⟩
  · exact (key hu).1 (h _ _ _ ((WhitneyPolygon.isSmoothTriangle_iff _ _ _ _ _ _ _ _ fun z hz =>
        (hK.2.1 z (ball_subset_puncturedTriangle hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩).1
      (Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu)))
  · obtain ⟨x, y, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
    have hmem := WhitneyPolygon.mem_triangleModuli
      ((WhitneyPolygon.isSmoothTriangle_iff _ _ _ K x y v u hu.2.1).2 hu)
    exact (key hmem).2 (h x y v _ u hmem)

/-- **Regular families.**  A family over the triangle of a based multi-diagram is regular in the
proofs exactly when it has the given paths near the vertices and its moduli spaces of triangles are
cut out transversally. -/
theorem isRegularFamily_iff_of_based : Δ.IsRegularFamily p J i j l K ↔
    (∃ T, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K) ∧
    IsTransverse K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
      torus (range ∘ D.curve l)] := by
  constructor
  · rintro ⟨h, T, -, hK⟩
    exact ⟨⟨T, hK⟩, (isTransverse_iff_of_based Δ hij hjl hil hab hbc hac hp hp' hK).2 h⟩
  · rintro ⟨⟨T, hK⟩, h⟩
    exact ⟨(isTransverse_iff_of_based Δ hij hjl hil hab hbc hac hp hp' hK).1 h, max 1 T,
      le_max_left _ _, hK.mono (le_max_right _ _)⟩

end Published2.Links.HolomorphicPolygon
