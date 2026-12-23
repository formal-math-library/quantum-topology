import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.Links2.HolomorphicPolygon.RegularZero
import Canon.Lemmas.Links2.HolomorphicPolygon.LinearisedOperator

/-!
# Families over the triangle with transverse moduli spaces

In the proofs a holomorphic triangle of a multi-diagram is regular when, in a chart family along it,
the linearised equation is onto `L^p` from the fields of class `W^{1,p}`.  These are the regular
holomorphic polygons with three sides, and the moduli spaces of a family are cut out transversally
exactly when all its triangles are regular in the proofs.

## Main results

* `Published2.Links.HolomorphicPolygon.isSmoothlyRegular_iff_of_setting`,
  `Published2.Links.HolomorphicPolygon.isRegular_iff_isSmoothlyRegular_of_setting`: one triangle
  along which the equation is Fredholm.
* `Published2.Links.HolomorphicPolygon.isRegular_iff_isSmoothlyRegular`: smooth right-hand sides.
* `Published2.Links.HolomorphicPolygon.isRegular_iff_isRegularTriangle`: one triangle of a
  multi-diagram.
* `Published2.Links.HolomorphicPolygon.isTransverse_iff_hasRegularTriangles`: all triangles of a
  family of a multi-diagram.
-/

open scoped Manifold ContDiff ENNReal

open FloerAnalysis HeegaardFloer Metric Set
open FarFloer.ContactIndependence (triangleSections)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

/-- **Regular triangles.**  At a holomorphic triangle along which the equation is Fredholm in every
chart family, smoothly regular means regular in a chart family. -/
theorem isSmoothlyRegular_iff_of_setting {d : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u)
    (hchart : ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hgood : ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u → Punctured.rep ξ ∈ triangleSections d ∧
          ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, ξ)).comp
              (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
                (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm) :
    IsSmoothlyRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u ↔
      IsRegularTriangle p K Tα Tβ Tγ x y v u := by
  have key {Φ Ψ V W ρ R} (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
      {ξ : Punctured.PuncturedSections d isSpaced_zero p}
      (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) := by
    obtain ⟨hf, hF⟩ := hgood _ _ _ _ _ _ hc ξ hξ
    have hder := (contDiffAt_triangleEquation hS hp hp' hc
      (exists_norm_rep_le hξ hf hc.radius_pos)).2
    have h := surjective_iff_isSmoothlyRegular hS hp hp' hc hu hξ hf (hder ▸ hF)
    rw [hder] at h
    exact h
  constructor
  · intro h
    obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hchart
    exact ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, triangleEquation_eq_zero_of_solution hc hS.sq hu hξ,
      (key hc hξ).2 h⟩
  · rintro ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -, hsurj⟩
    exact (key hc hξ).1 hsurj

/-- **Regular triangles and smooth right-hand sides.**  Let the equation be Fredholm along the
holomorphic triangle `u`, for all `p > 2`.  Then `u` is regular exactly when `D_u ξ = η` is solvable
for smooth `η` with compact support. -/
theorem isRegular_iff_isSmoothlyRegular_of_setting {d N : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {u : C(closedBall (0 : ℂ) 1, X)} {e : X → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u)
    (hchart : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
      ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧
        ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
          IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hgood : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
      ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
        ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
          IsTriangleSection Φ ρ (Punctured.rep ξ) u → Punctured.rep ξ ∈ triangleSections d ∧
            ((fderiv ℝ (Punctured.puncturedMap
              (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, ξ)).comp
                (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
                  (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm) :
    IsRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u ↔
      IsSmoothlyRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u := by
  constructor
  · rintro ⟨-, N', e', he', hinj', h⟩
    have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
    obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hchart 3 hp hp'
    obtain ⟨hf, hF⟩ := hgood 3 hp hp' _ _ _ _ _ _ hc ξ hξ
    rw [← (contDiffAt_triangleEquation hS hp hp' hc (exists_norm_rep_le hξ hf hc.radius_pos)).2]
      at hF
    obtain ⟨D, hD, hsurj⟩ := h 3 hp hp'
    exact (surjective_iff_isSmoothlyRegular hS hp hp' hc hu hξ hf hF).1
      (surjective_of_linearisedOperator hS hp hp' hc hu hξ hf he' hinj' hF hD hsurj)
  · refine fun h => ⟨h.1, N, e, he, hinj, fun p _ hp hp' => ?_⟩
    obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hchart p hp hp'
    obtain ⟨hf, hF⟩ := hgood p hp hp' _ _ _ _ _ _ hc ξ hξ
    rw [← (contDiffAt_triangleEquation hS hp hp' hc (exists_norm_rep_le hξ hf hc.radius_pos)).2]
      at hF
    exact exists_linearisedOperator hS hp hp' hc hu hξ hf he hinj hF
      ((surjective_iff_isSmoothlyRegular hS hp hp' hc hu hξ hf hF).2 h)

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
include Δ hij hjl hil hab hbc hac hK hp hp'

omit hp hp' in
/-- **Regular triangles and smooth right-hand sides**, for the triangles of a multi-diagram: the
operator `D_u : L^p_1(u) → L^p(Λ^{0,1} u)` is surjective exactly when `D_u ξ = η` is solvable for
smooth `η` with compact support. -/
theorem isRegular_iff_isSmoothlyRegular {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    IsRegular K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ![x, y] v u ↔
      IsSmoothlyRegular K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ![x, y] v u := by
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
  have hS := isTriangleSetting_of_ends hx hy hv hab.1 hbc.1 hac.1 hK.1
    (fun z hz => (hK.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
    fun _ _ _ _ _ _ hc => (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc ⟨K, hK⟩ 0
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu
  exact isRegular_iff_isSmoothlyRegular_of_setting (he i j hij).contMDiff
    (he i j hij).injective_mfderiv hS hsm (fun p _ _ hp' =>
      Δ.hasTriangleCharts hij hjl hil hab hbc hac (p := p) hp' T ⟨K, hK⟩ x y v u hsm)
    fun p _ hp hp' Φ Ψ V W ρ R hc ξ hξ => ⟨rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc
      hac hK (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) hu hc hξ,
      Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T ⟨K, hK⟩ x y v u hsm Φ Ψ V W ρ R hc ξ
        hξ⟩

/-- **Regular triangles of a multi-diagram.**  A holomorphic triangle is regular exactly when, in
a chart family along it, the linearised equation is onto `L^p` from the fields of class
`W^{1,p}`. -/
theorem isRegular_iff_isRegularTriangle {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    IsRegular K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ![x, y] v u ↔
      IsRegularTriangle p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v u := by
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
  have hS := isTriangleSetting_of_ends hx hy hv hab.1 hbc.1 hac.1 hK.1
    (fun z hz => (hK.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
    fun _ _ _ _ _ _ hc => (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc ⟨K, hK⟩ 0
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu
  refine (isRegular_iff_isSmoothlyRegular Δ hij hjl hil hab hbc hac hK hu).trans ?_
  exact isSmoothlyRegular_iff_of_setting hS hp hp' hsm
    (Δ.hasTriangleCharts hij hjl hil hab hbc hac (p := p) hp' T ⟨K, hK⟩ x y v u hsm)
    fun Φ Ψ V W ρ R hc ξ hξ => ⟨rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc hac hK
      (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) hu hc hξ,
      Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T ⟨K, hK⟩ x y v u hsm Φ Ψ V W ρ R hc ξ
        hξ⟩

/-- **Families with transverse moduli spaces.**  The moduli spaces of triangles of a family of a
multi-diagram are cut out transversally exactly when all its triangles are regular in the proofs. -/
theorem isTransverse_iff_hasRegularTriangles :
    IsTransverse K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ↔
      HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K := by
  refine ⟨fun h x y v ψ u hu => ?_, fun h x v u hu => ?_⟩
  · exact (isRegular_iff_isRegularTriangle Δ hij hjl hil hab hbc hac hK hp hp' hu).1
      (h _ _ _ ((WhitneyPolygon.isSmoothTriangle_iff _ _ _ _ _ _ _ _ fun z hz =>
          (hK.2.1 z (ball_subset_puncturedTriangle hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩).1
        (Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu)))
  · obtain ⟨x, y, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
    have hmem := WhitneyPolygon.mem_triangleModuli
      ((WhitneyPolygon.isSmoothTriangle_iff _ _ _ K x y v u hu.2.1).2 hu)
    exact (isRegular_iff_isRegularTriangle Δ hij hjl hil hab hbc hac hK hp hp' hmem).2
      (h x y v _ u hmem)

end Published2.Links.HolomorphicPolygon
