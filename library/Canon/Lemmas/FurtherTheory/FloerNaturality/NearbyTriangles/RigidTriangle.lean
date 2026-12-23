/-
A regular triangle of index zero has exactly one continuation in arbitrary nearby families.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniformCoefficients
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniqueTriangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularOpen
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Continuation of a regular triangle of index zero

Let a family over the triangle belong to analytic data, and let arbitrary families converge to it
uniformly up to the vertices, for instance families pulled back from nearby data, which are not
nearly symmetric for the given ones.  A regular triangle of index zero then has eventually exactly
one triangle of its class in one neighbourhood, and these triangles are regular and converge to it,
if the triangles of the nearby families are smooth off the vertices and decay there.

## Main results

* `FurtherTheory.FloerNaturality.exists_chart_bijective`: a chart family in which the linearised
  equation at the triangle is bijective.
* `FurtherTheory.FloerNaturality.exists_tendsto_unique_triangle_of_regular`: the continuation.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T F₀)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
  (hc0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c)
  (hreg : IsRegularTriangle p F₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)

include Δ hij hjl hil hp hp' hab hbc hac hF₀ hc0 hu₀ hreg in
/-- At a regular triangle of index zero the linearised equation is bijective in a chart family. -/
theorem exists_chart_bijective :
    ∃ Φ Ψ V W ρ R, IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u₀ ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, ξ) = 0 ∧
        Function.Bijective (fderiv ℝ (fun η =>
          Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, η)) ξ) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hzero, hsurj⟩ := hreg
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac (J := ⟨F₀, hF₀⟩) hu₀
  obtain ⟨h₀, hq, -⟩ := id hu₀
  subst hq
  obtain ⟨R', hco₀⟩ := (Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T).exists_const hΦ
    ⟨F₀, hF₀⟩ 0
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco₀).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hbij := Punctured.bijective_of_surjective_of_index_eq_zero hsurj
    (Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T
      ⟨F₀, hF₀⟩ x.1 y.1 v.1 u₀ hsm Φ Ψ V W ρ R hΦ ξ hξ)
    (Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T
      ⟨F₀, hF₀⟩ x.1 y.1 v.1 u₀ hsm h₀ 0 hc0 Φ Ψ V W ρ R hΦ ξ hξ)
  rw [fderiv_comp_inr_eq_slice hd₀] at hbij
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hzero, hbij⟩

include Δ hij hjl hil hp hp' hab hbc hac hF₀ hc0 hu₀ hreg in
/-- **Continuation of a regular triangle of index zero.**  Let families over the triangle, for
which the tori are totally real, converge uniformly over the punctured triangle to a family of the
data, and let their triangles be smooth off the vertices and decay there.  Then exactly one
triangle of the class near a regular one of index zero exists, eventually; it is regular and tends
to it. -/
theorem exists_tendsto_unique_triangle_of_regular {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e) {ι : Type*} {f : Filter ι}
    {F : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hs : ∀ n x₀, ContDiffOn ℝ ∞ (familyCoefficients (F n) x₀) (familyDomain (Fin D.d → ℂ) x₀))
    (hsq : ∀ n, ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F n z q (F n z q w) = -w)
    (hstr : ∀ n b, ∀ z ∈ puncturedTriangle, ∀ q ∈ torus (range ∘ D.curve b), ∃ G,
      TorusChart.IsStraightening (fun _ => F n z) q (torus (range ∘ D.curve b))
        (TorusChart.coordIm D.d) G)
    (hval : ∀ n, ∃ C ⊆ puncturedTriangle, IsCompact C ∧
      ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, F n z = F n z')
    (hlim : ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => F k.1 k.2) fun k => F₀ k.2)
    (hend : ∀ᶠ n in f, ∀ w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension w) puncturedTriangle ∧
        ∃ K > 0, IsPieceTriangle e x.1 y.1 v.1 K w) :
    ∃ U ∈ 𝓝 u₀, ∃ u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      Tendsto u f (𝓝 u₀) ∧ ∀ᶠ n in f, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c ∧
        IsRegularTriangle p (F n) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u n) ∧
        ∀ w ∈ U, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c → w = u n := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hzero, hbij⟩ :=
    exists_chart_bijective Δ hij hjl hil hp hp' hab hbc hac hF₀ hc0 hu₀ hreg
  obtain ⟨h₀, hq, -⟩ := id hu₀
  subst hq
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    he.isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨M, γ, Z, hE⟩ := hΦ.exists_isEndReduction T
  have hsq₀ : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F₀ z q (F₀ z q w) = -w := fun z hz =>
    (hF₀.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hco₀ := hE.isPuncturedCoeff hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => F₀) isOpen_univ
    (fun x₀ => (contDiffOn_coefficients_family hF₀.1 x₀).comp contDiff_snd.contDiffOn
      fun q hq => hq.2) (fun _ _ => hsq₀) (fun _ _ => hF₀.2.2.1) (fun _ _ => hF₀.2.2.2.1)
    (fun _ _ => hF₀.2.2.2.2)
    fun Tk hTk _ _ z hz q hq => Δ.exists_straightening hij hjl (hF₀.2.1 z hz).1.2 hTk hq
  choose C hCs hC hCv using hval
  have hco := fun n => hE.isPuncturedCoeff_of_compact hΦ
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => F n) isOpen_univ
    (fun x₀ => (hs n x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)
    (fun _ _ => hsq n) (hC n) (hCs n) (fun q hq _ => (hCv n _ (trianglePoint_mem hq)).imp
      fun z' hz' => ⟨hz'.1, fun _ _ => hz'.2⟩) fun Tk hTk _ _ z hz q hq => by
      rcases hTk with rfl | rfl | rfl
      exacts [hstr n i z hz q hq, hstr n j z hz q hq, hstr n l z hz q hq]
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  exact exists_tendsto_unique_triangle hΦ he hp hp' (fun n z hz => hsq n z
    (mem_puncturedTriangle_of_mem_ball hz)) hco₀ hco (fun r hr ε hε =>
      hlim.eventually_coefficients_close hE hΦ hs
        (fun x₀ => contDiffOn_coefficients_family hF₀.1 x₀) hsq hsq₀ 0 hr hε) h₀
    (eventually_triangleClass_eq hNc hNo hNd h₀) hend hξ hzero hbij

end FurtherTheory.FloerNaturality
