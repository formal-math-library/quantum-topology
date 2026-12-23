/-
Regular triangles of unspecified vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePersistence
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily

/-!
# Regular triangles of unspecified vertices

`FloerAnalysis.IsRegularPieceTriangle` speaks of a Whitney triangle of three tori that is regular
in a chart family, whatever its vertices.  In a multi-diagram this is a regular holomorphic polygon
with three sides; in particular it is holomorphic in the classical sense, by the interior regularity
of the equation.

## Main results

* `Published2.Links.HolomorphicPolygon.mem_triangleModuli_of_isRegularTriangle`: a triangle that is
  regular in a chart family is holomorphic.
* `Published2.Links.HolomorphicPolygon.exists_isRegular_iff`: the two notions agree.
-/

open scoped Manifold ContDiff Topology ENNReal

open FloerAnalysis HeegaardFloer Metric Set

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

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
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
include Δ hij hjl hK hp hp'

/-- A Whitney triangle that is regular in a chart family is smooth inside and solves the equation
there in classical derivatives. -/
theorem mem_triangleModuli_of_isRegularTriangle {x y v : SymmetricProductSpace D.Surface D.d}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hr : IsRegularTriangle p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u) :
    u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K (Quot.mk _ ⟨u, hu⟩ : TriangleClass _ _ _ x y v) := by
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, h0, -⟩ := hr
  obtain ⟨R', hco⟩ := (Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T).exists_const hc ⟨K, hK⟩ 0
  obtain ⟨hx, hy, hv⟩ := hu.vertices_mem
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), K z q (K z q t) = -t := fun z hz =>
    (hK.2.1 z (ball_subset_puncturedTriangle hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨u', hW, hsm, heq, hsec⟩ :=
    exists_triangle_of_zero hp hp' hc hco hsq hx hy hv hξ.exists_norm_le h0
  obtain rfl := hsec.unique hW hu hξ
  exact ⟨hu, rfl, hsm, heq⟩

include hil hab hbc hac

/-- **Regular triangles of unspecified vertices.**  A map is a Whitney triangle of three tori of a
multi-diagram that is regular in a chart family exactly when it is a regular holomorphic polygon
between some points.  So the former notion does not depend on its exponent `p`. -/
theorem exists_isRegular_iff :
    (∃ x v, IsRegular K triangleVertices ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
      torus (range ∘ D.curve l)] x v u) ↔
      IsRegularPieceTriangle (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K u := by
  refine ⟨fun ⟨x, v, h⟩ => ?_, fun ⟨x, y, v, hu, hr⟩ => ⟨_, v, (isRegular_iff_isRegularTriangle Δ
    hij hjl hil hab hbc hac hK hp hp'
      (mem_triangleModuli_of_isRegularTriangle Δ hij hjl hK hp hp' hu hr)).2 hr⟩⟩
  obtain ⟨x, y, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  have hsm := (WhitneyPolygon.isSmoothTriangle_iff _ _ _ K x y v u h.1.2.1).2 h.1
  exact ⟨x, y, v, hsm.1, (isRegular_iff_isRegularTriangle Δ hij hjl hil hab hbc hac hK hp hp'
    (WhitneyPolygon.mem_triangleModuli hsm)).1 h⟩

end Published2.Links.HolomorphicPolygon
