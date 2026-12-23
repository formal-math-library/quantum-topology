/-
Holomorphic triangles of families, as official holomorphic polygons.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.WhitneyPolygon.Holomorphic

/-!
# Holomorphic triangles

The proofs of transversality speak of the triangles (`FloerAnalysis.IsSmoothTriangle`) of a family
of almost complex structures. These are the official holomorphic polygons with three sides.

## Main results

* `Published2.Links.WhitneyPolygon.range_triangleVertices`: the vertices.
* `Published2.Links.WhitneyPolygon.isSmoothTriangle_iff`: the triangles.
* `Published2.Links.WhitneyPolygon.mem_triangleModuli`: they lie in the moduli spaces.
-/

open FloerAnalysis HeegaardFloer Metric Published2 Published2.WhitneyPolygon Set
open scoped ContDiff Manifold

namespace Published2.Links.WhitneyPolygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The vertices of the official polygon with three sides are the corners of the triangle. -/
theorem range_triangleVertices :
    (range fun j => Complex.exp (triangleVertices.angle j * Complex.I)) =
      {-Complex.I, -1, Complex.I} := by
  have h0 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I :=
    ModelDisk.coe_circlePt_pi_div_two
  have h1 : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) = -Complex.I :=
    ModelDisk.coe_circlePt_neg_pi_div_two
  have h2 : Complex.exp ((-Real.pi : ℝ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  have h3 : Complex.exp ((-(3 * Real.pi / 2) : ℝ) * Complex.I) = Complex.I :=
    (Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩).trans h0
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [Or.inr (Or.inr h0), Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr h3)]
  · rintro _ (rfl | rfl | rfl)
    exacts [⟨1, h1⟩, ⟨2, h2⟩, ⟨0, h0⟩]

/-- **Triangles.** The holomorphic triangles of the proofs, for a family of almost complex
structures, are the official holomorphic polygons with three sides. -/
theorem isSmoothTriangle_iff [IsManifold 𝓘(ℝ, E) ∞ X] (Tα Tβ Tγ : Set X)
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p) (x y v : X)
    (u : C(closedBall (0 : ℂ) 1, X))
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p), J z p (J z p w) = -w) :
    IsSmoothTriangle Tα Tβ Tγ J x y v u ↔
      IsHolomorphicPolygon 𝓘(ℝ, E) J triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u := by
  have hu (z : closedBall (0 : ℂ) 1) : diskExtension u z = u z := dif_pos z.2
  rw [IsSmoothTriangle, IsHolomorphicPolygon, isWhitneyPolygon_triangle_iff, range_triangleVertices]
  refine and_congr_right fun _ => ⟨fun h => ⟨hJ, _, hu, h⟩, ?_⟩
  rintro ⟨-, f, hf, h, h'⟩
  have e : EqOn (diskExtension u) f (closedBall 0 1) := fun z hz =>
    (hu ⟨z, hz⟩).trans (hf ⟨z, hz⟩).symm
  refine ⟨h.congr fun z hz => e hz.1, fun z hz => ?_⟩
  have he := e.eventuallyEq_of_mem
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  rw [he.mfderiv_eq, he.eq_of_nhds]
  exact h' z hz

/-- A holomorphic triangle lies in the moduli space of its class. -/
theorem mem_triangleModuli {Tα Tβ Tγ : Set X}
    {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsSmoothTriangle Tα Tβ Tγ J x y v u) :
    u ∈ triangleModuli 𝓘(ℝ, E) J (Quot.mk _ ⟨u, hu.1⟩ : TriangleClass Tα Tβ Tγ x y v) :=
  ⟨hu.1, rfl, hu.2.1.mono fun z hz => ⟨ball_subset_closedBall hz, by
    rintro (rfl | rfl | rfl) <;> simp at hz⟩, hu.2.2⟩

end Published2.Links.WhitneyPolygon
