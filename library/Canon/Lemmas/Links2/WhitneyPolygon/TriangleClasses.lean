/-
The classes of Whitney triangles are the classes of Whitney polygons with three sides.
-/
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.TriangleDomain
import Canon.Published2.WhitneyPolygon.ClassDomain

/-!
# Classes of triangles

With the vertices `i`, `-i` and `-1` a Whitney polygon with three sides is a Whitney triangle.  So
the classes of the two kinds correspond to each other, with their multiplicities, their Maslov
indices and their domains.

## Main definition

* `Published2.WhitneyPolygon.triangleClassEquiv`: the bijection of the classes.

## Main results

* `Published2.WhitneyPolygon.isPolygonMultiplicity_iff`, `isPolygonIndex_iff`,
  `isPolygonClassDomain_iff`: multiplicities, indices and domains agree.
-/

noncomputable section

open Complex Metric Set

open HeegaardFloer FloerAnalysis

open scoped Real

namespace Published2.WhitneyPolygon

section Classes

variable {X : Type*} [TopologicalSpace X] {T : Fin 3 → Set X} {x : Fin 2 → X} {y : X}

/-- The polygons with three sides are the Whitney triangles, for subsets and points that are given
by their indices. -/
theorem isWhitneyPolygon_iff_isWhitneyTriangle {u : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyPolygon triangleVertices T x y u ↔
      IsWhitneyTriangle (T 0) (T 1) (T 2) (x 0) (x 1) y u := by
  have hT : T = ![T 0, T 1, T 2] := by
    ext1 i
    fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := by
    ext1 i
    fin_cases i <;> rfl
  rw [← isWhitneyPolygon_triangle_iff, ← hT, ← hx]

/-- The classes of Whitney triangles are the classes of polygons with three sides. -/
def triangleClassEquiv :
    TriangleClass (T 0) (T 1) (T 2) (x 0) (x 1) y ≃ PolygonClass triangleVertices T x y :=
  Quot.congr (Equiv.subtypeEquivRight fun _ => isWhitneyPolygon_iff_isWhitneyTriangle.symm)
    fun u u' => by
      change ContinuousMap.HomotopicWith u.1 u'.1 _ ↔ ContinuousMap.HomotopicWith u.1 u'.1 _
      rw [show IsWhitneyPolygon triangleVertices T x y = _ from
        funext fun _ => propext isWhitneyPolygon_iff_isWhitneyTriangle]

end Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

section Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- Boundary angles do not see a full turn of the circle. -/
theorem isBoundaryAngle_of_add {a : Fin d → Set S} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {t₀ t₁ s₀ s₁ r : ℝ} {ϑ : ℝ → ℝ} (h : IsBoundaryAngle q a u Ψ t₀ t₁ ϑ)
    (hr : Complex.exp (r * I) = 1) (h₀ : s₀ + r = t₀) (h₁ : s₁ + r = t₁) :
    IsBoundaryAngle q a u Ψ s₀ s₁ fun t => ϑ (t + r) := by
  obtain ⟨hϑ, P, τ, D, h⟩ := h
  subst h₀ h₁
  have hm {t : ℝ} (ht : t ∈ Icc s₀ s₁) : t + r ∈ Icc (s₀ + r) (s₁ + r) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hϑ.comp (by fun_prop) fun t => hm, fun t => P (t + r), fun t => τ (t + r),
    fun t => D (t + r), fun t ht => ?_⟩
  have e : Complex.exp ((t + r : ℝ) * I) = Complex.exp (t * I) := by
    rw [ofReal_add, add_mul, Complex.exp_add, hr, mul_one]
  simpa only [e] using h _ (hm ht)

/-- The index of a polygon with three sides is that of the triangle. -/
theorem hasPolygonIndex_triangle_iff {c : Fin 3 → Fin d → Set S} {x : Fin 2 → X} {y : X} {μ : ℤ} :
    HasPolygonIndex q triangleVertices c x y u μ ↔
      HasTriangleIndex q (c 0) (c 1) (c 2) (x 0) (x 1) y u μ := by
  have e : Complex.exp ((2 * π : ℝ) * I) = 1 := by
    rw [ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I]
  have e' : Complex.exp ((-(2 * π) : ℝ) * I) = 1 := by
    rw [ofReal_neg, neg_mul, Complex.exp_neg, e, inv_one]
  have e₁ : 3 * π / 2 + -(2 * π) = -(π / 2) := by ring
  have e₂ : π + -(2 * π) = -π := by ring
  have e₃ : π / 2 + -(2 * π) = -(3 * π / 2) := by ring
  have e₁' : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have e₂' : -π + 2 * π = π := by ring
  have e₃' : -(3 * π / 2) + 2 * π = π / 2 := by ring
  constructor
  · rintro ⟨Ψ, ϑ, Θ, Θy, hΨ, hϑ, hΘ, hy, h⟩
    refine ⟨Ψ, ϑ 0, fun t => ϑ 1 (t + -(2 * π)), fun t => ϑ 2 (t + -(2 * π)), Θ 0, Θ 1, Θy, hΨ,
      hϑ 0, isBoundaryAngle_of_add (hϑ 2) e' e₃ e₂, isBoundaryAngle_of_add (hϑ 1) e' e₂ e₁, hΘ 0,
      hΘ 1, hy, h.trans ?_⟩
    beta_reduce
    rw [Fin.sum_univ_three, Fin.sum_univ_two, e₁, e₂, e₃]
    change (ϑ 0 (π / 2) - ϑ 0 (-(π / 2)) + (ϑ 1 (-(π / 2)) - ϑ 1 (-π)) +
      (ϑ 2 (-π) - ϑ 2 (-(3 * π / 2)))) + _ = _
    ring
  · rintro ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, ha, hc, hb, hx, hy, hv, h⟩
    refine ⟨Ψ, ![ϑa, fun t => ϑb (t + 2 * π), fun t => ϑc (t + 2 * π)], ![Θx, Θy], Θv, hΨ,
      Fin.forall_fin_succ.2 ⟨ha, Fin.forall_fin_two.2 ⟨isBoundaryAngle_of_add hb e e₂' e₁',
        isBoundaryAngle_of_add hc e e₃' e₂'⟩⟩, Fin.forall_fin_two.2 ⟨hx, hy⟩, hv, h.trans ?_⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    change _ = (ϑa (π / 2) - ϑa (-(π / 2)) + (ϑb (-(π / 2) + 2 * π) - ϑb (-π + 2 * π)) +
      (ϑc (-π + 2 * π) - ϑc (-(3 * π / 2) + 2 * π))) + 2 * (Θv - (Θx + Θy))
    rw [e₁', e₂', e₃']
    ring

end Index

/-- The multiplicities of a class of triangles are those of the class of polygons. -/
theorem isPolygonMultiplicity_iff {T : Fin 3 → Set (SymmetricProductSpace S d)}
    {x : Fin 2 → SymmetricProductSpace S d} {y : SymmetricProductSpace S d} {p : S}
    {ψ : TriangleClass (T 0) (T 1) (T 2) (x 0) (x 1) y} {n : ℤ} :
    IsPolygonMultiplicity p (triangleClassEquiv ψ) n ↔ IsTriangleMultiplicity p ψ n := by
  constructor
  · rintro ⟨u, h, hu, hn⟩
    exact ⟨u, isWhitneyPolygon_iff_isWhitneyTriangle.1 h, triangleClassEquiv.injective hu, hn⟩
  · rintro ⟨u, h, rfl, hn⟩
    exact ⟨u, isWhitneyPolygon_iff_isWhitneyTriangle.2 h, rfl, hn⟩

variable [RiemannSurface S] [Nonempty S] {c : Fin 3 → Fin d → Set S}
  {x : Fin 2 → SymmetricProductSpace S d} {y : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (c 0)) (torus (c 1)) (torus (c 2)) (x 0) (x 1) y}

/-- The Maslov index of a class of triangles is that of the class of polygons. -/
theorem isPolygonIndex_iff {μ : ℤ} :
    IsPolygonIndex c (triangleClassEquiv (T := fun j => torus (c j)) ψ) μ ↔
      IsTriangleIndex (c 0) (c 1) (c 2) ψ μ := by
  constructor
  · rintro ⟨u, h, hu, hn⟩
    exact ⟨u, isWhitneyPolygon_iff_isWhitneyTriangle.1 h,
      (triangleClassEquiv (T := fun j => torus (c j))).injective hu,
      hasPolygonIndex_triangle_iff.1 hn⟩
  · rintro ⟨u, h, rfl, hn⟩
    exact ⟨u, isWhitneyPolygon_iff_isWhitneyTriangle.2 h, rfl, hasPolygonIndex_triangle_iff.2 hn⟩

/-- The domain of a class of triangles is that of the class of polygons. -/
theorem isPolygonClassDomain_iff {f : S → ℤ} :
    IsPolygonClassDomain c (triangleClassEquiv (T := fun j => torus (c j)) ψ) f ↔
      TriangleDomain.IsTriangleDomain (c 0) (c 1) (c 2) ψ f := by
  have h : ⋃ j, ⋃ k, c j k = ⋃ k, c 0 k ∪ c 1 k ∪ c 2 k := by
    rw [iUnion_comm]
    refine iUnion_congr fun k => Set.ext fun p => ?_
    simp [Fin.exists_fin_succ, or_assoc]
  rw [IsPolygonClassDomain, h]
  exact forall₃_congr fun _ _ _ => iff_congr isPolygonMultiplicity_iff Iff.rfl

end Published2.WhitneyPolygon
