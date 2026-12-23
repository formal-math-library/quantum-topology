/-
The index of a polygon in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAngles
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Rectangle
import Canon.Published2.WhitneyPolygon.Index

/-!
# The index of a polygon

The proofs about holomorphic polygons in a symmetric product read the index from the turns of the
tori along the edges, for curves given by parametrisations, and go around the circle
counterclockwise.  The official index is read from boundary angles, for curves given as subsets, and
the sides are numbered clockwise.  For families of disjoint simple closed curves the two agree.

## Main results

* `hasEdgeTurn_iff`: turns of edges are increases of boundary angles.
* `hasPolygonIndex_iff_hasEdgeTurn`: the official index from the turns, for any number of sides.
* `hasRectangleIndex_iff`: the index of a rectangle.
* `torusRectangleClassEquiv`, `isRectangleClassIndex_iff`: the index of a class of rectangles.
-/

open HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open Metric Set FloerAnalysis FloerAnalysis.Polygon
open scoped Real Manifold

namespace Published2.Links.WhitneyPolygon

section Turn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {c : Fin d → Circle → S} {u : C(closedBall (0 : ℂ) 1, X)}
  {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ δ : ℝ}

/-- The turns of an edge on the torus of a family of curves are the increases of its boundary angles
in the official sense. -/
theorem hasEdgeTurn_iff (hc : IsCurveFamily c) :
    HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * Complex.I)))
      (fun s => Ψ (Complex.exp (s * Complex.I))) t₀ t₁ δ ↔
      ∃ ϑ, IsBoundaryAngle q (fun k => range (c k)) u Ψ t₀ t₁ ϑ ∧ ϑ t₁ - ϑ t₀ = δ := by
  refine ⟨fun h => h.exists_isBoundaryAngle hc, ?_⟩
  rintro ⟨ϑ, ⟨hϑ, P, τ, D, h⟩, rfl⟩
  choose! σ hσ using fun t (ht : t ∈ Icc t₀ t₁) k => ((h t ht).2.1 k).1
  refine ⟨σ, ϑ, hϑ, rfl, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h t ht
  have hP : (fun k => c k (σ t k)) = P t := funext (hσ t ht)
  choose r hr using fun k => (isTangentVector_range_iff (hc.contMDiff k) (hc.injective k)
    (hc.velocity_ne_zero k) (s := σ t k)).1 (by rw [hσ t ht k]; exact (h₂ k).2)
  have hD : D t = (∏ k, (r k : ℂ)) * frameDet q c (σ t) (Ψ (Complex.exp (t * Complex.I))) := by
    rw [h₃, frameDet, ← Matrix.det_mul_row]
    congr 1
    ext i k
    change Ψ _ (quotientDeriv q (P t) (Pi.single k (τ t k))) i = r k * Ψ _ (quotientDeriv q
      (fun j => c j (σ t j)) (Pi.single k (velocity (c k) (σ t k)))) i
    rw [hP, hr k, show (r k : ℂ) * velocity (c k) (σ t k) = (r k : ℂ) • velocity (c k) (σ t k)
      from rfl, Pi.single_smul, map_smul, map_smul]
    rfl
  have hf : frameDet q c (σ t) (Ψ (Complex.exp (t * Complex.I))) ≠ 0 :=
    right_ne_zero_of_mul (hD ▸ h₄)
  have hn : ((‖D t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 h₄)
  refine ⟨hP ▸ h₁, hf, ?_⟩
  have hr0 : ∀ k, turn (r k : ℂ) = 1 := fun k => by
    have h0 : (r k : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul (hD ▸ h₄)) k (Finset.mem_univ k)
    rw [turn, div_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow |r k|, sq_abs,
      Complex.ofReal_pow, div_self (pow_ne_zero 2 h0)]
  rw [← mul_right_inj' hn, ← h₅, sq_eq_norm_mul_turn h₄, hD, turn_mul, turn_prod]
  simp [hr0]

omit [RiemannSurface S] in
/-- The turn of an edge does not see a full turn of the circle. -/
theorem hasEdgeTurn_shift {r t₀' t₁' : ℝ} (hr : Complex.exp (r * Complex.I) = 1)
    (h₀ : t₀' = t₀ + r) (h₁ : t₁' = t₁ + r)
    (h : HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * Complex.I)))
      (fun s => Ψ (Complex.exp (s * Complex.I))) t₀ t₁ δ) :
    HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * Complex.I)))
      (fun s => Ψ (Complex.exp (s * Complex.I))) t₀' t₁' δ := by
  subst h₀ h₁
  obtain ⟨σ, ϑ, hϑ, rfl, h⟩ := h
  refine ⟨fun t => σ (t - r), fun t => ϑ (t - r), hϑ.comp (by fun_prop) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp, fun t ht => ?_⟩
  have e : Complex.exp (((t - r : ℝ) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hr, div_one]
  have := h (t - r) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [e] using this

/-- The official index of a polygon, from the turns of the edges. -/
theorem hasPolygonIndex_iff_hasEdgeTurn {m : ℕ} {P : PolygonVertices m}
    {c : Fin (m + 1) → Fin d → Circle → S} (hc : ∀ j, IsCurveFamily (c j)) {x : Fin m → X} {y : X}
    {μ : ℤ} : Published2.HasPolygonIndex q P (fun j k => range (c j k)) x y u μ ↔
      ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (δ : Fin (m + 1) → ℝ) (Θ : Fin m → ℝ) (Θy : ℝ),
        IsTrivialization u Ψ ∧
        (∀ j, HasEdgeTurn q (c j) (fun s => diskExtension u (Complex.exp (s * Complex.I)))
          (fun s => Ψ (Complex.exp (s * Complex.I))) (P.angle j.succ) (P.angle j.castSucc) (δ j)) ∧
        (∀ i, IsCornerAngle q (fun k => range (c i.castSucc k)) (fun k => range (c i.succ k)) (x i)
          (Θ i)) ∧
        IsCornerAngle q (fun k => range (c 0 k)) (fun k => range (c (Fin.last m) k)) y Θy ∧
        2 * π * μ = ∑ j, δ j + 2 * (Θy - ∑ i, Θ i) := by
  constructor
  · rintro ⟨Ψ, ϑ, Θ, Θy, hΨ, hϑ, hΘ, hy, hμ⟩
    exact ⟨Ψ, _, Θ, Θy, hΨ, fun j => (hasEdgeTurn_iff (hc j)).2 ⟨ϑ j, hϑ j, rfl⟩, hΘ, hy, hμ⟩
  · rintro ⟨Ψ, δ, Θ, Θy, hΨ, hδ, hΘ, hy, hμ⟩
    choose ϑ hϑ hδ using fun j => (hasEdgeTurn_iff (hc j)).1 (hδ j)
    exact ⟨Ψ, ϑ, Θ, Θy, hΨ, hϑ, hΘ, hy, by simpa only [hδ] using hμ⟩

variable {a b c e : Fin d → Circle → S} {x y z v : X} {l m : ℝ}

/-- **The index of a rectangle is its official index as a Whitney polygon with four sides**, for the
four families of curves and the left vertices at the heights `l < m`. -/
theorem hasRectangleIndex_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (he : IsCurveFamily e) (hl : -1 < l) (hlm : l < m) (hm : m < 1) {μ : ℤ} :
    HasRectangleIndex q a b c e x y z v l m u μ ↔
      Published2.HasPolygonIndex q (rectanglePolygon hl hlm hm)
        (fun j k => range ((![a, b, c, e] : Fin 4 → Fin d → Circle → S) j k)) ![x, y, z] v u μ := by
  have hr : Complex.exp ((2 * π : ℝ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hr' : Complex.exp ((-(2 * π) : ℝ) * Complex.I) = 1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hr, inv_one]
  rw [hasPolygonIndex_iff_hasEdgeTurn (fun j => by fin_cases j <;> assumption)]
  constructor
  · rintro ⟨Θx, Θy, Θz, Θv, kx, ky, kz, kv, Ψ, δ, hΨ, hδ, hμ⟩
    refine ⟨Ψ, ![δ 0, δ 3, δ 2, δ 1], ![Θx, Θy, Θz], Θv, hΨ, fun j => ?_, fun i => ?_, kv, ?_⟩
    · fin_cases j
      · exact hδ 0 (by decide)
      · exact hasEdgeTurn_shift hr' (by change -π - Real.arcsin l = π - Real.arcsin l + _; ring)
          (by change -(π / 2) = 3 * π / 2 + _; ring) (hδ 3 (by decide))
      · exact hasEdgeTurn_shift hr' (by change -π - Real.arcsin m = π - Real.arcsin m + _; ring)
          (by change -π - Real.arcsin l = π - Real.arcsin l + _; ring) (hδ 2 (by decide))
      · exact hasEdgeTurn_shift hr' (by change -(3 * π / 2) = π / 2 + _; ring)
          (by change -π - Real.arcsin m = π - Real.arcsin m + _; ring) (hδ 1 (by decide))
    · fin_cases i
      exacts [kx, ky, kz]
    · rw [hμ]
      simp [Finset.sum_range_succ, Fin.sum_univ_succ, rectangleAngles]
      ring
  · rintro ⟨Ψ, δ, Θ, Θv, hΨ, hδ, hΘ, kv, hμ⟩
    refine ⟨Θ 0, Θ 1, Θ 2, Θv, hΘ 0, hΘ 1, hΘ 2, kv, Ψ,
      fun i => δ (match i with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1), hΨ, fun i hi => ?_, ?_⟩
    · match i, hi with
      | 0, _ => exact hδ 0
      | 1, _ =>
        exact hasEdgeTurn_shift hr (by change π / 2 = -(3 * π / 2) + _; ring)
          (by change π - Real.arcsin m = -π - Real.arcsin m + _; ring) (hδ 3)
      | 2, _ =>
        exact hasEdgeTurn_shift hr (by change π - Real.arcsin m = -π - Real.arcsin m + _; ring)
          (by change π - Real.arcsin l = -π - Real.arcsin l + _; ring) (hδ 2)
      | 3, _ =>
        exact hasEdgeTurn_shift hr (by change π - Real.arcsin l = -π - Real.arcsin l + _; ring)
          (by change 3 * π / 2 = -(π / 2) + _; ring) (hδ 1)
    · rw [hμ]
      simp [Finset.sum_range_succ, Fin.sum_univ_succ, rectangleAngles]
      ring

end Turn

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c e : Fin d → Circle → S} {x y z v : SymmetricProductSpace S d}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The rectangles between four tori are the official Whitney polygons between these tori. -/
theorem boundaryIn_torus_iff {l m : ℝ} (hl : -1 < l) (hlm : l < m) (hm : m < 1)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    BoundaryIn (rectangleBoundary l m (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v) u ↔
      IsWhitneyPolygon (rectanglePolygon hl hlm hm)
        (fun j => torus fun k => range ((![a, b, c, e] : Fin 4 → Fin d → Circle → S) j k))
        ![x, y, z] v u := by
  rw [boundaryIn_rectangleBoundary_iff hl hlm hm]
  refine iff_of_eq (congrArg (fun T => IsWhitneyPolygon _ T _ _ _) (funext fun j => ?_))
  fin_cases j <;> rfl

variable (a b c e x y z v) in
/-- The homotopy classes of rectangles between four tori are the official homotopy classes of
Whitney polygons with four sides. -/
def torusRectangleClassEquiv :
    RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v ≃
      PolygonClass (rectanglePolygon (l := -1 / 2) (m := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num))
        (fun j => torus fun k => range ((![a, b, c, e] : Fin 4 → Fin d → Circle → S) j k))
        ![x, y, z] v :=
  Quot.congr (Equiv.subtypeEquivRight fun u => boundaryIn_torus_iff _ _ _ u)
    fun u u' => iff_of_eq (congrArg (ContinuousMap.HomotopicWith u.1 u'.1)
      (funext fun w => propext (boundaryIn_torus_iff _ _ _ w)))

/-- **The index of a class of rectangles is the official index of the same class** of Whitney
polygons with four sides. -/
theorem isRectangleClassIndex_iff [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (ψ : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v) (μ : ℤ) :
    IsRectangleClassIndex a b c e ψ μ ↔
      IsPolygonIndex (fun j k => range ((![a, b, c, e] : Fin 4 → Fin d → Circle → S) j k))
        (torusRectangleClassEquiv a b c e x y z v ψ) μ := by
  constructor
  · rintro ⟨u, h, rfl, hu⟩
    exact ⟨u, (boundaryIn_torus_iff _ _ _ u).1 h, rfl,
      (hasRectangleIndex_iff ha hb hc he _ _ _).1 hu⟩
  · rintro ⟨u, h, hψ, hu⟩
    exact ⟨u, (boundaryIn_torus_iff _ _ _ u).2 h,
      (torusRectangleClassEquiv _ _ _ _ _ _ _ _).injective hψ,
      (hasRectangleIndex_iff ha hb hc he _ _ _).2 hu⟩

end Classes

end Published2.Links.WhitneyPolygon
