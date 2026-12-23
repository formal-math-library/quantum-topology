/-
A chart of Euclidean three-space in which the unit circle is a meridian of a level circle.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.SumPrinciple.CornerChart

/-!
# The meridian chart at a point of a level circle

Let a Jordan curve `γ` of the plane `x = a` lie in the cut of a surface `S` by the plane, and let
the plane be transverse to `S` at a point `c₀` of the curve.  The corner chart at `c₀`
(`Knot.exists_cornerChart_of_circle`) flattens `S` and the plane together.  Composed with a linear
map it becomes a chart `τ` in which `S` is still the first coordinate plane, while the plane
`x = a` is the plane through the third axis and the point `unknotCurve ta` of the unit circle.
The image of the unit circle under `τ` is then a small closed curve around the level curve, a
meridian of it, that crosses `S` exactly where the cosine vanishes and the open disc bounded by
`γ` exactly at the parameter `ta` and its translates by the period; the sign of a number `d`
prescribes the direction in which the meridian crosses the plane.

## Main statements

* `Knot.exists_meridianMap`: the linear map `x ↦ (c x₀, d (c x₁ - s x₀), d x₂)` and its
  determinant.
* `Knot.exists_meridianChart`: the meridian chart.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- The linear map `x ↦ (c x₀, d (c x₁ - s x₀), d x₂)` of `ℝ³`; its determinant is
`c² d²`. -/
theorem exists_meridianMap (c s d : ℝ) :
    ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), (∀ x, A x 0 = c * x 0) ∧
      (∀ x, A x 1 = d * (c * x 1 - s * x 0)) ∧ (∀ x, A x 2 = d * x 2) ∧
      A.det = c ^ 2 * d ^ 2 := by
  set pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hpr
  refine ⟨(c • pr 0).smulRight (EuclideanSpace.single 0 1) +
    (d • (c • pr 1 - s • pr 0)).smulRight (EuclideanSpace.single 1 1) +
    (d • pr 2).smulRight (EuclideanSpace.single 2 1),
    fun x => by simp [hpr], fun x => by simp [hpr], fun x => by simp [hpr], ?_⟩
  rw [det_eq_of_single]
  simp [hpr]
  ring

/-- **The meridian chart at a point of a level circle.**  Let a Jordan curve `γ` of the plane
`x = a`, read in the complex coordinate of the plane, lie in the cut of the set `S` by the plane,
and let the rest of the cut be closed.  Let `S` be a smooth surface near the point `c₀` of the
curve, not tangent to the plane there, and let `O` be an open set that contains `c₀`.  Let `ta`
be a parameter at which the cosine does not vanish and `d` a non-zero number.  Then there is a
smooth injective map `τ` of `ℝ³` into `O` with positive Jacobian determinant such that `τ x`
lies on `S` exactly when `x 0 = 0` and on the plane exactly when
`x 1 * cos ta = x 0 * sin ta`, the side of the plane being given by the sign of `d` and of
`x 1 * cos ta - x 0 * sin ta`, and such that the image of the unit circle crosses the open disc
bounded by `γ` in the plane exactly at the parameters `ta + 2πn`. -/
theorem exists_meridianChart {S : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ} {γ : Circle → ℂ}
    (hγ : Continuous γ) (hγi : Function.Injective γ)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S) (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ range γ) (hs : IsSurfaceAt S (levelPoint a z₀))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : IsVelocityIn S (levelPoint a z₀) w) (hw0 : w 0 ≠ 0)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hcO : levelPoint a z₀ ∈ O) {ta d : ℝ}
    (hc : Real.cos ta ≠ 0) (hd : d ≠ 0) :
    ∃ τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ τ ∧
      Function.Injective τ ∧ (∀ x, 0 < (fderiv ℝ τ x).det) ∧ range τ ⊆ O ∧
      (∀ x, τ x ∈ S ↔ x 0 = 0) ∧
      (∀ x, τ x 0 = a ↔ x 1 * Real.cos ta = x 0 * Real.sin ta) ∧
      (∀ x, 0 < d * (τ x 0 - a) ↔ x 0 * Real.sin ta < x 1 * Real.cos ta) ∧
      ∀ t, τ (unknotCurve t) ∈ levelPoint a '' Jordan.inside (range γ) ↔
        ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
  obtain ⟨κ, hκs, hκi, hκd, -, hκO, hκS, hκa, hκpos, hκγ, hκin, hκout⟩ :=
    exists_cornerChart_of_circle hγ hγi hγS hcl hz₀ hs hw hw0 hO hcO
  obtain ⟨A, hA0, hA1, hA2, hAdet⟩ := exists_meridianMap (Real.cos ta) (Real.sin ta) d
  have hAi : Function.Injective A := by
    intro x y hxy
    have h0 : A x 0 = A y 0 := by rw [hxy]
    have h1 : A x 1 = A y 1 := by rw [hxy]
    have h2 : A x 2 = A y 2 := by rw [hxy]
    rw [hA0, hA0] at h0
    rw [hA1, hA1] at h1
    rw [hA2, hA2] at h2
    have e0 : x 0 = y 0 := mul_left_cancel₀ hc h0
    have e2 : x 2 = y 2 := mul_left_cancel₀ hd h2
    have e1 : x 1 = y 1 := by
      have h := mul_left_cancel₀ hd h1
      rw [e0] at h
      exact mul_left_cancel₀ hc (by linarith)
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  -- the sign of the level coordinate in the corner chart
  have hκneg : ∀ x, κ x 0 < a ↔ x 1 < 0 := by
    intro x
    constructor
    · intro h
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h0 | h0
      · exact h.ne ((hκa x).2 h0.symm)
      · exact absurd ((hκpos x).2 h0) (not_lt.2 h.le)
    · intro h
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h0 | h0
      · exact h.ne ((hκa x).1 h0.symm)
      · exact absurd ((hκpos x).1 h0) (not_lt.2 h.le)
  have hdisj := Set.disjoint_left.1 (Jordan.disjoint_inside_outside (range γ))
  have hdisj' := Set.disjoint_left.1 (Jordan.disjoint_inside (range γ))
  refine ⟨κ ∘ A, hκs.comp A.contDiff, hκi.comp hAi, fun x => ?_, ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun t => ?_⟩
  · have h1 : fderiv ℝ (κ ∘ A) x = (fderiv ℝ κ (A x)).comp A := by
      rw [fderiv_comp x ((hκs.differentiable (by simp)) _) A.differentiableAt, A.fderiv]
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have h2 : LinearMap.det (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Real.cos ta ^ 2 * d ^ 2 := hAdet
    rw [h2]
    exact mul_pos (hκd _) (by positivity)
  · rintro _ ⟨x, rfl⟩
    exact hκO (mem_range_self (A x))
  · show κ (A x) ∈ S ↔ x 0 = 0
    rw [hκS, hA0, mul_eq_zero, or_iff_right hc]
  · show κ (A x) 0 = a ↔ x 1 * Real.cos ta = x 0 * Real.sin ta
    rw [hκa, hA1, mul_eq_zero, or_iff_right hd]
    constructor <;> intro h <;> linarith
  · show 0 < d * (κ (A x) 0 - a) ↔ x 0 * Real.sin ta < x 1 * Real.cos ta
    rcases lt_or_gt_of_ne hd with hd' | hd'
    · have h1 : 0 < d * (κ (A x) 0 - a) ↔ κ (A x) 0 < a := by
        constructor
        · intro h
          nlinarith
        · intro h
          nlinarith
      rw [h1, hκneg, hA1]
      constructor
      · intro h
        nlinarith
      · intro h
        nlinarith
    · have h1 : 0 < d * (κ (A x) 0 - a) ↔ a < κ (A x) 0 := by
        constructor
        · intro h
          nlinarith
        · intro h
          nlinarith
      rw [h1, hκpos, hA1]
      constructor
      · intro h
        nlinarith
      · intro h
        nlinarith
  · show κ (A (unknotCurve t)) ∈ levelPoint a '' Jordan.inside (range γ) ↔ _
    have e0 : ∀ s, unknotCurve s 0 = Real.cos s := fun s => by simp [unknotCurve]
    have e1 : ∀ s, unknotCurve s 1 = Real.sin s := fun s => by simp [unknotCurve]
    have hC0 : ∀ s, A (unknotCurve s) 0 = Real.cos ta * Real.cos s := fun s => by
      rw [hA0, e0]
    have hC1 : ∀ s, A (unknotCurve s) 1 = d * Real.sin (s - ta) := fun s => by
      rw [hA1, Real.sin_sub, e0, e1]
      ring
    constructor
    · rintro ⟨z, hz, hzt⟩
      have h1 : A (unknotCurve t) 1 = 0 := (hκa _).1 (by rw [← hzt]; rfl)
      have hpc : planeCoord (κ (A (unknotCurve t))) = z := by
        rw [← hzt, planeCoord_levelPoint]
      have h0 : 0 < A (unknotCurve t) 0 := by
        by_contra hcon
        rcases (not_lt.1 hcon).eq_or_lt with h0 | h0
        · exact hdisj' hz (hpc ▸ hκγ _ h0 h1)
        · exact hdisj hz (hpc ▸ hκout _ h0 h1)
      rw [hC1, mul_eq_zero, or_iff_right hd, Real.sin_eq_zero_iff] at h1
      obtain ⟨m, hm⟩ := h1
      rw [hC0] at h0
      obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
      · refine ⟨n, ?_⟩
        push_cast at hm
        linarith
      · exfalso
        have ht : t = ta + Real.pi + n * (2 * Real.pi) := by
          push_cast at hm
          linarith
        rw [ht, Real.cos_add_int_mul_two_pi, Real.cos_add_pi] at h0
        nlinarith [sq_nonneg (Real.cos ta)]
    · rintro ⟨n, rfl⟩
      have h1 : A (unknotCurve (ta + n * (2 * Real.pi))) 1 = 0 := by
        rw [hC1, add_sub_cancel_left, Real.sin_eq_zero_iff.2 ⟨2 * n, by push_cast; ring⟩,
          mul_zero]
      have h0 : 0 < A (unknotCurve (ta + n * (2 * Real.pi))) 0 := by
        rw [hC0, Real.cos_add_int_mul_two_pi]
        exact mul_self_pos.2 hc
      exact ⟨_, hκin _ h0 h1, levelPoint_planeCoord_of_eq ((hκa _).2 h1)⟩

end Knot
