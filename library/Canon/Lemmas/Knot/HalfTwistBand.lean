/-
A band with half a twist: a Möbius band in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SurfaceTangentCone

/-!
# The band with half a twist

In the coordinates `a = r - 1`, `b = z` of the half-plane at angle `θ` around the `z`-axis, where
`r` is the distance from the axis, the band `Knot.halfTwistBand` is the segment of length `1`
through `(0, 0)` in the direction `(cos (θ / 2), sin (θ / 2))`.  It is a Möbius band around the
plane unit circle, bounded by the single curve `Knot.halfTwistKnot`.

The direction is fixed by the reflection with matrix `((cos θ, sin θ), (sin θ, -cos θ))`, which
gives two equations of the band, `Knot.halfTwistLevel = 0` and `Knot.halfTwistCoLevel = 0`; off
the half-plane `θ = 0` the first implies the second, off `θ = π` the second implies the first.

* `Knot.isSurfaceAt_halfTwistBand`, `Knot.isSurfaceWithEdgeAt_halfTwistBand`: the charts.
* `Knot.halfTwistNormal`: a unit normal field along the core, which changes sign around it.
* `Knot.inner_halfTwistNormal_eq_zero`: it is orthogonal to the tangent cones of the band.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The first equation of the band with half a twist: `(x - r) (r - 1) + y z`. -/
def halfTwistLevel (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 - axisDist p) * (axisDist p - 1) + p 1 * p 2

/-- The second equation of the band with half a twist: `y (r - 1) - (x + r) z`. -/
def halfTwistCoLevel (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 1 * (axisDist p - 1) - (p 0 + axisDist p) * p 2

/-- The band with half a twist around the unit circle of the plane `z = 0`. -/
def halfTwistBand : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ^ 2 + p 1 ^ 2 ∧ halfTwistLevel p = 0 ∧ halfTwistCoLevel p = 0 ∧ 0 ≤ bandEdge p}

/-- The point at angle `2 t` around the axis and at offset `ε (cos (t + u), sin (t + u))` from
the plane unit circle in that half-plane: as `t` runs through one period the curve goes twice
along the circle and once around it. -/
def halfTwistCurve (ε u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + ε * Real.cos (t + u)) * Real.cos (2 * t), (1 + ε * Real.cos (t + u)) * Real.sin (2 * t),
    ε * Real.sin (t + u)]

/-- The distance from the axis, squared. -/
theorem axisDist_sq (p : EuclideanSpace ℝ (Fin 3)) : axisDist p ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The distance of a point of a curve `halfTwistCurve ε u` from the axis. -/
theorem axisDist_halfTwistCurve {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u t : ℝ) :
    axisDist (halfTwistCurve ε u t) = 1 + ε * Real.cos (t + u) := by
  have h : 0 ≤ 1 + ε * Real.cos (t + u) := by nlinarith [Real.neg_one_le_cos (t + u)]
  have e : halfTwistCurve ε u t 0 ^ 2 + halfTwistCurve ε u t 1 ^ 2 =
      (1 + ε * Real.cos (t + u)) ^ 2 := by
    show ((1 + ε * Real.cos (t + u)) * Real.cos (2 * t)) ^ 2 +
      ((1 + ε * Real.cos (t + u)) * Real.sin (2 * t)) ^ 2 = _
    linear_combination (1 + ε * Real.cos (t + u)) ^ 2 * Real.cos_sq_add_sin_sq (2 * t)
  rw [axisDist, e, Real.sqrt_sq h]

/-- The function `bandEdge` is `1/4 - ε ^ 2` on the curve `halfTwistCurve ε u`. -/
theorem bandEdge_halfTwistCurve {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u t : ℝ) :
    bandEdge (halfTwistCurve ε u t) = 1 / 4 - ε ^ 2 := by
  rw [bandEdge, axisDist_halfTwistCurve h0 h1]
  show 2 * (1 + ε * Real.cos (t + u)) - ((1 + ε * Real.cos (t + u)) * Real.cos (2 * t)) ^ 2 -
    ((1 + ε * Real.cos (t + u)) * Real.sin (2 * t)) ^ 2 - (ε * Real.sin (t + u)) ^ 2 - 3 / 4 = _
  linear_combination -(1 + ε * Real.cos (t + u)) ^ 2 * Real.cos_sq_add_sin_sq (2 * t) -
    ε ^ 2 * Real.cos_sq_add_sin_sq (t + u)

/-- The curves `halfTwistCurve s 0`, `0 ≤ s ≤ 1/2`, lie in the band. -/
theorem halfTwistCurve_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) (t : ℝ) :
    halfTwistCurve s 0 t ∈ halfTwistBand := by
  have hr := axisDist_halfTwistCurve h0 (by linarith) 0 t
  have hR : 0 < 1 + s * Real.cos t := by nlinarith [Real.neg_one_le_cos t]
  rw [add_zero] at hr
  have e0 : halfTwistCurve s 0 t 0 = (1 + s * Real.cos t) * (Real.cos t ^ 2 - Real.sin t ^ 2) := by
    show (1 + s * Real.cos (t + 0)) * Real.cos (2 * t) = _
    rw [add_zero, Real.cos_two_mul']
  have e1 : halfTwistCurve s 0 t 1 = (1 + s * Real.cos t) * (2 * Real.sin t * Real.cos t) := by
    show (1 + s * Real.cos (t + 0)) * Real.sin (2 * t) = _
    rw [add_zero, Real.sin_two_mul]
  have e2 : halfTwistCurve s 0 t 2 = s * Real.sin t := by
    show s * Real.sin (t + 0) = _
    rw [add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := axisDist_sq (halfTwistCurve s 0 t)
    rw [hr] at h
    rw [← h]
    positivity
  · rw [halfTwistLevel, hr, e0, e1, e2]
    linear_combination (s * Real.cos t * (1 + s * Real.cos t)) * Real.cos_sq_add_sin_sq t
  · rw [halfTwistCoLevel, hr, e0, e1, e2]
    linear_combination (s * Real.sin t * (1 + s * Real.cos t)) * Real.cos_sq_add_sin_sq t
  · rw [bandEdge_halfTwistCurve h0 (by linarith)]
    nlinarith

/-- Every point of the band is on one of the curves `halfTwistCurve s 0`, `0 ≤ s ≤ 1/2`, where
`s = 1/2` exactly at the zeros of `bandEdge`. -/
theorem exists_eq_halfTwistCurve {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ halfTwistBand) :
    ∃ s t, 0 ≤ s ∧ s ≤ 1 / 2 ∧ p = halfTwistCurve s 0 t ∧ bandEdge p = 1 / 4 - s ^ 2 := by
  obtain ⟨hpos, hG1, hG2, hE⟩ := hp
  unfold halfTwistLevel at hG1
  unfold halfTwistCoLevel at hG2
  have hrsq := axisDist_sq p
  have hr : 0 < axisDist p := Real.sqrt_pos.2 hpos
  generalize hrd : axisDist p = r at hG1 hG2 hrsq hr
  have hEdge : bandEdge p = 1 / 4 - ((r - 1) ^ 2 + p 2 ^ 2) := by
    rw [bandEdge, hrd]
    linear_combination hrsq
  rw [hEdge] at hE
  rcases eq_or_ne ((r - 1) ^ 2 + p 2 ^ 2) 0 with h0 | h0
  · have ha : r = 1 := by nlinarith [sq_nonneg (p 2), sq_nonneg (r - 1)]
    have hb : p 2 = 0 := by nlinarith [sq_nonneg (p 2), sq_nonneg (r - 1)]
    subst ha
    have hpy : p 1 ^ 2 = 1 - p 0 ^ 2 := by linarith
    have hmem : p ∈ Set.range unknotCurve := by
      rw [range_unknotCurve]
      exact ⟨by linarith, hb⟩
    obtain ⟨θ, hθ⟩ := hmem
    refine ⟨0, θ / 2, le_rfl, by norm_num, ?_, by rw [hEdge]; linarith⟩
    rw [← hθ, halfTwistCurve, show 2 * (θ / 2) = θ by ring]
    ext j
    fin_cases j <;> simp [unknotCurve]
  · have hm : 0 < (r - 1) ^ 2 + p 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set s := Real.sqrt ((r - 1) ^ 2 + p 2 ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hm
    have hs2 : s ^ 2 = (r - 1) ^ 2 + p 2 ^ 2 := Real.sq_sqrt hm.le
    have hmem : (!₂[(r - 1) / s, p 2 / s, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        Set.range unknotCurve := by
      rw [range_unknotCurve]
      refine ⟨?_, rfl⟩
      show ((r - 1) / s) ^ 2 + (p 2 / s) ^ 2 = 1
      field_simp
      linarith
    obtain ⟨t, ht⟩ := hmem
    have hc : Real.cos t = (r - 1) / s := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
    have hsn : Real.sin t = p 2 / s := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) ht
    refine ⟨s, t, hs0.le, by nlinarith, ?_, by rw [hEdge, hs2]⟩
    ext j
    fin_cases j
    · show p 0 = (1 + s * Real.cos (t + 0)) * Real.cos (2 * t)
      rw [add_zero, Real.cos_two_mul', hc, hsn]
      field_simp
      linear_combination (r - 1) * hG1 - p 2 * hG2 + p 0 * hs2
    · show p 1 = (1 + s * Real.cos (t + 0)) * Real.sin (2 * t)
      rw [add_zero, Real.sin_two_mul, hc, hsn]
      field_simp
      linear_combination p 2 * hG1 + (r - 1) * hG2 + p 1 * hs2
    · show p 2 = s * Real.sin (t + 0)
      rw [add_zero, hsn]
      field_simp

/-- The first equation is smooth off the axis. -/
theorem contDiffOn_halfTwistLevel : ContDiffOn ℝ ∞ halfTwistLevel offAxisSet :=
  (((contDiff_coord_three 0).contDiffOn.sub contDiffOn_axisDist).mul
    (contDiffOn_axisDist.sub contDiffOn_const)).add
    ((contDiff_coord_three 1).mul (contDiff_coord_three 2)).contDiffOn

/-- The second equation is smooth off the axis. -/
theorem contDiffOn_halfTwistCoLevel : ContDiffOn ℝ ∞ halfTwistCoLevel offAxisSet :=
  ((contDiff_coord_three 1).contDiffOn.mul (contDiffOn_axisDist.sub contDiffOn_const)).sub
    (((contDiff_coord_three 0).contDiffOn.add contDiffOn_axisDist).mul
      (contDiff_coord_three 2).contDiffOn)

/-- The differential of the first equation, in coordinates. -/
theorem hasFDerivAt_halfTwistLevel {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < p 0 ^ 2 + p 1 ^ 2) : ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      HasFDerivAt halfTwistLevel D p ∧ ∀ v, D v =
        (v 0 - fderiv ℝ axisDist p v) * (axisDist p - 1) +
          (p 0 - axisDist p) * fderiv ℝ axisDist p v + v 1 * p 2 + p 1 * v 2 := by
  have hr := (differentiableAt_axisDist hp).hasFDerivAt
  have hx := fun i : Fin 3 => (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
  refine ⟨_, ((((hx 0).sub hr).mul (hr.sub_const 1)).add ((hx 1).mul (hx 2))), fun v => ?_⟩
  simp
  ring

/-- The differential of the second equation, in coordinates. -/
theorem hasFDerivAt_halfTwistCoLevel {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < p 0 ^ 2 + p 1 ^ 2) : ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      HasFDerivAt halfTwistCoLevel D p ∧ ∀ v, D v =
        v 1 * (axisDist p - 1) + p 1 * fderiv ℝ axisDist p v -
          (v 0 + fderiv ℝ axisDist p v) * p 2 - (p 0 + axisDist p) * v 2 := by
  have hr := (differentiableAt_axisDist hp).hasFDerivAt
  have hx := fun i : Fin 3 => (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
  refine ⟨_, ((hx 1).mul (hr.sub_const 1)).sub (((hx 0).add hr).mul (hx 2)), fun v => ?_⟩
  simp
  ring

/-- Off the half-plane `θ = 0` the first equation implies the second. -/
theorem halfTwistCoLevel_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (hlt : p 0 < axisDist p)
    (h : halfTwistLevel p = 0) : halfTwistCoLevel p = 0 := by
  have e : (p 0 - axisDist p) * halfTwistCoLevel p = p 1 * halfTwistLevel p := by
    unfold halfTwistCoLevel halfTwistLevel
    linear_combination p 2 * axisDist_sq p
  rw [h, mul_zero] at e
  exact (mul_eq_zero.1 e).resolve_left (by linarith)

/-- Off the half-plane `θ = π` the second equation implies the first. -/
theorem halfTwistLevel_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (hlt : -axisDist p < p 0)
    (h : halfTwistCoLevel p = 0) : halfTwistLevel p = 0 := by
  have e : (p 0 + axisDist p) * halfTwistLevel p = -(p 1) * halfTwistCoLevel p := by
    unfold halfTwistCoLevel halfTwistLevel
    linear_combination -(axisDist p - 1) * axisDist_sq p
  rw [h, mul_zero] at e
  exact (mul_eq_zero.1 e).resolve_left (by linarith)

/-- Near each point the band is cut out by one of its equations, with nonzero differential on a
vector `v`, and there is a vector `w` tangent to the zero set on which the differential of
`bandEdge` is `-1/2` wherever `bandEdge` vanishes. -/
theorem exists_halfTwistBand_equation {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ halfTwistBand) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
      (v w : EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ U ⊆ offAxisSet ∧ ContDiffOn ℝ ∞ g U ∧
        (∀ x ∈ U, x ∈ halfTwistBand ↔ g x = 0 ∧ 0 ≤ bandEdge x) ∧
        fderiv ℝ g p v ≠ 0 ∧ fderiv ℝ g p w = 0 ∧
        (bandEdge p = 0 → fderiv ℝ bandEdge p w ≠ 0) := by
  obtain ⟨hpos, hG1, hG2, -⟩ := hp
  have hr : 0 < axisDist p := Real.sqrt_pos.2 hpos
  have hsq := axisDist_sq p
  set r := axisDist p with hrdef
  set w : EuclideanSpace ℝ (Fin 3) := !₂[(r - 1) * p 0 / r, (r - 1) * p 1 / r, p 2] with hw
  have hrw : fderiv ℝ axisDist p w = r - 1 := by
    rw [fderiv_axisDist_apply hpos]
    show (p 0 * ((r - 1) * p 0 / r) + p 1 * ((r - 1) * p 1 / r)) / r = r - 1
    field_simp
    linear_combination -(r - 1) * hsq
  have hwE : bandEdge p = 0 → fderiv ℝ bandEdge p w ≠ 0 := by
    intro hE
    have hab : (r - 1) ^ 2 + p 2 ^ 2 = 1 / 4 := by
      rw [bandEdge, ← hrdef] at hE
      linear_combination hsq - hE
    rw [fderiv_bandEdge_apply hpos]
    have e : 2 * (p 0 * w 0 + p 1 * w 1) / r - 2 * (p 0 * w 0 + p 1 * w 1 + p 2 * w 2) =
        -(1 / 2 : ℝ) := by
      show 2 * (p 0 * ((r - 1) * p 0 / r) + p 1 * ((r - 1) * p 1 / r)) / r -
        2 * (p 0 * ((r - 1) * p 0 / r) + p 1 * ((r - 1) * p 1 / r) + p 2 * p 2) = -(1 / 2)
      field_simp
      linear_combination 4 * (r - 1) ^ 2 * hsq - 4 * r ^ 2 * hab
    rw [← hrdef, e]
    norm_num
  unfold halfTwistLevel at hG1
  unfold halfTwistCoLevel at hG2
  rw [← hrdef] at hG1 hG2
  rcases lt_or_ge (p 0) r with hlt | hge
  · obtain ⟨D, hD, hDv⟩ := hasFDerivAt_halfTwistLevel hpos
    refine ⟨offAxisSet ∩ {x | x 0 < axisDist x}, halfTwistLevel,
      !₂[(p 0 - r) * p 0 / r, (p 0 - r) * p 1 / r, p 1], w,
      isOpen_offAxisSet.inter (isOpen_lt (contDiff_coord_three 0).continuous continuous_axisDist),
      ⟨hpos, hlt⟩, Set.inter_subset_left, contDiffOn_halfTwistLevel.mono Set.inter_subset_left,
      fun x hx => ⟨fun h => ⟨h.2.1, h.2.2.2⟩,
        fun h => ⟨hx.1, h.1, halfTwistCoLevel_eq_zero hx.2 h.1, h.2⟩⟩, ?_, ?_, hwE⟩
    · have hrv : fderiv ℝ axisDist p !₂[(p 0 - r) * p 0 / r, (p 0 - r) * p 1 / r, p 1] =
          p 0 - r := by
        rw [fderiv_axisDist_apply hpos]
        show (p 0 * ((p 0 - r) * p 0 / r) + p 1 * ((p 0 - r) * p 1 / r)) / r = p 0 - r
        field_simp
        linear_combination -(p 0 - r) * hsq
      rw [hD.fderiv, hDv, hrv, ← hrdef]
      show ((p 0 - r) * p 0 / r - (p 0 - r)) * (r - 1) + (p 0 - r) * (p 0 - r) +
        (p 0 - r) * p 1 / r * p 2 + p 1 * p 1 ≠ 0
      have e : ((p 0 - r) * p 0 / r - (p 0 - r)) * (r - 1) + (p 0 - r) * (p 0 - r) +
          (p 0 - r) * p 1 / r * p 2 + p 1 * p 1 = (p 0 - r) ^ 2 + p 1 ^ 2 := by
        field_simp
        linear_combination (p 0 - r) * hG1
      rw [e]
      nlinarith
    · rw [hD.fderiv, hDv, hrw, ← hrdef]
      show ((r - 1) * p 0 / r - (r - 1)) * (r - 1) + (p 0 - r) * (r - 1) +
        (r - 1) * p 1 / r * p 2 + p 1 * p 2 = 0
      field_simp
      linear_combination (2 * r - 1) * hG1
  · obtain ⟨D, hD, hDv⟩ := hasFDerivAt_halfTwistCoLevel hpos
    refine ⟨offAxisSet ∩ {x | -axisDist x < x 0}, halfTwistCoLevel,
      !₂[p 1 * p 0 / r, p 1 * p 1 / r, -(p 0 + r)], w,
      isOpen_offAxisSet.inter (isOpen_lt continuous_axisDist.neg
        (contDiff_coord_three 0).continuous),
      ⟨hpos, show -axisDist p < p 0 by rw [← hrdef]; linarith⟩, Set.inter_subset_left,
      contDiffOn_halfTwistCoLevel.mono Set.inter_subset_left,
      fun x hx => ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩,
        fun h => ⟨hx.1, halfTwistLevel_eq_zero hx.2 h.1, h.1, h.2⟩⟩, ?_, ?_, hwE⟩
    · have hrv : fderiv ℝ axisDist p !₂[p 1 * p 0 / r, p 1 * p 1 / r, -(p 0 + r)] = p 1 := by
        rw [fderiv_axisDist_apply hpos]
        show (p 0 * (p 1 * p 0 / r) + p 1 * (p 1 * p 1 / r)) / r = p 1
        field_simp
        linear_combination -(p 1) * hsq
      rw [hD.fderiv, hDv, hrv, ← hrdef]
      show p 1 * p 1 / r * (r - 1) + p 1 * p 1 - (p 1 * p 0 / r + p 1) * p 2 -
        (p 0 + r) * -(p 0 + r) ≠ 0
      have e : p 1 * p 1 / r * (r - 1) + p 1 * p 1 - (p 1 * p 0 / r + p 1) * p 2 -
          (p 0 + r) * -(p 0 + r) = p 1 ^ 2 + (p 0 + r) ^ 2 := by
        field_simp
        linear_combination p 1 * hG2
      rw [e]
      nlinarith
    · rw [hD.fderiv, hDv, hrw, ← hrdef]
      show (r - 1) * p 1 / r * (r - 1) + p 1 * (r - 1) - ((r - 1) * p 0 / r + (r - 1)) * p 2 -
        (p 0 + r) * p 2 = 0
      field_simp
      linear_combination (2 * r - 1) * hG2

/-- Where `bandEdge` does not vanish, the band with half a twist is a smooth surface. -/
theorem isSurfaceAt_halfTwistBand {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ halfTwistBand)
    (he : bandEdge p ≠ 0) : IsSurfaceAt halfTwistBand p := by
  obtain ⟨U, g, v, w, hU, hpU, -, hg, hiff, hv, -, -⟩ := exists_halfTwistBand_equation hp
  refine isSurfaceAt_of_levelSet (U := U ∩ {x | 0 < bandEdge x}) (f := g)
    (hU.inter (isOpen_lt continuous_const continuous_bandEdge))
    ⟨hpU, lt_of_le_of_ne hp.2.2.2 (Ne.symm he)⟩ (hg.mono Set.inter_subset_left).contMDiffOn ?_ ?_
  · intro h0
    rw [mfderiv_eq_fderiv] at h0
    exact hv (DFunLike.congr_fun h0 v)
  · ext x
    constructor
    · rintro ⟨hx, hxU, hxE⟩
      exact ⟨((hiff x hxU).1 hx).1, hxU, hxE⟩
    · rintro ⟨hx, hxU, hxE⟩
      exact ⟨(hiff x hxU).2 ⟨hx, le_of_lt hxE⟩, hxU, hxE⟩

/-- Where `bandEdge` vanishes, the band with half a twist is a smooth surface whose boundary is
the set of its points where `bandEdge` vanishes. -/
theorem isSurfaceWithEdgeAt_halfTwistBand {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ halfTwistBand)
    (he : bandEdge p = 0) :
    IsSurfaceWithEdgeAt halfTwistBand {x | x ∈ halfTwistBand ∧ bandEdge x = 0} p := by
  obtain ⟨U, g, v, w, hU, hpU, hUo, hg, hiff, hv, hw, hwE⟩ := exists_halfTwistBand_equation hp
  refine isSurfaceWithEdgeAt_of_levelSet (U := U) (f := g) (h := bandEdge) (v := v) (w := w)
    hU hpU hg.contMDiffOn (contDiffOn_bandEdge.mono hUo).contMDiffOn ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv]; exact hv
  · rw [mfderiv_eq_fderiv]; exact hw
  · rw [mfderiv_eq_fderiv]; exact hwE he
  · ext x
    constructor
    · rintro ⟨hx, hxU⟩
      exact ⟨(hiff x hxU).1 hx, hxU⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨(hiff x hxU).2 hx, hxU⟩
  · ext x
    constructor
    · rintro ⟨⟨hx, hxE⟩, hxU⟩
      exact ⟨⟨((hiff x hxU).1 hx).1, hxE⟩, hxU⟩
    · rintro ⟨⟨hx, hxE⟩, hxU⟩
      exact ⟨⟨(hiff x hxU).2 ⟨hx, hxE.ge⟩, hxE⟩, hxU⟩

/-- The curve `halfTwistCurve ε u` is smooth, also in all variables together. -/
theorem contDiff_halfTwistCurve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {f g k : X → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hk : ContDiff ℝ n k) : ContDiff ℝ n fun x => halfTwistCurve (f x) (g x) (k x) := by
  have hc : ContDiff ℝ n fun x => 1 + f x * Real.cos (k x + g x) :=
    contDiff_const.add (hf.mul (Real.contDiff_cos.comp (hk.add hg)))
  have hk2 : ContDiff ℝ n fun x => 2 * k x := contDiff_const.mul hk
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact hc.mul (Real.contDiff_cos.comp hk2)
  · exact hc.mul (Real.contDiff_sin.comp hk2)
  · exact hf.mul (Real.contDiff_sin.comp (hk.add hg))

/-- The curve `halfTwistCurve ε u` has period `2π`. -/
theorem periodic_halfTwistCurve (ε u : ℝ) :
    Function.Periodic (halfTwistCurve ε u) (2 * Real.pi) := by
  intro t
  have e1 : t + 2 * Real.pi + u = t + u + 2 * Real.pi := by ring
  have e2 : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp [halfTwistCurve, e1, e2]

/-- The velocity of the boundary curve of the band with half a twist. -/
theorem hasDerivAt_halfTwistCurve_half (t : ℝ) : HasDerivAt (halfTwistCurve (1 / 2) 0)
    (!₂[-(Real.sin t / 2) * Real.cos (2 * t) - (1 + Real.cos t / 2) * (2 * Real.sin (2 * t)),
      -(Real.sin t / 2) * Real.sin (2 * t) + (1 + Real.cos t / 2) * (2 * Real.cos (2 * t)),
      Real.cos t / 2] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hc := h2.cos
  have hs := h2.sin
  have hR := ((Real.hasDerivAt_cos t).div_const 2).const_add 1
  intro j
  fin_cases j
  · show HasDerivAt (fun s => (1 + 1 / 2 * Real.cos (s + 0)) * Real.cos (2 * s)) _ t
    simp only [add_zero, one_div_mul_eq_div]
    exact (hR.mul hc).congr_deriv (by simp; ring)
  · show HasDerivAt (fun s => (1 + 1 / 2 * Real.cos (s + 0)) * Real.sin (2 * s)) _ t
    simp only [add_zero, one_div_mul_eq_div]
    exact (hR.mul hs).congr_deriv (by simp; ring)
  · show HasDerivAt (fun s => 1 / 2 * Real.sin (s + 0)) _ t
    simp only [add_zero, one_div_mul_eq_div]
    exact (Real.hasDerivAt_sin t).div_const 2

/-- The boundary curve of the band with half a twist, as a knot. -/
def halfTwistKnot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => halfTwistCurve (1 / 2) 0)
    (fun _ => contDiff_halfTwistCurve contDiff_const contDiff_const contDiff_id)
    (fun _ => periodic_halfTwistCurve _ _)
    (fun _ t h => by
      rw [(hasDerivAt_halfTwistCurve_half t).deriv] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have hA : -(Real.sin t / 2) * Real.cos (2 * t) -
          (1 + Real.cos t / 2) * (2 * Real.sin (2 * t)) = 0 := h0
      have hB : -(Real.sin t / 2) * Real.sin (2 * t) +
          (1 + Real.cos t / 2) * (2 * Real.cos (2 * t)) = 0 := h1
      have : 2 * (1 + Real.cos t / 2) = 0 := by
        linear_combination -Real.sin (2 * t) * hA + Real.cos (2 * t) * hB -
          2 * (1 + Real.cos t / 2) * Real.cos_sq_add_sin_sq (2 * t)
      linarith [Real.neg_one_le_cos t])
    (fun _ _ s t h => by
      refine ⟨Subsingleton.elim _ _, ?_⟩
      have hr := congrArg axisDist h
      rw [axisDist_halfTwistCurve (by norm_num) (by norm_num),
        axisDist_halfTwistCurve (by norm_num) (by norm_num)] at hr
      have hz : 1 / 2 * Real.sin (s + 0) = 1 / 2 * Real.sin (t + 0) :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp only [add_zero] at hr hz
      exact exists_int_of_cos_eq_of_sin_eq (by linarith) (by linarith))

/-- The component of the knot `halfTwistKnot`. -/
theorem halfTwistKnot_apply (i : Fin 1) (t : ℝ) :
    halfTwistKnot i t = halfTwistCurve (1 / 2) 0 t := rfl

/-- The image of `halfTwistKnot` is the set of the points of the band where `bandEdge` is `0`. -/
theorem carrier_halfTwistKnot :
    halfTwistKnot.carrier = {x | x ∈ halfTwistBand ∧ bandEdge x = 0} := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨halfTwistCurve_mem (by norm_num) le_rfl t, ?_⟩
    rw [halfTwistKnot_apply, bandEdge_halfTwistCurve (by norm_num) (by norm_num)]
    norm_num
  · rintro ⟨hx, hE⟩
    obtain ⟨s, t, h0, -, rfl, hs⟩ := exists_eq_halfTwistCurve hx
    rw [hE] at hs
    have : s = 1 / 2 := by nlinarith
    exact ⟨0, t, by rw [halfTwistKnot_apply, this]⟩

/-- The band with half a twist is the image of `[0, 2π] × [0, 1/2]`. -/
theorem halfTwistBand_eq_image : halfTwistBand =
    (fun q : ℝ × ℝ => halfTwistCurve q.2 0 q.1) ''
      (Set.Icc 0 (0 + 2 * Real.pi) ×ˢ Set.Icc 0 (1 / 2)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, t, h0, h1, rfl, -⟩ := exists_eq_halfTwistCurve hx
    obtain ⟨t', ht', he⟩ := (periodic_halfTwistCurve s 0).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(t', s), ⟨⟨ht'.1, by linarith [ht'.2]⟩, h0, h1⟩, he.symm⟩
  · rintro ⟨⟨t, s⟩, ⟨-, h0, h1⟩, rfl⟩
    exact halfTwistCurve_mem h0 h1 t

/-- The band with half a twist is compact and connected. -/
theorem isCompact_isConnected_halfTwistBand : IsCompact halfTwistBand ∧ IsConnected halfTwistBand := by
  have hc : Continuous fun q : ℝ × ℝ => halfTwistCurve q.2 0 q.1 :=
    (contDiff_halfTwistCurve (n := 0) contDiff_snd contDiff_const contDiff_fst).continuous
  rw [halfTwistBand_eq_image]
  refine ⟨(isCompact_Icc.prod isCompact_Icc).image hc, IsConnected.image ?_ _ hc.continuousOn⟩
  exact (isConnected_Icc (by linarith [Real.pi_pos])).prod (isConnected_Icc (by norm_num))

/-- The unit normal field of the band along its core `unknotCurve`; after one turn it has changed
sign. -/
def halfTwistNormal (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin (t / 2) * Real.cos t, -Real.sin (t / 2) * Real.sin t, Real.cos (t / 2)]

/-- The core of the band with half a twist lies in it. -/
theorem unknotCurve_mem_halfTwistBand (t : ℝ) : unknotCurve t ∈ halfTwistBand := by
  have e : unknotCurve t = halfTwistCurve 0 0 (t / 2) := by
    rw [halfTwistCurve, show 2 * (t / 2) = t by ring]
    ext j
    fin_cases j <;> simp [unknotCurve]
  rw [e]
  exact halfTwistCurve_mem le_rfl (by norm_num) _

/-- The normal field along the core is smooth. -/
theorem contDiff_halfTwistNormal : ContDiff ℝ ∞ halfTwistNormal := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t / 2 := contDiff_id.div_const 2
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (Real.contDiff_sin.comp h).neg.mul Real.contDiff_cos
  · exact (Real.contDiff_sin.comp h).neg.mul Real.contDiff_sin
  · exact Real.contDiff_cos.comp h

/-- After one turn of the core the normal field has the opposite sign. -/
theorem halfTwistNormal_add_two_pi (t : ℝ) :
    halfTwistNormal (t + 2 * Real.pi) = -halfTwistNormal t := by
  have e : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
  ext j
  fin_cases j <;> simp [halfTwistNormal, e]

/-- The normal field along the core has length one. -/
theorem norm_halfTwistNormal (t : ℝ) : ‖halfTwistNormal t‖ = 1 := by
  have h : ‖halfTwistNormal t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    show (-Real.sin (t / 2) * Real.cos t) ^ 2 + (-Real.sin (t / 2) * Real.sin t) ^ 2 +
      Real.cos (t / 2) ^ 2 = 1
    linear_combination Real.sin (t / 2) ^ 2 * Real.cos_sq_add_sin_sq t +
      Real.cos_sq_add_sin_sq (t / 2)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The field along the core is orthogonal to the tangent cones of the band: it is half the
gradient of `sin (t/2) · halfTwistLevel - cos (t/2) · halfTwistCoLevel`. -/
theorem inner_halfTwistNormal_eq_zero (t : ℝ) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ tangentConeAt ℝ halfTwistBand (unknotCurve t)) :
    inner ℝ (halfTwistNormal t) w = 0 := by
  have hpos : 0 < unknotCurve t 0 ^ 2 + unknotCurve t 1 ^ 2 := by
    show 0 < Real.cos t ^ 2 + Real.sin t ^ 2
    rw [Real.cos_sq_add_sin_sq]
    norm_num
  obtain ⟨D₁, hD₁, h₁⟩ := hasFDerivAt_halfTwistLevel hpos
  obtain ⟨D₂, hD₂, h₂⟩ := hasFDerivAt_halfTwistCoLevel hpos
  have hz := fderiv_eq_zero_of_mem_tangentConeAt
    ((hD₁.const_mul (Real.sin (t / 2))).sub (hD₂.const_mul (Real.cos (t / 2)))) ?_ hw
  · have hr : axisDist (unknotCurve t) = 1 := by
      rw [axisDist, show unknotCurve t 0 ^ 2 + unknotCurve t 1 ^ 2 = 1 from
        Real.cos_sq_add_sin_sq t, Real.sqrt_one]
    have e0 : unknotCurve t 0 = Real.cos t := rfl
    have e1 : unknotCurve t 1 = Real.sin t := rfl
    have e2 : unknotCurve t 2 = 0 := rfl
    simp only [sub_apply, smul_apply, smul_eq_mul, h₁, h₂,
      fderiv_axisDist_apply hpos, hr, e0, e1, e2] at hz
    rw [halfTwistNormal, inner_vec3]
    have hc : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      rw [← Real.cos_two_mul', show 2 * (t / 2) = t by ring]
    have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul, show 2 * (t / 2) = t by ring]
    rw [hc, hs] at hz ⊢
    linear_combination hz / 2 + ((Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) * w 0 *
        Real.sin (t / 2) + 2 * Real.sin (t / 2) * Real.cos (t / 2) * w 1 * Real.sin (t / 2) -
        Real.cos (t / 2) * w 2) / 2 * Real.cos_sq_add_sin_sq (t / 2)
  · refine eventually_mem_nhdsWithin.mono fun x hx => ?_
    obtain ⟨-, g1, g2, -⟩ := unknotCurve_mem_halfTwistBand t
    simp [hx.2.1, hx.2.2.1, g1, g2]

end Knot
