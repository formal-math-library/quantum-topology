/-
A band with one full twist: a surface whose Seifert form is not zero.
-/
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The band with one full twist

The band `Knot.twistedBand` is swept out by a segment of length `1` centred at the point
`(cos t, sin t, 0)` of the plane unit circle, orthogonal to the circle, that makes one full turn
around the circle as `t` runs once around it:

`twistedBand = { ((1 - s sin t) cos t, (1 - s sin t) sin t, s cos t) : |s| ≤ 1/2 }`.

It is an annulus whose two boundary circles are linked like the two circles of the Hopf link.  The
file collects the facts that make it a worked example of an oriented surface in `ℝ³` with a
Seifert form that is not zero:

* `Knot.mem_twistedBand_iff`: the band is cut out, off the `z`-axis, by one equation
  `bandLevel = 0` and one inequality `0 ≤ bandEdge`; `Knot.isSurfaceAt_twistedBand` and
  `Knot.isSurfaceWithEdgeAt_twistedBand` are the resulting charts;
* `Knot.bandLink`: its two boundary circles, directed in opposite senses, as a link, with
  `Knot.carrier_bandLink`;
* `Knot.bandHomeomorph`: the band is homeomorphic to `Circle × unitInterval`, so its first
  homology is free of rank one on the class of the core circle (`Knot.bandBasis`,
  `Knot.eq_one_of_basis_twistedBand`);
* `Knot.bandNormal`: a smooth vector field on `ℝ³` that is a unit normal field along the band,
  with `Knot.twistedBand_velocity`: it is orthogonal to the band and, with the directions of
  `Knot.bandLink`, it is the positive normal;
* `Knot.curveLinkingNumber_unknotCurve_bandNormal`: the core of the band has linking number `-1`
  with its push-off along this normal field;
* `Knot.curveLinkingNumber_pushOff_bandNormal`: so has every smooth closed curve of the band that
  goes once around it, in either direction.  The band retracts onto its core circle, and the
  push-off of the band by less than `1/2` does not meet the band
  (`Knot.bandLevel_add_smul_bandNormal_pos`), so the linking number does not change along the
  retraction (`Knot.linkingIntegral_pushOff_eq_core`); on the core circle the curve is the core
  after a change of parameter of degree `1` or `-1` (`Knot.linkingIntegral_comp_of_degree`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-! ### The band and its two defining functions -/

/-- The point `((1 - s σ) c, (1 - s σ) σ, s c)` of `ℝ³`.  For `c = cos t` and `σ = sin t` it is
the point at signed distance `s` from the point `(cos t, sin t, 0)` of the unit circle, in the
direction `(-sin t cos t, -sin t sin t, cos t)`, which is orthogonal to the circle and turns once
around it as `t` runs once around the circle. -/
def bandPoint (c σ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - s * σ) * c, (1 - s * σ) * σ, s * c]

/-- The band with one full twist around the unit circle of the plane `z = 0`: the points
`bandPoint (cos t) (sin t) s` with `|s| ≤ 1/2`. -/
def twistedBand : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ c σ s : ℝ, c ^ 2 + σ ^ 2 = 1 ∧ |s| ≤ 1 / 2 ∧ p = bandPoint c σ s}

/-- The distance of a point of `ℝ³` from the `z`-axis. -/
def axisDist (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

/-- A function on `ℝ³` that vanishes on the twisted band: `r x - x + z y`, with `r` the distance
from the `z`-axis. -/
def bandLevel (p : EuclideanSpace ℝ (Fin 3)) : ℝ := axisDist p * p 0 - p 0 + p 2 * p 1

/-- A function on `ℝ³` that, on the surface `bandLevel = 0`, is non-negative exactly on the
twisted band: `1/4` minus the squared distance from the unit circle of the plane `z = 0`. -/
def bandEdge (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * axisDist p - p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - 3 / 4

/-- The second coordinate of a point of the unit circle has absolute value at most `1`. -/
theorem abs_le_one_of_sq_add_sq_eq_one {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) : |σ| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- For `(c, σ)` on the unit circle and `|s| ≤ 1/2` the factor `1 - s σ` is at least `1/2`. -/
theorem one_sub_mul_pos {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    1 / 2 ≤ 1 - s * σ := by
  have h1 := abs_le_one_of_sq_add_sq_eq_one h
  have h2 : |s * σ| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |s| * |σ| ≤ 1 / 2 * 1 := mul_le_mul hs h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have := (abs_le.1 h2).2
  linarith

/-- The squared distance of `bandPoint c σ s` from the `z`-axis is `(1 - s σ) ^ 2`. -/
theorem bandPoint_sq {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (s : ℝ) :
    bandPoint c σ s 0 ^ 2 + bandPoint c σ s 1 ^ 2 = (1 - s * σ) ^ 2 := by
  simp only [bandPoint]
  show ((1 - s * σ) * c) ^ 2 + ((1 - s * σ) * σ) ^ 2 = (1 - s * σ) ^ 2
  linear_combination (1 - s * σ) ^ 2 * h

/-- The distance of `bandPoint c σ s` from the `z`-axis is `1 - s σ`. -/
theorem axisDist_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    axisDist (bandPoint c σ s) = 1 - s * σ := by
  rw [axisDist, bandPoint_sq h, Real.sqrt_sq (by linarith [one_sub_mul_pos h hs])]

/-- The function `bandLevel` vanishes at the points `bandPoint c σ s`. -/
theorem bandLevel_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    bandLevel (bandPoint c σ s) = 0 := by
  rw [bandLevel, axisDist_bandPoint h hs]
  show (1 - s * σ) * ((1 - s * σ) * c) - (1 - s * σ) * c + s * c * ((1 - s * σ) * σ) = 0
  ring

/-- The function `bandEdge` takes the value `1/4 - s ^ 2` at the point `bandPoint c σ s`. -/
theorem bandEdge_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    bandEdge (bandPoint c σ s) = 1 / 4 - s ^ 2 := by
  have h2 := bandPoint_sq h s
  rw [bandEdge, axisDist_bandPoint h hs]
  have h3 : bandPoint c σ s 2 = s * c := rfl
  rw [h3]
  linear_combination -h2 - s ^ 2 * h

/-- The twisted band is the part of the surface `bandLevel = 0` off the `z`-axis on which
`bandEdge` is non-negative. -/
theorem mem_twistedBand_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ twistedBand ↔ 0 < p 0 ^ 2 + p 1 ^ 2 ∧ bandLevel p = 0 ∧ 0 ≤ bandEdge p := by
  constructor
  · rintro ⟨c, σ, s, h, hs, rfl⟩
    refine ⟨?_, bandLevel_bandPoint h hs, ?_⟩
    · rw [bandPoint_sq h]
      have := one_sub_mul_pos h hs
      positivity
    · rw [bandEdge_bandPoint h hs]
      have := abs_le.1 hs
      nlinarith
  · rintro ⟨hp, hl, he⟩
    set r := axisDist p with hr
    have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hp.le
    have hr0 : 0 < r := Real.sqrt_pos.2 hp
    have hl' : r * p 0 - p 0 + p 2 * p 1 = 0 := hl
    have he' : 0 ≤ 2 * r - p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - 3 / 4 := he
    have hcs : (p 0 / r) ^ 2 + (p 1 / r) ^ 2 = 1 := by
      field_simp
      linarith
    have hA : (r - 1) * (p 0 / r) + p 2 * (p 1 / r) = 0 := by
      field_simp
      linarith
    have h1 : (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 1 / r) = -(r - 1) := by
      linear_combination (p 0 / r) * hA - (r - 1) * hcs
    have h2 : (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 0 / r) = p 2 := by
      linear_combination (-(p 1 / r)) * hA + p 2 * hcs
    have hs2 : (p 0 / r * p 2 - p 1 / r * (r - 1)) ^ 2 = p 2 ^ 2 + (r - 1) ^ 2 := by
      linear_combination (p 0 / r * p 2 - p 1 / r * (r - 1)) ^ 2 * (-hcs)
        + (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 0 / r) * h2
        + p 2 * h2
        + (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 1 / r) * h1 - (r - 1) * h1
    refine ⟨p 0 / r, p 1 / r, p 0 / r * p 2 - p 1 / r * (r - 1), hcs, ?_, ?_⟩
    · have hs4 : (p 0 / r * p 2 - p 1 / r * (r - 1)) ^ 2 ≤ 1 / 4 := by
        rw [hs2]
        nlinarith
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · ext j
      fin_cases j
      · show p 0 = (1 - (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 1 / r)) * (p 0 / r)
        rw [h1]
        field_simp
        ring
      · show p 1 = (1 - (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 1 / r)) * (p 1 / r)
        rw [h1]
        field_simp
        ring
      · show p 2 = (p 0 / r * p 2 - p 1 / r * (r - 1)) * (p 0 / r)
        rw [h2]

/-! ### Smoothness and differentials -/

/-- The part of `ℝ³` off the `z`-axis. -/
def offAxisSet : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 < p 0 ^ 2 + p 1 ^ 2}

/-- The complement of the `z`-axis is open. -/
theorem isOpen_offAxisSet : IsOpen offAxisSet := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
  exact isOpen_lt continuous_const h0

/-- The distance from the `z`-axis is continuous. -/
theorem continuous_axisDist : Continuous axisDist := by
  unfold axisDist
  fun_prop

/-- Each of the three coordinates is a smooth function on `ℝ³`. -/
theorem contDiff_coord_three (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- The distance from the `z`-axis is smooth off the `z`-axis. -/
theorem contDiffOn_axisDist : ContDiffOn ℝ ∞ axisDist offAxisSet := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 :=
    ((contDiff_coord_three 0).pow 2).add ((contDiff_coord_three 1).pow 2)
  exact h.contDiffOn.sqrt fun x hx => ne_of_gt hx

/-- The function `bandLevel` is smooth off the `z`-axis. -/
theorem contDiffOn_bandLevel : ContDiffOn ℝ ∞ bandLevel offAxisSet :=
  ((contDiffOn_axisDist.mul (contDiff_coord_three 0).contDiffOn).sub
    (contDiff_coord_three 0).contDiffOn).add
    ((contDiff_coord_three 2).mul (contDiff_coord_three 1)).contDiffOn

/-- The function `bandEdge` is smooth off the `z`-axis. -/
theorem contDiffOn_bandEdge : ContDiffOn ℝ ∞ bandEdge offAxisSet :=
  ((((contDiffOn_const.mul contDiffOn_axisDist).sub
    ((contDiff_coord_three 0).pow 2).contDiffOn).sub
    ((contDiff_coord_three 1).pow 2).contDiffOn).sub
    ((contDiff_coord_three 2).pow 2).contDiffOn).sub contDiffOn_const

/-- The distance from the `z`-axis is differentiable off the `z`-axis. -/
theorem differentiableAt_axisDist {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    DifferentiableAt ℝ axisDist p :=
  (contDiffOn_axisDist.contDiffAt (isOpen_offAxisSet.mem_nhds hp)).differentiableAt (by simp)

/-- The differential of the distance `r` from the `z`-axis, off the axis:
`v ↦ (x v₀ + y v₁) / r`. -/
theorem fderiv_axisDist_apply {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ axisDist p v = (p 0 * v 0 + p 1 * v 1) / axisDist p := by
  have h0 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h := (h0.add h1).sqrt (ne_of_gt hp)
  have hr0 : 0 < axisDist p := Real.sqrt_pos.2 hp
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  have e : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = axisDist p := rfl
  simp [e]
  field_simp

/-- The differential of `bandLevel` at a point off the `z`-axis, in coordinates. -/
theorem fderiv_bandLevel_apply {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bandLevel p v = (p 0 ^ 2 / axisDist p + axisDist p - 1) * v 0 +
      (p 0 * p 1 / axisDist p + p 2) * v 1 + p 1 * v 2 := by
  have hr := (differentiableAt_axisDist hp).hasFDerivAt
  have h0 := (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
  have h2 := (EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
  have h := ((hr.mul h0).sub h0).add (h2.mul h1)
  have hr0 : 0 < axisDist p := Real.sqrt_pos.2 hp
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp [fderiv_axisDist_apply hp]
  field_simp
  ring

/-- The differential of `bandEdge` at a point off the `z`-axis, in coordinates. -/
theorem fderiv_bandEdge_apply {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bandEdge p v = 2 * (p 0 * v 0 + p 1 * v 1) / axisDist p -
      2 * (p 0 * v 0 + p 1 * v 1 + p 2 * v 2) := by
  have hr := (differentiableAt_axisDist hp).hasFDerivAt
  have h0 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h2 := ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h := ((((hr.const_mul 2).sub h0).sub h1).sub h2).sub (hasFDerivAt_const (3 / 4 : ℝ) p)
  have hr0 : 0 < axisDist p := Real.sqrt_pos.2 hp
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp [fderiv_axisDist_apply hp]
  field_simp
  ring

/-- The function `bandLevel` is differentiable off the `z`-axis. -/
theorem differentiableAt_bandLevel {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    DifferentiableAt ℝ bandLevel p :=
  (contDiffOn_bandLevel.contDiffAt (isOpen_offAxisSet.mem_nhds hp)).differentiableAt (by simp)

/-- The function `bandEdge` is differentiable off the `z`-axis. -/
theorem differentiableAt_bandEdge {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    DifferentiableAt ℝ bandEdge p :=
  (contDiffOn_bandEdge.contDiffAt (isOpen_offAxisSet.mem_nhds hp)).differentiableAt (by simp)

/-! ### The differentials at the points of the band -/

/-- The differential of `bandLevel` at a point of the band: the inner product with the vector
`((1 - s σ) c² - s σ, (1 - s σ) c σ + s c, (1 - s σ) σ)`, which is normal to the band. -/
theorem fderiv_bandLevel_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bandLevel (bandPoint c σ s) v = ((1 - s * σ) * c ^ 2 - s * σ) * v 0 +
      ((1 - s * σ) * c * σ + s * c) * v 1 + (1 - s * σ) * σ * v 2 := by
  have hR := one_sub_mul_pos h hs
  have hp : 0 < bandPoint c σ s 0 ^ 2 + bandPoint c σ s 1 ^ 2 := by
    rw [bandPoint_sq h]
    positivity
  rw [fderiv_bandLevel_apply hp, axisDist_bandPoint h hs]
  have e0 : bandPoint c σ s 0 = (1 - s * σ) * c := rfl
  have e1 : bandPoint c σ s 1 = (1 - s * σ) * σ := rfl
  have e2 : bandPoint c σ s 2 = s * c := rfl
  rw [e0, e1, e2]
  have hR' : (1 - s * σ) ≠ 0 := by linarith
  field_simp
  ring

/-- The differential of `bandEdge` at a point of the band: `-2 s` times the inner product with
the direction `(-σ c, -σ², c)` across the band. -/
theorem fderiv_bandEdge_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bandEdge (bandPoint c σ s) v =
      -2 * s * (-(σ * c) * v 0 - σ ^ 2 * v 1 + c * v 2) := by
  have hR := one_sub_mul_pos h hs
  have hp : 0 < bandPoint c σ s 0 ^ 2 + bandPoint c σ s 1 ^ 2 := by
    rw [bandPoint_sq h]
    positivity
  rw [fderiv_bandEdge_apply hp, axisDist_bandPoint h hs]
  have e0 : bandPoint c σ s 0 = (1 - s * σ) * c := rfl
  have e1 : bandPoint c σ s 1 = (1 - s * σ) * σ := rfl
  have e2 : bandPoint c σ s 2 = s * c := rfl
  rw [e0, e1, e2]
  have hR' : (1 - s * σ) ≠ 0 := by linarith
  field_simp
  ring

/-- The squared length of the normal vector of the band at the point `bandPoint c σ s`. -/
theorem bandGrad_sq {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (s : ℝ) :
    ((1 - s * σ) * c ^ 2 - s * σ) ^ 2 + ((1 - s * σ) * c * σ + s * c) ^ 2 +
      ((1 - s * σ) * σ) ^ 2 = (1 - s * σ) ^ 2 + s ^ 2 := by
  linear_combination (1 + c ^ 2 + (-2) * c ^ 2 * σ * s + c ^ 2 * σ ^ 2 * s ^ 2 + (-2) * σ * s +
    σ ^ 2 * s ^ 2 + s ^ 2) * h

/-- The function `bandEdge` is continuous on all of `ℝ³`. -/
theorem continuous_bandEdge : Continuous bandEdge := by
  unfold bandEdge
  have := continuous_axisDist
  fun_prop

/-- Near a point of the twisted band at which `bandEdge` does not vanish, the band is a smooth
surface. -/
theorem isSurfaceAt_twistedBand {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistedBand)
    (he : bandEdge p ≠ 0) : IsSurfaceAt twistedBand p := by
  have hp' := mem_twistedBand_iff.1 hp
  obtain ⟨c, σ, s, h, hs, rfl⟩ := hp
  have hR := one_sub_mul_pos h hs
  refine isSurfaceAt_of_levelSet (U := offAxisSet ∩ {x | 0 < bandEdge x}) (f := bandLevel)
    (isOpen_offAxisSet.inter (isOpen_lt continuous_const continuous_bandEdge))
    ⟨hp'.1, lt_of_le_of_ne hp'.2.2 (Ne.symm he)⟩
    (contDiffOn_bandLevel.mono Set.inter_subset_left).contMDiffOn ?_ ?_
  · intro h0
    have h1 := fderiv_bandLevel_bandPoint h hs
      (!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
        EuclideanSpace ℝ (Fin 3))
    rw [mfderiv_eq_fderiv] at h0
    rw [h0] at h1
    have h2 := bandGrad_sq h s
    have h3 : (0 : ℝ) = ((1 - s * σ) * c ^ 2 - s * σ) * ((1 - s * σ) * c ^ 2 - s * σ) +
        ((1 - s * σ) * c * σ + s * c) * ((1 - s * σ) * c * σ + s * c) +
        (1 - s * σ) * σ * ((1 - s * σ) * σ) := h1
    nlinarith
  · ext x
    simp only [Set.mem_inter_iff, mem_twistedBand_iff, Set.mem_ofPred_eq, offAxisSet]
    constructor
    · rintro ⟨⟨-, h2, -⟩, h1⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨h1.1, h2, h1.2.le⟩, h1⟩

/-- Near a point of the twisted band at which `bandEdge` vanishes, the band is a smooth surface
whose boundary curve is the set of the points of the band at which `bandEdge` vanishes. -/
theorem isSurfaceWithEdgeAt_twistedBand {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistedBand)
    (he : bandEdge p = 0) :
    IsSurfaceWithEdgeAt twistedBand {x | x ∈ twistedBand ∧ bandEdge x = 0} p := by
  have hp' := mem_twistedBand_iff.1 hp
  obtain ⟨c, σ, s, h, hs, rfl⟩ := hp
  have hR := one_sub_mul_pos h hs
  rw [bandEdge_bandPoint h hs] at he
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at he
  refine isSurfaceWithEdgeAt_of_levelSet (U := offAxisSet) (f := bandLevel) (h := bandEdge)
    (v := (!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
      EuclideanSpace ℝ (Fin 3)))
    (w := (!₂[-(σ * c), -σ ^ 2, c] : EuclideanSpace ℝ (Fin 3)))
    isOpen_offAxisSet hp'.1 contDiffOn_bandLevel.contMDiffOn contDiffOn_bandEdge.contMDiffOn
    ?_ ?_ ?_ ?_ ?_
  · intro h0
    have h1 := fderiv_bandLevel_bandPoint h hs
      (!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
        EuclideanSpace ℝ (Fin 3))
    rw [mfderiv_eq_fderiv] at h0
    have h2 := bandGrad_sq h s
    have h3 : (0 : ℝ) = ((1 - s * σ) * c ^ 2 - s * σ) * ((1 - s * σ) * c ^ 2 - s * σ) +
        ((1 - s * σ) * c * σ + s * c) * ((1 - s * σ) * c * σ + s * c) +
        (1 - s * σ) * σ * ((1 - s * σ) * σ) := h0.symm.trans h1
    nlinarith
  · rw [mfderiv_eq_fderiv]
    refine (fderiv_bandLevel_bandPoint h hs _).trans ?_
    show ((1 - s * σ) * c ^ 2 - s * σ) * -(σ * c) + ((1 - s * σ) * c * σ + s * c) * -σ ^ 2 +
      (1 - s * σ) * σ * c = (0 : ℝ)
    linear_combination ((-1) * c * σ + c * σ ^ 2 * s) * h
  · rw [mfderiv_eq_fderiv]
    intro h0
    have h1 := fderiv_bandEdge_bandPoint h hs (!₂[-(σ * c), -σ ^ 2, c] : EuclideanSpace ℝ (Fin 3))
    have h3 : (0 : ℝ) = -2 * s * (-(σ * c) * -(σ * c) - σ ^ 2 * -σ ^ 2 + c * c) :=
      h0.symm.trans h1
    have h4 : -(σ * c) * -(σ * c) - σ ^ 2 * -σ ^ 2 + c * c = 1 := by
      linear_combination (1 + σ ^ 2) * h
    rw [h4] at h3
    exact hs0 (by linarith)
  · ext x
    simp only [Set.mem_inter_iff, mem_twistedBand_iff, Set.mem_ofPred_eq, offAxisSet]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h1⟩
      exact ⟨⟨h2, h3⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨⟨h1, h2, h3⟩, h1⟩
  · ext x
    simp only [Set.mem_inter_iff, mem_twistedBand_iff, Set.mem_ofPred_eq, offAxisSet]
    constructor
    · rintro ⟨⟨⟨-, h2, -⟩, h3⟩, h1⟩
      exact ⟨⟨h2, h3⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨⟨⟨h1, h2, h3.ge⟩, h3⟩, h1⟩

/-! ### The boundary link -/

/-- The coordinates `c`, `σ`, `s` of a point of the band are determined by the point. -/
theorem bandPoint_injective {c σ s c' σ' s' : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2)
    (h' : c' ^ 2 + σ' ^ 2 = 1) (hs' : |s'| ≤ 1 / 2) (e : bandPoint c σ s = bandPoint c' σ' s') :
    c = c' ∧ σ = σ' ∧ s = s' := by
  have hR := one_sub_mul_pos h hs
  have hR' := one_sub_mul_pos h' hs'
  have e0 : (1 - s * σ) * c = (1 - s' * σ') * c' :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have e1 : (1 - s * σ) * σ = (1 - s' * σ') * σ' :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have e2 : s * c = s' * c' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  have hsq : (1 - s * σ) ^ 2 = (1 - s' * σ') ^ 2 := by
    rw [← bandPoint_sq h s, ← bandPoint_sq h' s', e]
  have hRR : 1 - s * σ = 1 - s' * σ' := (sq_eq_sq₀ (by linarith) (by linarith)).1 hsq
  rw [← hRR] at e0 e1
  have hc : c = c' := mul_left_cancel₀ (by linarith) e0
  have hσ : σ = σ' := mul_left_cancel₀ (by linarith) e1
  subst hc hσ
  refine ⟨rfl, rfl, ?_⟩
  have h1 : (s - s') * c = 0 := by linarith
  have h2 : (s - s') * σ = 0 := by linarith
  have h3 : (s - s') ^ 2 = 0 := by
    linear_combination (s - s') * c * h1 + (s - s') * σ * h2 - (s - s') ^ 2 * h
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
  linarith

/-- The two boundary curves of the twisted band: the curve at `s = 1/2` run backwards,
`t ↦ bandPoint (cos t) (-sin t) (1/2)`, and the curve at `s = -1/2` run forwards,
`t ↦ bandPoint (cos t) (sin t) (-1/2)`. -/
def bandCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then bandPoint (Real.cos t) (-Real.sin t) (1 / 2)
  else bandPoint (Real.cos t) (Real.sin t) (-1 / 2)

/-- The first boundary curve in coordinates. -/
theorem bandCurve_zero (t : ℝ) : bandCurve 0 t =
    !₂[(1 + Real.sin t / 2) * Real.cos t, -((1 + Real.sin t / 2) * Real.sin t),
      Real.cos t / 2] := by
  ext j
  fin_cases j
  · show (1 - 1 / 2 * -Real.sin t) * Real.cos t = (1 + Real.sin t / 2) * Real.cos t
    ring
  · show (1 - 1 / 2 * -Real.sin t) * -Real.sin t = -((1 + Real.sin t / 2) * Real.sin t)
    ring
  · show 1 / 2 * Real.cos t = Real.cos t / 2
    ring

/-- The second boundary curve in coordinates. -/
theorem bandCurve_one (t : ℝ) : bandCurve 1 t =
    !₂[(1 + Real.sin t / 2) * Real.cos t, (1 + Real.sin t / 2) * Real.sin t,
      -(Real.cos t / 2)] := by
  ext j
  fin_cases j
  · show (1 - -1 / 2 * Real.sin t) * Real.cos t = (1 + Real.sin t / 2) * Real.cos t
    ring
  · show (1 - -1 / 2 * Real.sin t) * Real.sin t = (1 + Real.sin t / 2) * Real.sin t
    ring
  · show -1 / 2 * Real.cos t = -(Real.cos t / 2)
    ring

/-- The velocity of the first boundary curve. -/
theorem hasDerivAt_bandCurve_zero (t : ℝ) : HasDerivAt (bandCurve 0)
    (!₂[Real.cos t ^ 2 / 2 - (1 + Real.sin t / 2) * Real.sin t,
      -(Real.cos t * Real.sin t / 2 + (1 + Real.sin t / 2) * Real.cos t),
      -(Real.sin t / 2)] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [show bandCurve 0 = fun t => (!₂[(1 + Real.sin t / 2) * Real.cos t,
    -((1 + Real.sin t / 2) * Real.sin t), Real.cos t / 2] : EuclideanSpace ℝ (Fin 3)) from
    funext bandCurve_zero, hasDerivAt_euclidean_iff]
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  intro j
  fin_cases j
  · show HasDerivAt (fun s => (1 + Real.sin s / 2) * Real.cos s)
      (Real.cos t ^ 2 / 2 - (1 + Real.sin t / 2) * Real.sin t) t
    exact (((hs.div_const 2).const_add 1).mul hc).congr_deriv (by ring)
  · show HasDerivAt (fun s => -((1 + Real.sin s / 2) * Real.sin s))
      (-(Real.cos t * Real.sin t / 2 + (1 + Real.sin t / 2) * Real.cos t)) t
    exact ((((hs.div_const 2).const_add 1).mul hs).neg).congr_deriv (by ring)
  · show HasDerivAt (fun s => Real.cos s / 2) (-(Real.sin t / 2)) t
    exact (hc.div_const 2).congr_deriv (by ring)

/-- The velocity of the second boundary curve. -/
theorem hasDerivAt_bandCurve_one (t : ℝ) : HasDerivAt (bandCurve 1)
    (!₂[Real.cos t ^ 2 / 2 - (1 + Real.sin t / 2) * Real.sin t,
      Real.cos t * Real.sin t / 2 + (1 + Real.sin t / 2) * Real.cos t,
      Real.sin t / 2] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [show bandCurve 1 = fun t => (!₂[(1 + Real.sin t / 2) * Real.cos t,
    (1 + Real.sin t / 2) * Real.sin t, -(Real.cos t / 2)] : EuclideanSpace ℝ (Fin 3)) from
    funext bandCurve_one, hasDerivAt_euclidean_iff]
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  intro j
  fin_cases j
  · show HasDerivAt (fun s => (1 + Real.sin s / 2) * Real.cos s)
      (Real.cos t ^ 2 / 2 - (1 + Real.sin t / 2) * Real.sin t) t
    exact (((hs.div_const 2).const_add 1).mul hc).congr_deriv (by ring)
  · show HasDerivAt (fun s => (1 + Real.sin s / 2) * Real.sin s)
      (Real.cos t * Real.sin t / 2 + (1 + Real.sin t / 2) * Real.cos t) t
    exact (((hs.div_const 2).const_add 1).mul hs).congr_deriv (by ring)
  · show HasDerivAt (fun s => -(Real.cos s / 2)) (Real.sin t / 2) t
    exact ((hc.div_const 2).neg).congr_deriv (by ring)

/-- The two boundary curves are smooth. -/
theorem contDiff_bandCurve (i : Fin 2) : ContDiff ℝ ∞ (bandCurve i) := by
  have hs : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
  have hc : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have h0 : ContDiff ℝ ∞ (bandCurve 0) := by
    rw [funext bandCurve_zero, contDiff_euclidean]
    intro j
    fin_cases j
    · exact (contDiff_const.add (hs.div_const 2)).mul hc
    · exact ((contDiff_const.add (hs.div_const 2)).mul hs).neg
    · exact hc.div_const 2
  have h1 : ContDiff ℝ ∞ (bandCurve 1) := by
    rw [funext bandCurve_one, contDiff_euclidean]
    intro j
    fin_cases j
    · exact (contDiff_const.add (hs.div_const 2)).mul hc
    · exact (contDiff_const.add (hs.div_const 2)).mul hs
    · exact (hc.div_const 2).neg
  fin_cases i
  · exact h0
  · exact h1

/-- The two boundary curves have period `2π`. -/
theorem periodic_bandCurve (i : Fin 2) : Function.Periodic (bandCurve i) (2 * Real.pi) := by
  intro t
  fin_cases i <;> simp [bandCurve]

/-- The velocity of the two boundary curves vanishes nowhere. -/
theorem deriv_bandCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (bandCurve i) t ≠ 0 := by
  have hcs := Real.cos_sq_add_sin_sq t
  fin_cases i
  · show deriv (bandCurve 0) t ≠ 0
    rw [(hasDerivAt_bandCurve_zero t).deriv]
    intro h
    have h0 : Real.cos t ^ 2 / 2 - (1 + Real.sin t / 2) * Real.sin t = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 : -(Real.sin t / 2) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hs0 : Real.sin t = 0 := by linarith
    rw [hs0] at h0 hcs
    nlinarith
  · show deriv (bandCurve 1) t ≠ 0
    rw [(hasDerivAt_bandCurve_one t).deriv]
    intro h
    have h0 : Real.cos t ^ 2 / 2 - (1 + Real.sin t / 2) * Real.sin t = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 : Real.sin t / 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hs0 : Real.sin t = 0 := by linarith
    rw [hs0] at h0 hcs
    nlinarith

/-- Two parameters with the same cosine and sine differ by a multiple of `2π`. -/
theorem exists_int_of_cos_eq_of_sin_eq {s t : ℝ} (hc : Real.cos s = Real.cos t)
    (hs : Real.sin s = Real.sin t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  apply unknotCurve_injective
  simp [unknotCurve, hc, hs]

/-- The two boundary curves are disjoint, and each is injective modulo its period. -/
theorem bandCurve_injective {i j : Fin 2} {s t : ℝ} (h : bandCurve i s = bandCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hcs : ∀ u : ℝ, Real.cos u ^ 2 + (-Real.sin u) ^ 2 = 1 := fun u => by
    rw [neg_sq]
    exact Real.cos_sq_add_sin_sq u
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hhalf' : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_le]
  fin_cases i <;> fin_cases j
  · have h' : bandPoint (Real.cos s) (-Real.sin s) (1 / 2) =
        bandPoint (Real.cos t) (-Real.sin t) (1 / 2) := h
    obtain ⟨h1, h2, -⟩ := bandPoint_injective (hcs s) hhalf (hcs t) hhalf h'
    exact ⟨rfl, exists_int_of_cos_eq_of_sin_eq h1 (neg_injective h2)⟩
  · have h' : bandPoint (Real.cos s) (-Real.sin s) (1 / 2) =
        bandPoint (Real.cos t) (Real.sin t) (-1 / 2) := h
    obtain ⟨-, -, h3⟩ := bandPoint_injective (hcs s) hhalf (Real.cos_sq_add_sin_sq t) hhalf' h'
    norm_num at h3
  · have h' : bandPoint (Real.cos s) (Real.sin s) (-1 / 2) =
        bandPoint (Real.cos t) (-Real.sin t) (1 / 2) := h
    obtain ⟨-, -, h3⟩ := bandPoint_injective (Real.cos_sq_add_sin_sq s) hhalf' (hcs t) hhalf h'
    norm_num at h3
  · have h' : bandPoint (Real.cos s) (Real.sin s) (-1 / 2) =
        bandPoint (Real.cos t) (Real.sin t) (-1 / 2) := h
    obtain ⟨h1, h2, -⟩ := bandPoint_injective (Real.cos_sq_add_sin_sq s) hhalf'
      (Real.cos_sq_add_sin_sq t) hhalf' h'
    exact ⟨rfl, exists_int_of_cos_eq_of_sin_eq h1 h2⟩

/-- The link of the two boundary curves of the twisted band. -/
def bandLink : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff bandCurve contDiff_bandCurve periodic_bandCurve deriv_bandCurve_ne_zero
    (fun _ _ _ _ h => bandCurve_injective h)

/-- The image of the link of the two boundary curves is the set of the points of the twisted band
at which `bandEdge` vanishes. -/
theorem carrier_bandLink : bandLink.carrier = {x | x ∈ twistedBand ∧ bandEdge x = 0} := by
  have hcs : ∀ u : ℝ, Real.cos u ^ 2 + (-Real.sin u) ^ 2 = 1 := fun u => by
    rw [neg_sq]
    exact Real.cos_sq_add_sin_sq u
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hhalf' : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_le]
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    fin_cases i
    · refine ⟨⟨_, _, _, hcs t, hhalf, rfl⟩, ?_⟩
      show bandEdge (bandPoint (Real.cos t) (-Real.sin t) (1 / 2)) = 0
      rw [bandEdge_bandPoint (hcs t) hhalf]
      norm_num
    · refine ⟨⟨_, _, _, Real.cos_sq_add_sin_sq t, hhalf', rfl⟩, ?_⟩
      show bandEdge (bandPoint (Real.cos t) (Real.sin t) (-1 / 2)) = 0
      rw [bandEdge_bandPoint (Real.cos_sq_add_sin_sq t) hhalf']
      norm_num
  · rintro ⟨⟨c, σ, s, h, hs, rfl⟩, he⟩
    rw [bandEdge_bandPoint h hs] at he
    have hs2 : (s - 1 / 2) * (s + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 hs2 with h1 | h1
    · have hs' : s = 1 / 2 := by linarith
      have hm : (!₂[c, -σ, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeCircle := by
        refine ⟨?_, rfl⟩
        show c ^ 2 + (-σ) ^ 2 = 1
        rw [neg_sq]
        exact h
      rw [← range_unknotCurve] at hm
      obtain ⟨t, ht⟩ := hm
      have hc : Real.cos t = c := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
      have hσ : Real.sin t = -σ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) ht
      refine ⟨0, t, ?_⟩
      show bandPoint (Real.cos t) (-Real.sin t) (1 / 2) = bandPoint c σ s
      rw [hc, hσ, neg_neg, hs']
    · have hs' : s = -1 / 2 := by linarith
      have hm : (!₂[c, σ, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeCircle := ⟨h, rfl⟩
      rw [← range_unknotCurve] at hm
      obtain ⟨t, ht⟩ := hm
      have hc : Real.cos t = c := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
      have hσ : Real.sin t = σ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) ht
      refine ⟨1, t, ?_⟩
      show bandPoint (Real.cos t) (Real.sin t) (-1 / 2) = bandPoint c σ s
      rw [hc, hσ, hs']

/-! ### The band as a product of the circle and an interval -/

/-- The real and imaginary parts of a point of the unit circle. -/
theorem re_sq_add_im_sq_circle (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith

/-- The parametrisation of the twisted band by the circle and the unit interval: the point `z` of
the circle and the number `u ∈ [0, 1]` go to `bandPoint (re z) (im z) (u - 1/2)`. -/
def bandParam (q : Circle × unitInterval) : twistedBand :=
  ⟨bandPoint (q.1 : ℂ).re (q.1 : ℂ).im ((q.2 : ℝ) - 1 / 2),
    ⟨_, _, _, re_sq_add_im_sq_circle q.1,
      abs_le.2 ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩, rfl⟩⟩

/-- The parametrisation of the twisted band in coordinates. -/
theorem bandParam_coe (q : Circle × unitInterval) :
    (bandParam q : EuclideanSpace ℝ (Fin 3)) =
      bandPoint (q.1 : ℂ).re (q.1 : ℂ).im ((q.2 : ℝ) - 1 / 2) := rfl

/-- The parametrisation of the twisted band is continuous. -/
theorem continuous_bandParam : Continuous bandParam := by
  refine Continuous.subtype_mk ?_ _
  unfold bandPoint
  fun_prop

/-- The parametrisation of the twisted band is injective. -/
theorem bandParam_injective : Function.Injective bandParam := by
  rintro ⟨z, u⟩ ⟨z', u'⟩ h
  have h' : bandPoint (z : ℂ).re (z : ℂ).im ((u : ℝ) - 1 / 2) =
      bandPoint (z' : ℂ).re (z' : ℂ).im ((u' : ℝ) - 1 / 2) := congrArg Subtype.val h
  obtain ⟨h1, h2, h3⟩ := bandPoint_injective (re_sq_add_im_sq_circle z)
    (abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩) (re_sq_add_im_sq_circle z')
    (abs_le.2 ⟨by linarith [u'.2.1], by linarith [u'.2.2]⟩) h'
  exact Prod.ext (Circle.ext (Complex.ext h1 h2)) (Subtype.ext (by linarith))

/-- The parametrisation reaches every point of the twisted band. -/
theorem bandParam_surjective : Function.Surjective bandParam := by
  rintro ⟨x, c, σ, s, h, hs, rfl⟩
  have hm : (!₂[c, σ, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeCircle := ⟨h, rfl⟩
  rw [← range_unknotCurve] at hm
  obtain ⟨t, ht⟩ := hm
  have hc : Real.cos t = c := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
  have hσ : Real.sin t = σ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) ht
  have hs' := abs_le.1 hs
  refine ⟨(Circle.exp t, ⟨s + 1 / 2, by constructor <;> linarith⟩), ?_⟩
  apply Subtype.ext
  rw [bandParam_coe]
  have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [hre, him, hc, hσ, add_sub_cancel_right]

/-- The twisted band is homeomorphic to the product of the circle and the unit interval. -/
def bandHomeomorph : twistedBand ≃ₜ Circle × unitInterval :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective bandParam ⟨bandParam_injective, bandParam_surjective⟩)
    continuous_bandParam).symm

/-- The coordinates of a point given by the parametrisation of the twisted band. -/
theorem bandHomeomorph_param (q : Circle × unitInterval) : bandHomeomorph (bandParam q) = q :=
  (Equiv.ofBijective bandParam ⟨bandParam_injective, bandParam_surjective⟩).symm_apply_apply q

/-- The unit circle of the plane `z = 0`, the core of the twisted band, as a closed curve in the
band. -/
def bandCore : C(Circle, twistedBand) :=
  ⟨fun z => bandParam (z, ⟨1 / 2, by constructor <;> norm_num⟩),
    continuous_bandParam.comp (by fun_prop)⟩

/-- The core of the twisted band is the curve `t ↦ (cos t, sin t, 0)`. -/
theorem bandCore_exp (t : ℝ) :
    (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = unknotCurve t := by
  show (bandParam (Circle.exp t, ⟨1 / 2, _⟩) : EuclideanSpace ℝ (Fin 3)) = unknotCurve t
  rw [bandParam_coe]
  have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [hre, him]
  ext j
  fin_cases j <;> simp [unknotCurve, bandPoint]

/-- In the coordinates of the band its core runs once around. -/
theorem degree_bandCore :
    Circle.degree ((ContinuousMap.fst.comp
      (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp bandCore) = 1 := by
  have e : (ContinuousMap.fst.comp
      (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp bandCore =
      ContinuousMap.id Circle := by
    ext z
    show ((bandHomeomorph (bandParam (z, _))).1 : ℂ) = z
    rw [bandHomeomorph_param]
  rw [e, Circle.degree_id]

/-- The abelianised fundamental group of the twisted band has a basis with one element, the class
of its core. -/
def bandBasis (x₀ : twistedBand) :
    Module.Basis (Fin 1) ℤ (Additive (Abelianization (FundamentalGroup twistedBand x₀))) :=
  haveI := simplyConnectedSpace_unitInterval
  FundamentalGroup.circleProdBasis bandHomeomorph x₀

/-- The element of the basis `bandBasis` is the class of an element of the fundamental group that
represents the core of the band. -/
theorem exists_representsLoop_bandCore (x₀ : twistedBand) (i : Fin 1) :
    ∃ g : FundamentalGroup twistedBand x₀, FundamentalGroup.RepresentsLoop g bandCore ∧
      bandBasis x₀ i = Additive.ofMul (Abelianization.of g) :=
  haveI := simplyConnectedSpace_unitInterval
  FundamentalGroup.exists_representsLoop_circleProdBasis bandHomeomorph x₀ bandCore
    degree_bandCore i

/-- Every basis of the abelianised fundamental group of the twisted band has one element. -/
theorem eq_one_of_basis_twistedBand {x₀ : twistedBand} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup twistedBand x₀)))) :
    r = 1 :=
  haveI := simplyConnectedSpace_unitInterval
  FundamentalGroup.eq_one_of_basis_circleProd bandHomeomorph b

/-! ### The normal field -/

/-- A smooth vector field on `ℝ³` that restricts to a unit normal field of the twisted band: off
the `z`-axis it is a positive multiple of the gradient of `bandLevel`, and it is cut off to zero
near the `z`-axis, away from the band. -/
def bandNormal (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.smoothTransition (8 * (p 0 ^ 2 + p 1 ^ 2) - 1) /
      Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + (axisDist p - 1) ^ 2 + p 2 ^ 2)) •
    !₂[p 0 ^ 2 / axisDist p + axisDist p - 1, p 0 * p 1 / axisDist p + p 2, p 1]

/-- The normal field at the points of the band. -/
theorem bandNormal_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    bandNormal (bandPoint c σ s) = (1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2)) •
      (!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
        EuclideanSpace ℝ (Fin 3)) := by
  have hR := one_sub_mul_pos h hs
  have hsq := bandPoint_sq h s
  have e0 : bandPoint c σ s 0 = (1 - s * σ) * c := rfl
  have e1 : bandPoint c σ s 1 = (1 - s * σ) * σ := rfl
  have e2 : bandPoint c σ s 2 = s * c := rfl
  have h1 :
      Real.smoothTransition (8 * (bandPoint c σ s 0 ^ 2 + bandPoint c σ s 1 ^ 2) - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [hsq]
    nlinarith
  have h2 : bandPoint c σ s 0 ^ 2 + bandPoint c σ s 1 ^ 2 +
      (axisDist (bandPoint c σ s) - 1) ^ 2 + bandPoint c σ s 2 ^ 2 = (1 - s * σ) ^ 2 + s ^ 2 := by
    rw [hsq, axisDist_bandPoint h hs, e2]
    linear_combination s ^ 2 * h
  have hR' : (1 - s * σ) ≠ 0 := by linarith
  rw [bandNormal, h1, h2, axisDist_bandPoint h hs, e0, e1, e2]
  congr 1
  ext j
  fin_cases j
  · show ((1 - s * σ) * c) ^ 2 / (1 - s * σ) + (1 - s * σ) - 1 = (1 - s * σ) * c ^ 2 - s * σ
    field_simp
    ring
  · show (1 - s * σ) * c * ((1 - s * σ) * σ) / (1 - s * σ) + s * c =
      (1 - s * σ) * c * σ + s * c
    field_simp
  · rfl

/-- The inner product of a vector given by its coordinates with another vector. -/
theorem inner_vec3 (a b c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) w = a * w 0 + b * w 1 + c * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The normal field has length one at the points of the band. -/
theorem norm_bandNormal {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistedBand) :
    ‖bandNormal p‖ = 1 := by
  obtain ⟨c, σ, s, h, hs, rfl⟩ := hp
  have hR := one_sub_mul_pos h hs
  have hD : 0 < (1 - s * σ) ^ 2 + s ^ 2 := by positivity
  rw [bandNormal_bandPoint h hs, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have e : ‖(!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
      EuclideanSpace ℝ (Fin 3)) 0‖ ^ 2 +
      ‖(!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
      EuclideanSpace ℝ (Fin 3)) 1‖ ^ 2 +
      ‖(!₂[(1 - s * σ) * c ^ 2 - s * σ, (1 - s * σ) * c * σ + s * c, (1 - s * σ) * σ] :
      EuclideanSpace ℝ (Fin 3)) 2‖ ^ 2 = (1 - s * σ) ^ 2 + s ^ 2 := by
    rw [← bandGrad_sq h s]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [e, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hD).ne']

/-- The normal field is smooth on `ℝ³`. -/
theorem contDiff_bandNormal : ContDiff ℝ ∞ bandNormal := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge (p 0 ^ 2 + p 1 ^ 2) (1 / 8) with hp | hp
  · have hev : bandNormal =ᶠ[𝓝 p] fun _ => 0 := by
      have ho : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1 / 8} := by
        have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
        exact isOpen_lt h0 continuous_const
      filter_upwards [ho.mem_nhds hp] with x hx
      have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 / 8 := hx
      rw [bandNormal, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hp' : 0 < p 0 ^ 2 + p 1 ^ 2 := by linarith
    have hr : ContDiffAt ℝ ∞ axisDist p :=
      contDiffOn_axisDist.contDiffAt (isOpen_offAxisSet.mem_nhds hp')
    have hr0 : axisDist p ≠ 0 := (Real.sqrt_pos.2 hp').ne'
    have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) p :=
      fun i => (contDiff_coord_three i).contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) p :=
      ((hc 0).pow 2).add ((hc 1).pow 2)
    have hD : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + (axisDist x - 1) ^ 2 + x 2 ^ 2)) p := by
      refine ((hu.add ((hr.sub contDiffAt_const).pow 2)).add ((hc 2).pow 2)).sqrt ?_
      have := sq_nonneg (axisDist p - 1)
      have := sq_nonneg (p 2)
      nlinarith
    have hD0 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + (axisDist p - 1) ^ 2 + p 2 ^ 2) ≠ 0 := by
      apply (Real.sqrt_pos.2 _).ne'
      have := sq_nonneg (axisDist p - 1)
      have := sq_nonneg (p 2)
      nlinarith
    have hθ : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
        Real.smoothTransition (8 * (x 0 ^ 2 + x 1 ^ 2) - 1)) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_const.mul hu).sub contDiffAt_const)
    refine (hθ.div hD hD0).smul ?_
    rw [contDiffAt_euclidean]
    intro j
    fin_cases j
    · exact ((((hc 0).pow 2).div hr hr0).add hr).sub contDiffAt_const
    · exact (((hc 0).mul (hc 1)).div hr hr0).add (hc 2)
    · exact hc 1

/-! ### Curves in the band: the normal field is normal, and positive for the boundary link -/

/-- The determinant of a vector, a multiple of a second vector and a third vector, the last two
given by their coordinates. -/
theorem det_vec3 (w : EuclideanSpace ℝ (Fin 3)) (k n0 n1 n2 l0 l1 l2 : ℝ) :
    (Matrix.of ![w.ofLp, (k • (!₂[n0, n1, n2] : EuclideanSpace ℝ (Fin 3))).ofLp,
      (!₂[l0, l1, l2] : EuclideanSpace ℝ (Fin 3)).ofLp]).det =
      k * (w 0 * (n1 * l2 - n2 * l1) - w 1 * (n0 * l2 - n2 * l0) + w 2 * (n0 * l1 - n1 * l0)) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- At the point `bandPoint c σ s` of the band, the determinant of a vector `w`, the normal
vector and the velocity of the curve `s = const` is the squared length of the normal vector times
the component of `w` across the band. -/
theorem band_det_identity {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (s w0 w1 w2 : ℝ) :
    w0 * (((1 - s * σ) * c * σ + s * c) * -(s * σ) -
        (1 - s * σ) * σ * (-(s * c * σ) + (1 - s * σ) * c)) -
      w1 * (((1 - s * σ) * c ^ 2 - s * σ) * -(s * σ) -
        (1 - s * σ) * σ * (-(s * c ^ 2) - (1 - s * σ) * σ)) +
      w2 * (((1 - s * σ) * c ^ 2 - s * σ) * (-(s * c * σ) + (1 - s * σ) * c) -
        ((1 - s * σ) * c * σ + s * c) * (-(s * c ^ 2) - (1 - s * σ) * σ)) =
      ((1 - s * σ) ^ 2 + s ^ 2) * (-(σ * c) * w0 - σ ^ 2 * w1 + c * w2) := by
  linear_combination ((-2) * c * σ * s * w2 + c * σ ^ 2 * s ^ 2 * w2 + c * s ^ 2 * w2 + c * w2) * h

/-- For a curve that stays in the twisted band from time `0` on, with velocity `w` at time `0`:
the velocity is orthogonal to the normal field, and if the curve starts at the point
`bandLink i t` of the boundary then the determinant of `w`, the normal vector and the velocity of
the boundary curve is non-negative. -/
theorem twistedBand_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ twistedBand) (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    inner ℝ (bandNormal (γ 0)) w = 0 ∧
      ∀ (i : Fin 2) (t : ℝ), γ 0 = bandLink i t →
        0 ≤ (Matrix.of ![w.ofLp, (bandNormal (γ 0)).ofLp, (deriv (bandLink i) t).ofLp]).det := by
  have hp0 := hγ 0 le_rfl
  have hp' := mem_twistedBand_iff.1 hp0
  have hL : fderiv ℝ bandLevel (γ 0) w = 0 := by
    have h1 : HasDerivWithinAt (fun s => bandLevel (γ s)) (fderiv ℝ bandLevel (γ 0) w)
        (Set.Ici 0) 0 :=
      (differentiableAt_bandLevel hp'.1).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw
    have h2 : HasDerivWithinAt (fun s => bandLevel (γ s)) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => (mem_twistedBand_iff.1 (hγ s hs)).2.1) hp'.2.1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2
  have hE : bandEdge (γ 0) = 0 → 0 ≤ fderiv ℝ bandEdge (γ 0) w := by
    intro he
    have h1 : HasDerivWithinAt (fun s => bandEdge (γ s)) (fderiv ℝ bandEdge (γ 0) w)
        (Set.Ici 0) 0 :=
      (differentiableAt_bandEdge hp'.1).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw
    have h2 := nonpos_of_hasDerivWithinAt_Ici (g := fun s => -bandEdge (γ s)) h1.neg
      (fun s hs => by
        have := (mem_twistedBand_iff.1 (hγ s hs)).2.2
        show -bandEdge (γ s) ≤ -bandEdge (γ 0)
        rw [he]
        linarith)
    linarith
  obtain ⟨c, σ, s, h, hs, hp⟩ := hp0
  rw [hp] at hL hE ⊢
  rw [fderiv_bandLevel_bandPoint h hs] at hL
  rw [fderiv_bandEdge_bandPoint h hs, bandEdge_bandPoint h hs] at hE
  have hcs : ∀ u : ℝ, Real.cos u ^ 2 + (-Real.sin u) ^ 2 = 1 := fun u => by
    rw [neg_sq]
    exact Real.cos_sq_add_sin_sq u
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hhalf' : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_le]
  refine ⟨?_, fun i t h0 => ?_⟩
  · rw [bandNormal_bandPoint h hs, inner_smul_left, inner_vec3, hL, mul_zero]
  · have hR := one_sub_mul_pos h hs
    have hD : 0 < (1 - s * σ) ^ 2 + s ^ 2 := by positivity
    have hk : 0 ≤ 1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) := by positivity
    have key := band_det_identity h s (w 0) (w 1) (w 2)
    fin_cases i
    · have h0' : bandPoint c σ s = bandPoint (Real.cos t) (-Real.sin t) (1 / 2) := h0
      obtain ⟨rfl, rfl, rfl⟩ := bandPoint_injective h hs (hcs t) hhalf h0'
      have hE' := hE (by norm_num)
      show 0 ≤ (Matrix.of ![w.ofLp, (bandNormal (bandPoint (Real.cos t) (-Real.sin t)
        (1 / 2))).ofLp, (deriv (bandCurve 0) t).ofLp]).det
      rw [bandNormal_bandPoint h hs, (hasDerivAt_bandCurve_zero t).deriv, det_vec3]
      refine mul_nonneg hk ?_
      have hm : 0 ≤ -(-(-Real.sin t * Real.cos t) * w 0 - (-Real.sin t) ^ 2 * w 1 +
          Real.cos t * w 2) := by linarith
      have hprod := mul_nonneg hD.le hm
      linarith
    · have h0' : bandPoint c σ s = bandPoint (Real.cos t) (Real.sin t) (-1 / 2) := h0
      obtain ⟨rfl, rfl, rfl⟩ := bandPoint_injective h hs (Real.cos_sq_add_sin_sq t) hhalf' h0'
      have hE' := hE (by norm_num)
      show 0 ≤ (Matrix.of ![w.ofLp, (bandNormal (bandPoint (Real.cos t) (Real.sin t)
        (-1 / 2))).ofLp, (deriv (bandCurve 1) t).ofLp]).det
      rw [bandNormal_bandPoint h hs, (hasDerivAt_bandCurve_one t).deriv, det_vec3]
      refine mul_nonneg hk ?_
      have hm : 0 ≤ -(Real.sin t * Real.cos t) * w 0 - Real.sin t ^ 2 * w 1 +
          Real.cos t * w 2 := by linarith
      have hprod := mul_nonneg hD.le hm
      linarith

/-! ### The push-off of the core -/

/-- Along the core of the band the normal field is `t ↦ (cos t cos t, cos t sin t, sin t)`. -/
theorem bandNormal_unknotCurve (t : ℝ) : bandNormal (unknotCurve t) =
    !₂[Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t] := by
  have e : unknotCurve t = bandPoint (Real.cos t) (Real.sin t) 0 := by
    ext j
    fin_cases j <;> simp [unknotCurve, bandPoint]
  rw [e, bandNormal_bandPoint (Real.cos_sq_add_sin_sq t) (by norm_num)]
  ext j
  fin_cases j <;> simp
  ring

/-- The push-off of the core of the band along the normal field is the curve `twistedCurve ε`. -/
theorem unknotCurve_add_smul_bandNormal (ε t : ℝ) :
    unknotCurve t + ε • bandNormal (unknotCurve t) = twistedCurve ε t := by
  rw [bandNormal_unknotCurve]
  ext j
  fin_cases j <;> simp [unknotCurve, twistedCurve] <;> ring

/-- For `0 < ε ≤ 1` the Gauss linking integral of the plane unit circle and the curve
`twistedCurve ε` is `-4π`, the value for the two circles of the Hopf link. -/
theorem linkingIntegral_unknotCurve_twistedCurve {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    linkingIntegral unknotCurve (twistedCurve ε) = -(4 * Real.pi) := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => unknotCurve p.2 :=
    (contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out
  have he : ContDiff ℝ ∞ fun u : ℝ => ε + Real.smoothTransition u * (1 - ε) :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun u t => twistedCurve (ε + Real.smoothTransition u * (1 - ε)) t) hu
    ((contDiff_twistedCurve he).of_le ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve) (fun u => periodic_twistedCurve _)
    (fun u s t => by
      have hs := hσ u
      have hpos : 0 < ε + Real.smoothTransition u * (1 - ε) := by
        have := mul_nonneg hs.1 (sub_nonneg.2 h1)
        linarith
      have hlt : ε + Real.smoothTransition u * (1 - ε) < 2 := by
        have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 h1)
        linarith
      exact unknotCurve_ne_twistedCurve hpos hlt s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at k1
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun a t => twistedHomotopy a t) hu
    (contDiff_twistedHomotopy.of_le ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve)
    (fun a t => by simp [twistedHomotopy])
    (fun a s t => unknotCurve_ne_twistedHomotopy a s t) 1 0
  have e1 : (fun t => twistedHomotopy 1 t) = twistedCurve 1 := twistedHomotopy_one
  have e0 : (fun t => twistedHomotopy 0 t) = xzCircle 1 := twistedHomotopy_zero
  rw [e1, e0] at k2
  rw [k1, k2]
  have k3 := linkingIntegral_hopfCurve (show (0 : Fin 2) ≠ 1 by decide)
  rwa [hopfCurve_zero, hopfCurve_one] at k3

/-- The core of the twisted band has linking number `-1` with its push-off by `ε ∈ (0, 1]` along
the normal field. -/
theorem curveLinkingNumber_unknotCurve_bandNormal {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    curveLinkingNumber unknotCurve (fun t => unknotCurve t + ε • bandNormal (unknotCurve t)) =
      -1 := by
  rw [show (fun t => unknotCurve t + ε • bandNormal (unknotCurve t)) = twistedCurve ε from
    funext (unknotCurve_add_smul_bandNormal ε)]
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1)
    (by rw [linkingIntegral_unknotCurve_twistedCurve h0 h1]; push_cast; ring)

/-! ### The push-off of the band does not meet the band -/

/-- The polynomial identity behind `bandLevel_add_smul_bandNormal_pos`. -/
theorem band_pushOff_identity {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (s e : ℝ) :
    ((1 - s * σ) * (1 + e * c) - 1) * (c * ((1 - s * σ) * (1 + e * c)) - e * s * σ) +
      (s * c + e * (1 - s * σ) * σ) * (σ * ((1 - s * σ) * (1 + e * c)) + e * s * c) =
      e * ((1 - s * σ) * ((1 - s * σ) * (1 + e * c)) + s ^ 2) := by
  linear_combination (c * e ^ 2 - 2 * c * e ^ 2 * σ * s + c * e ^ 2 * σ ^ 2 * s ^ 2 + e -
    2 * e * σ * s + e * σ ^ 2 * s ^ 2 + e * s ^ 2) * h

/-- The squared distance from the `z`-axis of the push-off of a point of the band. -/
theorem band_pushOff_sq {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (s e : ℝ) :
    (c * ((1 - s * σ) * (1 + e * c)) - e * s * σ) ^ 2 +
      (σ * ((1 - s * σ) * (1 + e * c)) + e * s * c) ^ 2 =
      ((1 - s * σ) * (1 + e * c)) ^ 2 + e ^ 2 * s ^ 2 := by
  linear_combination (1 + 2 * c * e - 4 * c * e * σ * s + 2 * c * e * σ ^ 2 * s ^ 2 +
    c ^ 2 * e ^ 2 - 2 * c ^ 2 * e ^ 2 * σ * s + c ^ 2 * e ^ 2 * σ ^ 2 * s ^ 2 + e ^ 2 * s ^ 2 -
    2 * σ * s + σ ^ 2 * s ^ 2) * h

/-- The push-off of a point of the twisted band by `ε ∈ (0, 1/2)` along the normal field lies
strictly on the positive side of the surface `bandLevel = 0`; in particular it is not a point of
the band. -/
theorem bandLevel_add_smul_bandNormal_pos {c σ s ε : ℝ} (h : c ^ 2 + σ ^ 2 = 1)
    (hs : |s| ≤ 1 / 2) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    0 < bandLevel (bandPoint c σ s + ε • bandNormal (bandPoint c σ s)) := by
  have hR := one_sub_mul_pos h hs
  have hD : 0 < (1 - s * σ) ^ 2 + s ^ 2 := by positivity
  have hsqrt : 1 / 2 ≤ Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε * (1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2)) := ⟨_, rfl⟩
  have hk0 : 0 < 1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) := by positivity
  have hk2 : 1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he0 : 0 < e := he ▸ mul_pos h0 hk0
  have he1 : e < 1 := by
    rw [he]
    nlinarith
  have hc1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hec : 0 < 1 + e * c := by
    have := abs_le.1 hc1
    nlinarith
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = (1 - s * σ) * (1 + e * c) := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := hr₁ ▸ mul_pos (by linarith) hec
  obtain ⟨p, hp⟩ : ∃ p, p = bandPoint c σ s + ε • bandNormal (bandPoint c σ s) := ⟨_, rfl⟩
  rw [← hp]
  have hx : p 0 = c * r₁ - e * s * σ := by
    rw [hp, bandNormal_bandPoint h hs, hr₁, he]
    show (1 - s * σ) * c + ε * (1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) *
      ((1 - s * σ) * c ^ 2 - s * σ)) = _
    ring
  have hy : p 1 = σ * r₁ + e * s * c := by
    rw [hp, bandNormal_bandPoint h hs, hr₁, he]
    show (1 - s * σ) * σ + ε * (1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) *
      ((1 - s * σ) * c * σ + s * c)) = _
    ring
  have hz : p 2 = s * c + e * (1 - s * σ) * σ := by
    rw [hp, bandNormal_bandPoint h hs, he]
    show s * c + ε * (1 / Real.sqrt ((1 - s * σ) ^ 2 + s ^ 2) * ((1 - s * σ) * σ)) = _
    ring
  have hsq : p 0 ^ 2 + p 1 ^ 2 = r₁ ^ 2 + e ^ 2 * s ^ 2 := by
    rw [hx, hy, hr₁]
    exact band_pushOff_sq h s e
  have key : (r₁ - 1) * p 0 + p 2 * p 1 = e * ((1 - s * σ) * r₁ + s ^ 2) := by
    rw [hx, hy, hz, hr₁]
    exact band_pushOff_identity h s e
  obtain ⟨R, hRdef⟩ : ∃ R, R = axisDist p := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hRdef ▸ Real.sqrt_nonneg _
  have hR2 : R ^ 2 = r₁ ^ 2 + e ^ 2 * s ^ 2 := by
    rw [hRdef, axisDist, Real.sq_sqrt (by rw [hsq]; positivity), hsq]
  have hRr : r₁ ≤ R := by nlinarith
  have hxR : -R ≤ p 0 := by
    have : p 0 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p 1)]
    exact (abs_le.1 (abs_le_of_sq_le_sq this hR0)).1
  show 0 < axisDist p * p 0 - p 0 + p 2 * p 1
  rw [← hRdef]
  have hA : 0 ≤ (R - r₁) * (R + p 0) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ r₁ * (R - r₁) := mul_nonneg hr₁0.le (by linarith)
  have hC : 0 < e * ((1 - s * σ) * r₁) := mul_pos he0 (mul_pos (by linarith) hr₁0)
  have hE : 0 ≤ e * s ^ 2 * (1 - e) := mul_nonneg (mul_nonneg he0.le (sq_nonneg s)) (by linarith)
  nlinarith

/-! ### Coordinates on the band -/

/-- The cosine of the angle around the `z`-axis of a point of `ℝ³` off this axis. -/
def bandCos (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 / axisDist p

/-- The sine of the angle around the `z`-axis of a point of `ℝ³` off this axis. -/
def bandSin (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 1 / axisDist p

/-- The signed distance of a point of the twisted band from the core circle, measured along the
segment of the band through the point. -/
def bandHeight (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bandCos p * p 2 - bandSin p * (axisDist p - 1)

/-- The point `bandPoint c σ s` lies at the angle with cosine `c`. -/
theorem bandCos_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    bandCos (bandPoint c σ s) = c := by
  have hR := one_sub_mul_pos h hs
  rw [bandCos, axisDist_bandPoint h hs]
  show (1 - s * σ) * c / (1 - s * σ) = c
  field_simp

/-- The point `bandPoint c σ s` lies at the angle with sine `σ`. -/
theorem bandSin_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    bandSin (bandPoint c σ s) = σ := by
  have hR := one_sub_mul_pos h hs
  rw [bandSin, axisDist_bandPoint h hs]
  show (1 - s * σ) * σ / (1 - s * σ) = σ
  field_simp

/-- The point `bandPoint c σ s` lies at the signed distance `s` from the core circle. -/
theorem bandHeight_bandPoint {c σ s : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hs : |s| ≤ 1 / 2) :
    bandHeight (bandPoint c σ s) = s := by
  rw [bandHeight, bandCos_bandPoint h hs, bandSin_bandPoint h hs, axisDist_bandPoint h hs]
  show c * (s * c) - σ * (1 - s * σ - 1) = s
  linear_combination s * h

/-- A point of the twisted band is recovered from its three coordinates. -/
theorem bandPoint_coords {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistedBand) :
    bandPoint (bandCos p) (bandSin p) (bandHeight p) = p ∧
      bandCos p ^ 2 + bandSin p ^ 2 = 1 ∧ |bandHeight p| ≤ 1 / 2 := by
  obtain ⟨c, σ, s, h, hs, rfl⟩ := hp
  rw [bandCos_bandPoint h hs, bandSin_bandPoint h hs, bandHeight_bandPoint h hs]
  exact ⟨rfl, h, hs⟩

/-- The cosine of the angle around the `z`-axis is smooth off the axis. -/
theorem contDiffOn_bandCos : ContDiffOn ℝ ∞ bandCos offAxisSet :=
  (contDiff_coord_three 0).contDiffOn.div contDiffOn_axisDist
    fun _ hx => (Real.sqrt_pos.2 hx).ne'

/-- The sine of the angle around the `z`-axis is smooth off the axis. -/
theorem contDiffOn_bandSin : ContDiffOn ℝ ∞ bandSin offAxisSet :=
  (contDiff_coord_three 1).contDiffOn.div contDiffOn_axisDist
    fun _ hx => (Real.sqrt_pos.2 hx).ne'

/-- The third coordinate on the band is smooth off the `z`-axis. -/
theorem contDiffOn_bandHeight : ContDiffOn ℝ ∞ bandHeight offAxisSet :=
  (contDiffOn_bandCos.mul (contDiff_coord_three 2).contDiffOn).sub
    (contDiffOn_bandSin.mul (contDiffOn_axisDist.sub contDiffOn_const))

/-- The point `bandPoint c σ s` depends smoothly on `c`, `σ` and `s`. -/
theorem contDiff_bandPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f g k : X → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hk : ContDiff ℝ n k) :
    ContDiff ℝ n fun x => bandPoint (f x) (g x) (k x) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_const.sub (hk.mul hg)).mul hf
  · exact (contDiff_const.sub (hk.mul hg)).mul hg
  · exact hk.mul hf

/-! ### Retraction of a closed curve of the band onto the core -/

/-- A closed curve of the twisted band and its push-off by `ε ∈ (0, 1/2)` along the normal field
have the same Gauss linking integral as the projection of the curve to the core circle and the
push-off of this projection: the band retracts onto its core, and along the retraction the curve
stays disjoint from its push-off. -/
theorem linkingIntegral_pushOff_eq_core {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ ∞ α) (hper : Function.Periodic α (2 * Real.pi))
    (hmem : ∀ t, α t ∈ twistedBand) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    linkingIntegral α (fun t => α t + ε • bandNormal (α t)) =
      linkingIntegral (fun t => bandPoint (bandCos (α t)) (bandSin (α t)) 0)
        (fun t => bandPoint (bandCos (α t)) (bandSin (α t)) 0 +
          ε • bandNormal (bandPoint (bandCos (α t)) (bandSin (α t)) 0)) := by
  have hoff : ∀ t, α t ∈ offAxisSet := fun t => (mem_twistedBand_iff.1 (hmem t)).1
  have hC : ContDiff ℝ ∞ fun t => bandCos (α t) := contDiffOn_bandCos.comp_contDiff hα hoff
  have hS : ContDiff ℝ ∞ fun t => bandSin (α t) := contDiffOn_bandSin.comp_contDiff hα hoff
  have hH : ContDiff ℝ ∞ fun t => bandHeight (α t) := contDiffOn_bandHeight.comp_contDiff hα hoff
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hg₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => bandPoint (bandCos (α p.2)) (bandSin (α p.2))
      ((1 - Real.smoothTransition p.1) * bandHeight (α p.2)) :=
    (contDiff_bandPoint (hC.comp contDiff_snd) (hS.comp contDiff_snd)
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        (hH.comp contDiff_snd))).of_le ENat.LEInfty.out
  have hmem' : ∀ u t, |(1 - Real.smoothTransition u) * bandHeight (α t)| ≤ 1 / 2 := by
    intro u t
    rw [abs_mul]
    have h2 := (bandPoint_coords (hmem t)).2.2
    have h3 : |1 - Real.smoothTransition u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hσ u).1, (hσ u).2]
    calc |1 - Real.smoothTransition u| * |bandHeight (α t)| ≤ 1 * (1 / 2) :=
          mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => bandPoint (bandCos (α t)) (bandSin (α t))
      ((1 - Real.smoothTransition u) * bandHeight (α t)))
    (g₂ := fun u t => bandPoint (bandCos (α t)) (bandSin (α t))
      ((1 - Real.smoothTransition u) * bandHeight (α t)) +
        ε • bandNormal (bandPoint (bandCos (α t)) (bandSin (α t))
          ((1 - Real.smoothTransition u) * bandHeight (α t))))
    hg₁ (hg₁.add (((contDiff_bandNormal.of_le ENat.LEInfty.out).comp hg₁).const_smul ε))
    (fun u t => by simp only [hper t])
    (fun u t => by simp only [hper t])
    (fun u s t he => by
      have hl := bandLevel_bandPoint (bandPoint_coords (hmem s)).2.1 (hmem' u s)
      have hpos := bandLevel_add_smul_bandNormal_pos (bandPoint_coords (hmem t)).2.1 (hmem' u t)
        h0 h1
      rw [← he, hl] at hpos
      exact lt_irrefl _ hpos) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul, sub_self,
    zero_mul] at key
  simp only [(bandPoint_coords (hmem _)).1] at key
  exact key

/-! ### Closed curves of the band that go once around it -/

/-- The Gauss linking integral of two disjoint closed curves does not change when both are run
through the same change of parameter that advances by one period over a period. -/
theorem linkingIntegral_comp_reparam {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : Function.Periodic c₁ (2 * Real.pi)) (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hne : ∀ s t, c₁ s ≠ c₂ t) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hθd : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) :
    linkingIntegral (fun t => c₁ (θ t)) (fun t => c₂ (θ t)) = linkingIntegral c₁ c₂ := by
  have e₁ : ContDiff ℝ 2 fun s => coords3 (c₁ s) := coords3.contDiff.comp h₁
  have e₂ : ContDiff ℝ 2 fun s => coords3 (c₂ s) := coords3.contDiff.comp h₂
  exact GaussLinking.gaussLinking_comp_reparam (c₁ := fun s => coords3 (c₁ s))
    (c₂ := fun t => coords3 (c₂ t)) (φ₁ := θ) (φ₂ := θ) (T := 2 * Real.pi) e₁ e₂
    (fun s => congrArg coords3 (hp₁ s)) (fun t => congrArg coords3 (hp₂ t))
    (fun s t h => hne s t (coords3_injective h)) hθ hθ hθd hθd

/-- The Gauss linking integral of two disjoint closed curves does not change when both are run
through the same change of parameter of degree `1` or `-1`. -/
theorem linkingIntegral_comp_of_degree {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : Function.Periodic c₁ (2 * Real.pi)) (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hne : ∀ s t, c₁ s ≠ c₂ t) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) {d : ℤ}
    (hd : d = 1 ∨ d = -1) (hθd : ∀ t, θ (t + 2 * Real.pi) = θ t + d * (2 * Real.pi)) :
    linkingIntegral (fun t => c₁ (θ t)) (fun t => c₂ (θ t)) = linkingIntegral c₁ c₂ := by
  rcases hd with rfl | rfl
  · exact linkingIntegral_comp_reparam h₁ h₂ hp₁ hp₂ hne hθ fun t => by
      rw [hθd t]
      push_cast
      ring
  · have hneg : ContDiff ℝ 2 (fun s : ℝ => -s) := contDiff_neg
    have hp₁' : Function.Periodic (fun s => c₁ (-s)) (2 * Real.pi) := fun s => by
      show c₁ (-(s + 2 * Real.pi)) = c₁ (-s)
      rw [neg_add, ← sub_eq_add_neg]
      exact hp₁.sub_eq (-s)
    have hp₂' : Function.Periodic (fun s => c₂ (-s)) (2 * Real.pi) := fun s => by
      show c₂ (-(s + 2 * Real.pi)) = c₂ (-s)
      rw [neg_add, ← sub_eq_add_neg]
      exact hp₂.sub_eq (-s)
    have key := linkingIntegral_comp_reparam (c₁ := fun s => c₁ (-s)) (c₂ := fun s => c₂ (-s))
      (θ := fun t => -θ t) (h₁.comp hneg) (h₂.comp hneg) hp₁' hp₂' (fun s t => hne (-s) (-t))
      hθ.neg (fun t => by
        rw [hθd t]
        push_cast
        ring)
    simp only [neg_neg] at key
    rw [key, linkingIntegral_comp_neg_left _ hp₁, linkingIntegral_comp_neg_right _ hp₂, neg_neg]

/-- The circle coordinate of a point of the twisted band under the homeomorphism of the band with
`Circle × unitInterval` has real part `bandCos` and imaginary part `bandSin`. -/
theorem bandHomeomorph_fst (p : twistedBand) :
    ((bandHomeomorph p).1 : ℂ).re = bandCos p ∧ ((bandHomeomorph p).1 : ℂ).im = bandSin p := by
  have hq : bandParam (bandHomeomorph p) = p := bandHomeomorph.symm_apply_apply p
  have hq' : (p : EuclideanSpace ℝ (Fin 3)) = bandPoint ((bandHomeomorph p).1 : ℂ).re
      ((bandHomeomorph p).1 : ℂ).im (((bandHomeomorph p).2 : ℝ) - 1 / 2) := by
    rw [← bandParam_coe, hq]
  have h := re_sq_add_im_sq_circle (bandHomeomorph p).1
  have hs : |(((bandHomeomorph p).2 : ℝ) - 1 / 2)| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [(bandHomeomorph p).2.2.1], by linarith [(bandHomeomorph p).2.2.2]⟩
  rw [hq', bandCos_bandPoint h hs, bandSin_bandPoint h hs]
  exact ⟨rfl, rfl⟩

/-- A smooth closed curve of the twisted band that goes once around the band, in either
direction, has linking number `-1` with its push-off by `ε ∈ (0, 1/2)` along the normal field:
the Seifert form of the band takes the value `-1` on a generator of its first homology. -/
theorem curveLinkingNumber_pushOff_bandNormal {a : C(Circle, twistedBand)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hdeg : Circle.degree ((ContinuousMap.fst.comp
        (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp a) = 1 ∨
      Circle.degree ((ContinuousMap.fst.comp
        (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp a) = -1)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    curveLinkingNumber (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • bandNormal (a (Circle.exp t))) = -1 := by
  have hmem : ∀ t : ℝ, (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ twistedBand :=
    fun t => (a (Circle.exp t)).2
  have hper : Function.Periodic (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (2 * Real.pi) := fun t => by
    show (a (Circle.exp (t + 2 * Real.pi)) : EuclideanSpace ℝ (Fin 3)) = a (Circle.exp t)
    rw [Circle.exp_add_two_pi]
  have hoff : ∀ t : ℝ, (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ offAxisSet :=
    fun t => (mem_twistedBand_iff.1 (hmem t)).1
  have hC : ContDiff ℝ ∞ fun t : ℝ => bandCos (a (Circle.exp t)) :=
    contDiffOn_bandCos.comp_contDiff ha hoff
  have hS : ContDiff ℝ ∞ fun t : ℝ => bandSin (a (Circle.exp t)) :=
    contDiffOn_bandSin.comp_contDiff ha hoff
  -- the projection to the core circle is the core circle after a change of parameter
  have hκ : ContDiff ℝ ∞ fun t : ℝ =>
      bandPoint (bandCos (a (Circle.exp t))) (bandSin (a (Circle.exp t))) 0 :=
    contDiff_bandPoint hC hS contDiff_const
  have hrange : Set.range (fun t : ℝ =>
      bandPoint (bandCos (a (Circle.exp t))) (bandSin (a (Circle.exp t))) 0) ⊆
      Set.range unknotCurve := by
    rintro _ ⟨t, rfl⟩
    rw [range_unknotCurve]
    refine ⟨?_, ?_⟩
    · show ((1 - 0 * bandSin (a (Circle.exp t))) * bandCos (a (Circle.exp t))) ^ 2 +
        ((1 - 0 * bandSin (a (Circle.exp t))) * bandSin (a (Circle.exp t))) ^ 2 = 1
      have := (bandPoint_coords (hmem t)).2.1
      linear_combination this
    · show 0 * bandCos (a (Circle.exp t)) = 0
      exact zero_mul _
  obtain ⟨θ, hθ, hθκ⟩ := Link.exists_contDiff_lift_of_range_subset contDiff_unknotCurve
    periodic_unknotCurve deriv_unknotCurve_ne_zero (fun s t h => unknotCurve_injective h) hκ hrange
  have hcos : ∀ t, Real.cos (θ t) = bandCos (a (Circle.exp t)) := fun t => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hθκ t)
    have e : (1 - 0 * bandSin (a (Circle.exp t))) * bandCos (a (Circle.exp t)) =
        Real.cos (θ t) := this
    linarith
  have hsin : ∀ t, Real.sin (θ t) = bandSin (a (Circle.exp t)) := fun t => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hθκ t)
    have e : (1 - 0 * bandSin (a (Circle.exp t))) * bandSin (a (Circle.exp t)) =
        Real.sin (θ t) := this
    linarith
  have hlift : ∀ t, Circle.exp (θ t) = ((ContinuousMap.fst.comp
      (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp a) (Circle.exp t) := by
    intro t
    obtain ⟨hre, him⟩ := bandHomeomorph_fst (a (Circle.exp t))
    apply Circle.ext
    apply Complex.ext
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos]
      exact hre.symm
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
      exact him.symm
  have hθd := Circle.lift_add_two_pi hθ.continuous hlift
  have hε2 : ε < 2 := by linarith
  have htw : ContDiff ℝ 2 (twistedCurve ε) := by
    rw [show twistedCurve ε = fun t => unknotCurve t + ε • bandNormal (unknotCurve t) from
      (funext (unknotCurve_add_smul_bandNormal ε)).symm]
    exact ((contDiff_unknotCurve.add ((contDiff_bandNormal.comp contDiff_unknotCurve).const_smul
      ε))).of_le ENat.LEInfty.out
  have key := linkingIntegral_comp_of_degree (contDiff_unknotCurve.of_le ENat.LEInfty.out) htw
    periodic_unknotCurve (periodic_twistedCurve ε) (unknotCurve_ne_twistedCurve h0 hε2)
    (hθ.of_le ENat.LEInfty.out) hdeg hθd
  have hint := linkingIntegral_pushOff_eq_core ha hper hmem h0 h1
  simp only [hθκ, unknotCurve_add_smul_bandNormal] at hint
  rw [key, linkingIntegral_unknotCurve_twistedCurve h0 (by linarith)] at hint
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1)
    (by rw [hint]; push_cast; ring)

end Knot
