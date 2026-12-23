/-
The half-twisted band of the standard crossing as a level set.
-/
import Canon.Lemmas.Knot.BandPosition
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.SqrtSign

/-!
# The half-twisted band of the standard crossing

The band `Knot.crossingBand σ`, `σ = ± 1`, is the part `z² ≤ (hill v)²`, `u² ≤ v²` of the zero set
of `Knot.crossingLevel σ = u hill v + σ z v`, in the coordinates `u = x + y`, `v = y - x`.  Its two
edges `Knot.crossingEdge σ` are the two strands of the standard crossing (`σ = 1`) or their
mirror images (`σ = -1`).

The band is straightened by one diffeomorphism of `ℝ³`: for `h = hill v` the map
`Knot.bandStraighten σ : (x, y, z) ↦ (w, τ, v)` with
`w = (σ h u + v z) / (v² + h²)` and `τ = (- v u + σ h z) / (v² + h²)` is, for fixed `v`, linear
in `(u, z)`, with inverse `(u, z) = τ (- v, σ h) + w (σ h, v)`.  The band is the set `w = 0`,
`|τ| ≤ 1` and its edges are the curves `w = 0`, `τ = ± 1`.  So the band is a smooth surface with
edge, the image of a flat strip.

## Main definitions

* `Knot.crossingLevel σ`, `Knot.crossingEdge σ`: the equation of the band, and its edges.
* `Knot.bandStraighten σ`, `Knot.bandStraightenDiffeo σ hσ`: the straightening.

## Main results

* `Knot.mem_crossingBand_iff`, `Knot.mem_crossingEdge_iff`: the band and its edges, straightened.
* `Knot.cornerRegion_subset_crossingBand`, `Knot.mem_cornerRegion_of_mem_crossingBand`,
  `Knot.mem_crossingEdge_iff_mem_smoothingArcs`: away from the crossing the band is the corner
  region of the standard smoothing, and its edges are the smoothing arcs.
* `Knot.isCompact_crossingBand_inter`, `Knot.isConnected_crossingBand_inter`: the part of the
  band in the standard ball is compact and connected.
* `Knot.isSurfaceAt_crossingBand`, `Knot.isSurfaceWithEdgeAt_crossingBand`: the band is a smooth
  surface with boundary curve its edges.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

open Skein

/-- The function whose zero set carries the band `crossingBand σ`: with `u = x + y`,
`v = y - x`, the function `u hill v + σ z v`. -/
def crossingLevel (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 + p 1) * Skein.hill (p 1 - p 0) + σ * p 2 * (p 1 - p 0)

/-- The two boundary curves of the band `crossingBand σ`: the curves `(t, 0, σ hill t)` and
`(0, t, -σ hill t)`.  For `σ = 1` this is `Knot.crossingArcs`, for `σ = -1` its mirror image. -/
def crossingEdge (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = σ * Skein.hill (p 0)} ∪ {p | p 0 = 0 ∧ p 2 = -(σ * Skein.hill (p 1))}

/-- The two signs have square one. -/
theorem sq_eq_one_of_eq_or {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The denominator of the straightening of the half-twisted bands is positive. -/
theorem sq_add_hill_sq_pos (v : ℝ) : 0 < v ^ 2 + hill v ^ 2 := by
  by_cases h : |v| < 1
  · have := hill_pos_iff.2 h
    positivity
  · have h1 : 1 ≤ |v| := not_lt.1 h
    have h2 : 1 ≤ v ^ 2 := by
      rw [← sq_abs]
      nlinarith
    nlinarith [sq_nonneg (hill v)]

/-- The straightening of the half-twisted band `Knot.crossingBand σ`, for `σ = ± 1`: with
`u = x + y`, `v = y - x`, `h = hill v`, the map
`(x, y, z) ↦ ((σ h u + v z) / (v² + h²), (- v u + σ h z) / (v² + h²), v)`.  For fixed `v` it is
linear in `(u, z)`, and the band is the set where the first coordinate vanishes and the second
has absolute value at most `1`. -/
def bandStraighten (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(σ * hill (p 1 - p 0) * (p 0 + p 1) + (p 1 - p 0) * p 2) /
      ((p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2),
    (-(p 1 - p 0) * (p 0 + p 1) + σ * hill (p 1 - p 0) * p 2) /
      ((p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2),
    p 1 - p 0]

/-- The first coordinate of the straightening. -/
theorem bandStraighten_zero (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bandStraighten σ p 0 = (σ * hill (p 1 - p 0) * (p 0 + p 1) + (p 1 - p 0) * p 2) /
      ((p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2) := rfl

/-- The second coordinate of the straightening. -/
theorem bandStraighten_one (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bandStraighten σ p 1 = (-(p 1 - p 0) * (p 0 + p 1) + σ * hill (p 1 - p 0) * p 2) /
      ((p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2) := rfl

/-- The third coordinate of the straightening. -/
@[simp]
theorem bandStraighten_two (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bandStraighten σ p 2 = p 1 - p 0 := rfl

/-- The inverse of the straightening of the half-twisted band: with `h = hill v`, the map
`(w, τ, v) ↦ (x, y, z)` with `x + y = - v τ + σ h w`, `y - x = v` and `z = σ h τ + v w`. -/
def bandStraightenInv (σ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(-q 2 * q 1 + σ * hill (q 2) * q 0 - q 2) / 2,
    (-q 2 * q 1 + σ * hill (q 2) * q 0 + q 2) / 2,
    σ * hill (q 2) * q 1 + q 2 * q 0]

/-- The first coordinate of the inverse of the straightening. -/
theorem bandStraightenInv_zero (σ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    bandStraightenInv σ q 0 = (-q 2 * q 1 + σ * hill (q 2) * q 0 - q 2) / 2 := rfl

/-- The second coordinate of the inverse of the straightening. -/
theorem bandStraightenInv_one (σ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    bandStraightenInv σ q 1 = (-q 2 * q 1 + σ * hill (q 2) * q 0 + q 2) / 2 := rfl

/-- The third coordinate of the inverse of the straightening. -/
theorem bandStraightenInv_two (σ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    bandStraightenInv σ q 2 = σ * hill (q 2) * q 1 + q 2 * q 0 := rfl

/-- The coordinates `x + y` and `z` of a point in terms of its straightening. -/
theorem add_eq_and_two_eq_of_bandStraighten {σ : ℝ} (hσ : σ ^ 2 = 1)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p 0 + p 1 = -(p 1 - p 0) * bandStraighten σ p 1 +
        σ * hill (p 1 - p 0) * bandStraighten σ p 0 ∧
      p 2 = σ * hill (p 1 - p 0) * bandStraighten σ p 1 + (p 1 - p 0) * bandStraighten σ p 0 := by
  have hD := (sq_add_hill_sq_pos (p 1 - p 0)).ne'
  rw [bandStraighten_zero, bandStraighten_one]
  constructor
  · field_simp
    linear_combination (-(p 0 + p 1) * hill (p 1 - p 0) ^ 2) * hσ
  · field_simp
    linear_combination (-p 2 * hill (p 1 - p 0) ^ 2) * hσ

/-- The inverse of the straightening is a left inverse. -/
theorem bandStraightenInv_bandStraighten {σ : ℝ} (hσ : σ ^ 2 = 1)
    (p : EuclideanSpace ℝ (Fin 3)) : bandStraightenInv σ (bandStraighten σ p) = p := by
  obtain ⟨hu, hz⟩ := add_eq_and_two_eq_of_bandStraighten hσ p
  ext i
  fin_cases i
  · change (-bandStraighten σ p 2 * bandStraighten σ p 1 +
      σ * hill (bandStraighten σ p 2) * bandStraighten σ p 0 - bandStraighten σ p 2) / 2 = p 0
    rw [bandStraighten_two, ← hu]
    ring
  · change (-bandStraighten σ p 2 * bandStraighten σ p 1 +
      σ * hill (bandStraighten σ p 2) * bandStraighten σ p 0 + bandStraighten σ p 2) / 2 = p 1
    rw [bandStraighten_two, ← hu]
    ring
  · change σ * hill (bandStraighten σ p 2) * bandStraighten σ p 1 +
      bandStraighten σ p 2 * bandStraighten σ p 0 = p 2
    rw [bandStraighten_two, ← hz]

/-- The inverse of the straightening is a right inverse. -/
theorem bandStraighten_bandStraightenInv {σ : ℝ} (hσ : σ ^ 2 = 1)
    (q : EuclideanSpace ℝ (Fin 3)) : bandStraighten σ (bandStraightenInv σ q) = q := by
  have hD := (sq_add_hill_sq_pos (q 2)).ne'
  have hv : bandStraightenInv σ q 1 - bandStraightenInv σ q 0 = q 2 := by
    rw [bandStraightenInv_zero, bandStraightenInv_one]
    ring
  have hu : bandStraightenInv σ q 0 + bandStraightenInv σ q 1 =
      -q 2 * q 1 + σ * hill (q 2) * q 0 := by
    rw [bandStraightenInv_zero, bandStraightenInv_one]
    ring
  ext i
  fin_cases i
  · change bandStraighten σ (bandStraightenInv σ q) 0 = q 0
    rw [bandStraighten_zero, hv, hu, bandStraightenInv_two]
    field_simp
    linear_combination (q 0 * hill (q 2) ^ 2) * hσ
  · change bandStraighten σ (bandStraightenInv σ q) 1 = q 1
    rw [bandStraighten_one, hv, hu, bandStraightenInv_two]
    field_simp
    linear_combination (q 1 * hill (q 2) ^ 2) * hσ
  · exact hv

/-- The straightening of the half-twisted band is smooth. -/
theorem contDiff_bandStraighten (σ : ℝ) : ContDiff ℝ ∞ (bandStraighten σ) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hv : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 - p 0 := (hp 1).sub (hp 0)
  have hu : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 + p 1 := (hp 0).add (hp 1)
  have hh : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => hill (p 1 - p 0) :=
    contDiff_hill.comp hv
  have hD : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      (p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2 := (hv.pow 2).add (hh.pow 2)
  fin_cases i
  · exact (((contDiff_const.mul hh).mul hu).add (hv.mul (hp 2))).div hD
      fun p => (sq_add_hill_sq_pos _).ne'
  · exact ((hv.neg.mul hu).add ((contDiff_const.mul hh).mul (hp 2))).div hD
      fun p => (sq_add_hill_sq_pos _).ne'
  · exact hv

/-- The inverse of the straightening of the half-twisted band is smooth. -/
theorem contDiff_bandStraightenInv (σ : ℝ) : ContDiff ℝ ∞ (bandStraightenInv σ) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hh : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => hill (q 2) :=
    contDiff_hill.comp (hp 2)
  have hU : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      -q 2 * q 1 + σ * hill (q 2) * q 0 :=
    ((hp 2).neg.mul (hp 1)).add ((contDiff_const.mul hh).mul (hp 0))
  fin_cases i
  · exact (hU.sub (hp 2)).div_const 2
  · exact (hU.add (hp 2)).div_const 2
  · exact ((contDiff_const.mul hh).mul (hp 1)).add ((hp 2).mul (hp 0))

/-- The straightening of the half-twisted band `Knot.crossingBand σ`, `σ = ± 1`, as a
diffeomorphism of `ℝ³`. -/
def bandStraightenDiffeo (σ : ℝ) (hσ : σ ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := bandStraighten σ
  invFun := bandStraightenInv σ
  left_inv := bandStraightenInv_bandStraighten hσ
  right_inv := bandStraighten_bandStraightenInv hσ
  contMDiff_toFun := (contDiff_bandStraighten σ).contMDiff
  contMDiff_invFun := (contDiff_bandStraightenInv σ).contMDiff

/-- The inverse of the diffeomorphism of the straightening. -/
@[simp]
theorem coe_bandStraightenDiffeo_symm (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ⇑(bandStraightenDiffeo σ hσ).symm = bandStraightenInv σ := rfl

/-- **The half-twisted band, straightened.**  A point lies on the half-twisted band exactly when
the first coordinate of its straightening vanishes and the second has absolute value at most
`1`. -/
theorem mem_crossingBand_iff {σ : ℝ} (hσ : σ ^ 2 = 1) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ crossingBand σ ↔ bandStraighten σ p 0 = 0 ∧ |bandStraighten σ p 1| ≤ 1 := by
  have hD := sq_add_hill_sq_pos (p 1 - p 0)
  obtain ⟨hu, hz⟩ := add_eq_and_two_eq_of_bandStraighten hσ p
  constructor
  · rintro ⟨hf, hz2, hu2⟩
    have hw : bandStraighten σ p 0 = 0 := by
      rw [bandStraighten_zero, div_eq_zero_iff]
      left
      linear_combination σ * hf - (p 2 * (p 1 - p 0)) * hσ
    refine ⟨hw, ?_⟩
    rw [hw, mul_zero, add_zero] at hu hz
    have h1 : bandStraighten σ p 1 ^ 2 * ((p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2) ≤
        (p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2 := by
      have e : bandStraighten σ p 1 ^ 2 * ((p 1 - p 0) ^ 2 + hill (p 1 - p 0) ^ 2) =
          (p 0 + p 1) ^ 2 + p 2 ^ 2 := by
        rw [hu, hz]
        linear_combination (-(hill (p 1 - p 0) ^ 2 * bandStraighten σ p 1 ^ 2)) * hσ
      rw [e]
      linarith
    have h2 : bandStraighten σ p 1 ^ 2 ≤ 1 := le_of_mul_le_mul_right (by linarith) hD
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  · rintro ⟨hw, hτ⟩
    rw [hw, mul_zero, add_zero] at hu hz
    have hτ2 : bandStraighten σ p 1 ^ 2 ≤ 1 := by
      have := abs_le_one_iff_mul_self_le_one.1 hτ
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hu, hz]
      linear_combination ((p 1 - p 0) * hill (p 1 - p 0) * bandStraighten σ p 1) * hσ
    · rw [hz]
      have e : (σ * hill (p 1 - p 0) * bandStraighten σ p 1) ^ 2 =
          hill (p 1 - p 0) ^ 2 * bandStraighten σ p 1 ^ 2 := by
        linear_combination (hill (p 1 - p 0) ^ 2 * bandStraighten σ p 1 ^ 2) * hσ
      rw [e]
      nlinarith [sq_nonneg (hill (p 1 - p 0))]
    · rw [hu]
      nlinarith [sq_nonneg (p 1 - p 0)]

/-- **The edges of the half-twisted band, straightened.**  A point lies on an edge of the
half-twisted band exactly when the first coordinate of its straightening vanishes and the second
has absolute value `1`. -/
theorem mem_crossingEdge_iff {σ : ℝ} (hσ : σ ^ 2 = 1) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ crossingEdge σ ↔ bandStraighten σ p 0 = 0 ∧ |bandStraighten σ p 1| = 1 := by
  have hD := sq_add_hill_sq_pos (p 1 - p 0)
  obtain ⟨hu, hz⟩ := add_eq_and_two_eq_of_bandStraighten hσ p
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hv : p 1 - p 0 = -p 0 := by rw [h1, zero_sub]
      rw [bandStraighten_zero, bandStraighten_one, hv, hill_neg, h1, h2, add_zero]
      rw [hv, hill_neg] at hD
      refine ⟨?_, ?_⟩
      · rw [div_eq_zero_iff]
        left
        ring
      · have e : (-(-p 0) * p 0 + σ * hill (p 0) * (σ * hill (p 0))) /
            ((-p 0) ^ 2 + hill (p 0) ^ 2) = 1 := by
          rw [div_eq_one_iff_eq hD.ne']
          linear_combination (hill (p 0) ^ 2) * hσ
        rw [e, abs_one]
    · have hv : p 1 - p 0 = p 1 := by rw [h1, sub_zero]
      rw [bandStraighten_zero, bandStraighten_one, hv, h1, h2, zero_add]
      rw [hv] at hD
      refine ⟨?_, ?_⟩
      · rw [div_eq_zero_iff]
        left
        ring
      · have e : (-p 1 * p 1 + σ * hill (p 1) * -(σ * hill (p 1))) / (p 1 ^ 2 + hill (p 1) ^ 2) =
            -1 := by
          rw [div_eq_iff hD.ne']
          linear_combination (-(hill (p 1) ^ 2)) * hσ
        rw [e, abs_neg, abs_one]
  · rintro ⟨hw, hτ⟩
    rw [hw, mul_zero, add_zero] at hu hz
    rcases (abs_eq (zero_le_one' ℝ)).1 hτ with h | h
    · rw [h, mul_one] at hu hz
      have h1 : p 1 = 0 := by linarith
      refine Or.inl ⟨h1, ?_⟩
      rw [hz, h1, zero_sub, hill_neg]
    · rw [h] at hu hz
      have h0 : p 0 = 0 := by linarith
      refine Or.inr ⟨h0, ?_⟩
      rw [hz, h0, sub_zero]
      ring

/-- The edges of the half-twisted band lie on the band. -/
theorem crossingEdge_subset_crossingBand {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    crossingEdge σ ⊆ crossingBand σ := fun _ hp =>
  have h := (mem_crossingEdge_iff (sq_eq_one_of_eq_or hσ)).1 hp
  (mem_crossingBand_iff (sq_eq_one_of_eq_or hσ)).2 ⟨h.1, h.2.le⟩

/-- The differential of a coordinate function of `ℝ³` is that coordinate of the tangent
vector. -/
theorem mfderiv_coord (k : Fin 3) (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => x k) p v = v k := by
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.fderiv

/-- The flat strip `y₀ = 0`, `|y₁| ≤ 1` of `ℝ³` is a smooth surface near its points with
`|y₁| < 1`. -/
theorem isSurfaceAt_flatStrip {q : EuclideanSpace ℝ (Fin 3)} (h1 : |q 1| < 1) :
    IsSurfaceAt {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ |y 1| ≤ 1} q := by
  refine isSurfaceAt_of_levelSet (U := {x : EuclideanSpace ℝ (Fin 3) | |x 1| < 1})
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 0) ?_ h1 (contMDiff_coord 0).contMDiffOn ?_ ?_
  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 1| := by fun_prop
    exact isOpen_lt hc continuous_const
  · intro h
    have h2 := mfderiv_coord 0 q (EuclideanSpace.single 0 1)
    have h3 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
      simp
    rw [h, h3] at h2
    have h4 : (0 : ℝ) = 1 := h2
    exact zero_ne_one h4
  · ext x
    constructor
    · rintro ⟨⟨hx0, -⟩, hx1⟩
      exact ⟨hx0, hx1⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨⟨hx0, le_of_lt hx1⟩, hx1⟩

/-- The flat strip `y₀ = 0`, `|y₁| ≤ 1` of `ℝ³` is a smooth surface with boundary curve the two
lines `y₀ = 0`, `|y₁| = 1` near the points of these lines. -/
theorem isSurfaceWithEdgeAt_flatStrip {q : EuclideanSpace ℝ (Fin 3)} (h1 : |q 1| = 1) :
    IsSurfaceWithEdgeAt {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ |y 1| ≤ 1}
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ |y 1| = 1} q := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 1 := by fun_prop
  have hs0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
    simp
  have hs1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1 = 1 := by
    simp
  have hs10 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    simp
  have hsub : ∀ e : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun x : EuclideanSpace ℝ (Fin 3) => 1 - e * x 1 := fun e =>
    (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)).contMDiff
  have hder : ∀ e : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => 1 - e * x 1) q v = -(e * v 1) := by
    intro e v
    have h := (hasFDerivAt_const (1 : ℝ) q).sub
      (((EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := q)).const_mul e)
    rw [mfderiv_eq_fderiv]
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
    simp
  -- the sign `e` of the second coordinate
  obtain ⟨e, he, hq1⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ q 1 = e := by
    rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine isSurfaceWithEdgeAt_of_levelSet (U := {x : EuclideanSpace ℝ (Fin 3) | 0 < e * x 1})
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 0)
    (h := fun x : EuclideanSpace ℝ (Fin 3) => 1 - e * x 1)
    (v := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (w := (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))
    (isOpen_lt continuous_const (continuous_const.mul hc)) ?_
    (contMDiff_coord 0).contMDiffOn (hsub e).contMDiffOn ?_ ?_ ?_ ?_ ?_
  · change 0 < e * q 1
    rw [hq1, hee]
    exact one_pos
  · rw [mfderiv_coord, hs0]
    exact one_ne_zero (α := ℝ)
  · rw [mfderiv_coord]
    exact hs10
  · rw [hder, hs1, mul_one]
    have hne : -e ≠ (0 : ℝ) := by rcases he with rfl | rfl <;> norm_num
    exact hne
  · ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hxU⟩
      refine ⟨⟨hx0, ?_⟩, hxU⟩
      have := abs_le.1 hx1
      change 0 ≤ 1 - e * x 1
      rcases he with rfl | rfl <;> linarith
    · rintro ⟨⟨hx0, hx1⟩, hxU⟩
      have hxU' : 0 < e * x 1 := hxU
      have hx1' : 0 ≤ 1 - e * x 1 := hx1
      refine ⟨⟨hx0, ?_⟩, hxU⟩
      rw [abs_le]
      rcases he with rfl | rfl <;> constructor <;> linarith
  · ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hxU⟩
      have hxU' : 0 < e * x 1 := hxU
      refine ⟨⟨hx0, ?_⟩, hxU⟩
      have hx : x 1 = e := by
        rcases (abs_eq (zero_le_one' ℝ)).1 hx1 with h | h <;> rcases he with rfl | rfl <;>
          first | exact h | (rw [h] at hxU'; norm_num at hxU')
      change 1 - e * x 1 = 0
      rw [hx, hee, sub_self]
    · rintro ⟨⟨hx0, hx1⟩, hxU⟩
      have hx1' : 1 - e * x 1 = 0 := hx1
      refine ⟨⟨hx0, ?_⟩, hxU⟩
      have : x 1 = e := by
        rcases he with rfl | rfl <;> linarith
      rw [this]
      rcases he with rfl | rfl <;> norm_num

/-- The half-twisted band is the image of the flat strip `y₀ = 0`, `|y₁| ≤ 1` under the inverse
of the straightening. -/
theorem crossingBand_eq_image {σ : ℝ} (hσ : σ ^ 2 = 1) :
    crossingBand σ = (bandStraightenDiffeo σ hσ).symm ''
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ |y 1| ≤ 1} := by
  rw [coe_bandStraightenDiffeo_symm, congrFun (Set.image_eq_preimage_of_inverse
    (bandStraighten_bandStraightenInv hσ) (bandStraightenInv_bandStraighten hσ)) _]
  ext p
  exact mem_crossingBand_iff hσ

/-- The edges of the half-twisted band are the image of the two lines `y₀ = 0`, `|y₁| = 1` under
the inverse of the straightening. -/
theorem crossingEdge_eq_image {σ : ℝ} (hσ : σ ^ 2 = 1) :
    crossingEdge σ = (bandStraightenDiffeo σ hσ).symm ''
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ |y 1| = 1} := by
  rw [coe_bandStraightenDiffeo_symm, congrFun (Set.image_eq_preimage_of_inverse
    (bandStraighten_bandStraightenInv hσ) (bandStraightenInv_bandStraighten hσ)) _]
  ext p
  exact mem_crossingEdge_iff hσ

/-- The half-twisted bands contain the corner regions. -/
theorem cornerRegion_subset_crossingBand (σ : ℝ) : cornerRegion ⊆ crossingBand σ := by
  rintro p ⟨hz, hp⟩
  have hu : |p 0 + p 1| ≤ |p 1 - p 0| := (abs_le_smoothAbs _).trans hp
  have hv : 1 ≤ |p 1 - p 0| := (one_le_smoothAbs _).trans hp
  have hh : hill (p 1 - p 0) = 0 := hill_of_one_le hv
  refine ⟨?_, ?_, sq_le_sq.2 hu⟩
  · simp [hh, hz]
  · simp [hh, hz]

/-- Off the corner regions the half-twisted bands lie in the box `|x|, |y| < 8 / 5`,
`|z| ≤ 1`. -/
theorem crossingBand_diff_cornerRegion_subset (σ : ℝ) :
    crossingBand σ \ cornerRegion ⊆ {p | |p 0| < 8 / 5 ∧ |p 1| < 8 / 5 ∧ |p 2| ≤ 1} := by
  rintro p ⟨⟨-, hz, hu⟩, hp⟩
  have hz1 : |p 2| ≤ 1 := by
    have h := sq_le_sq.1 hz
    rw [abs_of_nonneg (hill_nonneg _)] at h
    exact h.trans (hill_le_one _)
  have hu' : |p 0 + p 1| ≤ |p 1 - p 0| := sq_le_sq.1 hu
  -- the bound `|y - x| < √3`, as an inequality of squares
  have hv : (p 1 - p 0) ^ 2 < 3 ∧ (p 0 + p 1) ^ 2 < 2 := by
    by_cases h1 : 1 ≤ |p 1 - p 0|
    · have hh : hill (p 1 - p 0) = 0 := hill_of_one_le h1
      have hz0 : p 2 = 0 := by
        rw [hh] at hz
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using hz) (sq_nonneg _))
      have hlt : |p 1 - p 0| < smoothAbs (p 0 + p 1) := by
        by_contra hle
        exact hp ⟨hz0, not_lt.1 hle⟩
      have hu2 : (p 0 + p 1) * (p 0 + p 1) < 2 := by
        by_contra h2
        rw [smoothAbs_eq_abs (not_lt.1 h2)] at hlt
        exact absurd hu' (not_le.2 hlt)
      have hk := smoothAbs_mul_self (p 0 + p 1)
      have hst := Real.smoothTransition.le_one (2 - (p 0 + p 1) * (p 0 + p 1))
      have hsq : |p 1 - p 0| * |p 1 - p 0| < smoothAbs (p 0 + p 1) * smoothAbs (p 0 + p 1) :=
        mul_self_lt_mul_self (abs_nonneg _) hlt
      rw [abs_mul_abs_self] at hsq
      constructor <;> nlinarith
    · have h1' : |p 1 - p 0| < 1 := not_le.1 h1
      have hsq : |p 1 - p 0| * |p 1 - p 0| < 1 := by nlinarith [abs_nonneg (p 1 - p 0)]
      rw [abs_mul_abs_self] at hsq
      constructor <;> nlinarith
  refine ⟨?_, ?_, hz1⟩
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p 1 - p 0 - (p 0 + p 1)),
      sq_nonneg (p 1 - p 0 + (p 0 + p 1)), sq_nonneg (p 0 - 8 / 5), sq_nonneg (p 0 + 8 / 5)]
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p 1 - p 0 - (p 0 + p 1)),
      sq_nonneg (p 1 - p 0 + (p 0 + p 1)), sq_nonneg (p 1 - 8 / 5), sq_nonneg (p 1 + 8 / 5)]

/-- Away from the cube of half-side `2` the band is the corner region. -/
theorem mem_cornerRegion_of_mem_crossingBand {σ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingBand σ) (h2 : 2 ≤ |p 0| ∨ 2 ≤ |p 1|) :
    p ∈ cornerRegion := by
  by_contra hc
  obtain ⟨h0, h1, -⟩ := crossingBand_diff_cornerRegion_subset σ ⟨hp, hc⟩
  rcases h2 with h | h <;> linarith

/-- Away from the cube of half-side `2` the edge of the band is the standard smoothing. -/
theorem mem_crossingEdge_iff_mem_smoothingArcs {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (h2 : 2 ≤ |p 0| ∨ 2 ≤ |p 1|) :
    p ∈ crossingEdge σ ↔ p ∈ smoothingArcs := by
  constructor
  · intro hp
    have hB := crossingEdge_subset_crossingBand hσ hp
    obtain ⟨hz, hk⟩ := mem_cornerRegion_of_mem_crossingBand hB h2
    refine ⟨hz, le_antisymm ?_ hk⟩
    rcases hp with ⟨h1, -⟩ | ⟨h0, -⟩
    · rw [h1, add_zero, zero_sub, abs_neg]
      exact abs_le_smoothAbs _
    · rw [h0, zero_add, sub_zero]
      exact abs_le_smoothAbs _
  · rintro ⟨hz, hk⟩
    -- the point lies where the rounded absolute value is the absolute value
    have hu : 2 ≤ (p 0 + p 1) * (p 0 + p 1) := by
      by_contra hlt
      have hk2 := smoothAbs_mul_self (p 0 + p 1)
      have hst := Real.smoothTransition.le_one (2 - (p 0 + p 1) * (p 0 + p 1))
      have hsq : (p 1 - p 0) * (p 1 - p 0) ≤ (p 0 + p 1) * (p 0 + p 1) + 1 := by
        rw [← abs_mul_abs_self (p 1 - p 0), hk]
        linarith
      have hb0 : |p 0| < 2 := by
        rw [abs_lt]
        constructor <;> nlinarith [sq_nonneg (p 1 - p 0 - (p 0 + p 1)),
          sq_nonneg (p 1 - p 0 + (p 0 + p 1))]
      have hb1 : |p 1| < 2 := by
        rw [abs_lt]
        constructor <;> nlinarith [sq_nonneg (p 1 - p 0 - (p 0 + p 1)),
          sq_nonneg (p 1 - p 0 + (p 0 + p 1))]
      rcases h2 with h | h <;> linarith
    rw [smoothAbs_eq_abs hu] at hk
    rcases abs_eq_abs.1 hk with h | h
    · have h0 : p 0 = 0 := by linarith
      refine Or.inr ⟨h0, ?_⟩
      have h1 : 2 ≤ |p 1| := by
        rcases h2 with h' | h'
        · rw [h0, abs_zero] at h'
          norm_num at h'
        · exact h'
      rw [hz, hill_of_one_le (by linarith), mul_zero, neg_zero]
    · have h1 : p 1 = 0 := by linarith
      refine Or.inl ⟨h1, ?_⟩
      have h0 : 2 ≤ |p 0| := by
        rcases h2 with h' | h'
        · exact h'
        · rw [h1, abs_zero] at h'
          norm_num at h'
      rw [hz, hill_of_one_le (by linarith), mul_zero]

/-- The half-twisted band is a closed set. -/
theorem isClosed_crossingBand (σ : ℝ) : IsClosed (crossingBand σ) := by
  have hh : Continuous fun p : EuclideanSpace ℝ (Fin 3) => hill (p 1 - p 0) :=
    contDiff_hill.continuous.comp (by fun_prop)
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) |
      (p 0 + p 1) * hill (p 1 - p 0) + σ * p 2 * (p 1 - p 0) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 2 ^ 2 ≤ hill (p 1 - p 0) ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | (p 0 + p 1) ^ 2 ≤ (p 1 - p 0) ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The part of the half-twisted band in the standard ball is compact. -/
theorem isCompact_crossingBand_inter (σ : ℝ) :
    IsCompact (crossingBand σ ∩ Skein.standardBall) :=
  isCompact_standardBall.inter_left (isClosed_crossingBand σ)

/-- The ruling of the band through the point `(- v τ, v, σ τ hill v)` in the coordinates
`(u, v, z)`: the point with coordinates `x = - v (1 + τ) / 2`, `y = v (1 - τ) / 2`. -/
def bandRuling (σ v τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-v * (1 + τ) / 2, v * (1 - τ) / 2, σ * hill v * τ]

/-- The points of the rulings with `|τ| ≤ 1` lie on the band. -/
theorem bandRuling_mem_crossingBand {σ : ℝ} (hσ : σ ^ 2 = 1) (v : ℝ) {τ : ℝ} (hτ : |τ| ≤ 1) :
    bandRuling σ v τ ∈ crossingBand σ := by
  have hτ2 : τ ^ 2 ≤ 1 := by
    have := abs_le_one_iff_mul_self_le_one.1 hτ
    nlinarith
  have hv : v * (1 - τ) / 2 - -v * (1 + τ) / 2 = v := by ring
  have hu : -v * (1 + τ) / 2 + v * (1 - τ) / 2 = -v * τ := by ring
  change (-v * (1 + τ) / 2 + v * (1 - τ) / 2) * hill (v * (1 - τ) / 2 - -v * (1 + τ) / 2) +
      σ * (σ * hill v * τ) * (v * (1 - τ) / 2 - -v * (1 + τ) / 2) = 0 ∧
    (σ * hill v * τ) ^ 2 ≤ hill (v * (1 - τ) / 2 - -v * (1 + τ) / 2) ^ 2 ∧
    (-v * (1 + τ) / 2 + v * (1 - τ) / 2) ^ 2 ≤ (v * (1 - τ) / 2 - -v * (1 + τ) / 2) ^ 2
  rw [hv, hu]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (hill v * τ * v) * hσ
  · have e : (σ * hill v * τ) ^ 2 = hill v ^ 2 * τ ^ 2 := by
      linear_combination (hill v ^ 2 * τ ^ 2) * hσ
    rw [e]
    nlinarith [sq_nonneg (hill v)]
  · nlinarith [sq_nonneg v]

/-- Every point of the band lies on a ruling. -/
theorem exists_eq_bandRuling {σ : ℝ} (hσ : σ ^ 2 = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ crossingBand σ) : ∃ τ : ℝ, |τ| ≤ 1 ∧ p = bandRuling σ (p 1 - p 0) τ := by
  obtain ⟨hw, hτ⟩ := (mem_crossingBand_iff hσ).1 hp
  obtain ⟨hu, hz⟩ := add_eq_and_two_eq_of_bandStraighten hσ p
  rw [hw, mul_zero, add_zero] at hu hz
  refine ⟨bandStraighten σ p 1, hτ, ?_⟩
  ext i
  fin_cases i
  · change p 0 = -(p 1 - p 0) * (1 + bandStraighten σ p 1) / 2
    linarith
  · change p 1 = (p 1 - p 0) * (1 - bandStraighten σ p 1) / 2
    linarith
  · exact hz

/-- The part of the half-twisted band in the standard ball is connected: every point is joined
to the core of the band along its ruling, and the core is a segment. -/
theorem isConnected_crossingBand_inter {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsConnected (crossingBand σ ∩ Skein.standardBall) := by
  have hσ' := sq_eq_one_of_eq_or hσ
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = bandRuling σ 0 0 := by
    ext i
    fin_cases i <;> simp [bandRuling]
  -- a point of a ruling lies in the ball as soon as the end of the ruling does
  have hball : ∀ v τ t : ℝ, |τ| ≤ 1 → 0 ≤ t → t ≤ 1 → bandRuling σ v τ ∈ standardBall →
      bandRuling σ v (t * τ) ∈ standardBall := by
    intro v τ t hτ ht0 ht1 hB k
    have hτ' := abs_le.1 hτ
    have hx := abs_le.1 (hB 0)
    have hy := abs_le.1 (hB 1)
    have hx' : -3 ≤ -v * (1 + τ) / 2 ∧ -v * (1 + τ) / 2 ≤ 3 := hx
    have hy' : -3 ≤ v * (1 - τ) / 2 ∧ v * (1 - τ) / 2 ≤ 3 := hy
    fin_cases k
    · change |-v * (1 + t * τ) / 2| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith
    · change |v * (1 - t * τ) / 2| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith
    · change |σ * hill v * (t * τ)| ≤ 3
      rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_nonneg (hill_nonneg v), abs_mul,
        abs_of_nonneg ht0]
      have h1 : t * |τ| ≤ 1 := mul_le_one₀ ht1 (abs_nonneg τ) hτ
      have h2 : hill v * (t * |τ|) ≤ 1 :=
        mul_le_one₀ (hill_le_one v) (mul_nonneg ht0 (abs_nonneg τ)) h1
      linarith
  have hcont : ∀ v τ : ℝ, Continuous fun t : ℝ => bandRuling σ v (t * τ) := by
    intro v τ
    unfold bandRuling
    fun_prop
  have hcont' : ∀ v : ℝ, Continuous fun t : ℝ => bandRuling σ (t * v) 0 := by
    intro v
    have hh : Continuous fun t : ℝ => hill (t * v) := contDiff_hill.continuous.comp (by fun_prop)
    unfold bandRuling
    fun_prop
  refine ⟨⟨0, ?_, ?_⟩, isPreconnected_of_forall 0 fun p hp => ?_⟩
  · rw [h0]
    exact bandRuling_mem_crossingBand hσ' 0 (by norm_num)
  · intro k
    simp
  · obtain ⟨τ, hτ, hpτ⟩ := exists_eq_bandRuling hσ' hp.1
    set v := p 1 - p 0 with hv
    have hpB : bandRuling σ v τ ∈ standardBall := hpτ ▸ hp.2
    have hcore : bandRuling σ v 0 ∈ standardBall := by
      have := hball v τ 0 hτ le_rfl zero_le_one hpB
      rwa [zero_mul] at this
    refine ⟨(fun t : ℝ => bandRuling σ v (t * τ)) '' Icc 0 1 ∪
      (fun t : ℝ => bandRuling σ (t * v) 0) '' Icc 0 1, ?_, ?_, ?_, ?_⟩
    · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨bandRuling_mem_crossingBand hσ' v ?_, hball v τ t hτ ht.1 ht.2 hpB⟩
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_one₀ ht.2 (abs_nonneg τ) hτ
      · refine ⟨bandRuling_mem_crossingBand hσ' _ (by norm_num), fun k => ?_⟩
        have hx := abs_le.1 (hcore 0)
        have hy := abs_le.1 (hcore 1)
        have hx' : -3 ≤ -v * (1 + 0) / 2 ∧ -v * (1 + 0) / 2 ≤ 3 := hx
        have hy' : -3 ≤ v * (1 - 0) / 2 ∧ v * (1 - 0) / 2 ≤ 3 := hy
        fin_cases k
        · change |-(t * v) * (1 + 0) / 2| ≤ 3
          rw [abs_le]
          constructor <;> nlinarith [ht.1, ht.2]
        · change |t * v * (1 - 0) / 2| ≤ 3
          rw [abs_le]
          constructor <;> nlinarith [ht.1, ht.2]
        · change |σ * hill (t * v) * 0| ≤ 3
          rw [mul_zero, abs_zero]
          norm_num
    · refine Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [zero_mul]
      exact h0.symm
    · refine Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp only [one_mul]
      exact hpτ.symm
    · refine IsPreconnected.union (bandRuling σ v 0) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        (isPreconnected_Icc.image _ (hcont v τ).continuousOn)
        (isPreconnected_Icc.image _ (hcont' v).continuousOn)
      · simp only [zero_mul]
      · simp only [one_mul]

/-- Off its edge the band is a smooth surface. -/
theorem isSurfaceAt_crossingBand {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingBand σ) (hpe : p ∉ crossingEdge σ) :
    IsSurfaceAt (crossingBand σ) p := by
  have hσ' := sq_eq_one_of_eq_or hσ
  obtain ⟨hw, hτ⟩ := (mem_crossingBand_iff hσ').1 hp
  have hlt : |bandStraighten σ p 1| < 1 :=
    lt_of_le_of_ne hτ fun h => hpe ((mem_crossingEdge_iff hσ').2 ⟨hw, h⟩)
  have h := (isSurfaceAt_flatStrip hlt).image (bandStraightenDiffeo σ hσ').symm le_rfl
  rw [← crossingBand_eq_image hσ', coe_bandStraightenDiffeo_symm,
    bandStraightenInv_bandStraighten hσ'] at h
  exact h

/-- Along its edge the band is a smooth surface with boundary curve the edge. -/
theorem isSurfaceWithEdgeAt_crossingBand {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingEdge σ) :
    IsSurfaceWithEdgeAt (crossingBand σ) (crossingEdge σ) p := by
  have hσ' := sq_eq_one_of_eq_or hσ
  have h := (isSurfaceWithEdgeAt_flatStrip ((mem_crossingEdge_iff hσ').1 hp).2).image
    (bandStraightenDiffeo σ hσ').symm le_rfl
  rw [← crossingBand_eq_image hσ', ← crossingEdge_eq_image hσ', coe_bandStraightenDiffeo_symm,
    bandStraightenInv_bandStraighten hσ'] at h
  exact h

end Knot
