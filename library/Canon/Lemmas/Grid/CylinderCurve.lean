/-
The standard curves of a grid diagram drawn on a cylinder.
-/
import Canon.Lemmas.Grid.NearGrid
import Canon.Lemmas.Grid.Rectilinear
import Canon.Lemmas.Braid.ClosedBraid.Link

/-!
# Grid curves on a cylinder

The picture of a planar grid diagram is bent onto a cylinder about the third coordinate axis of
`ℝ³`: the columns become half-planes through the axis, the rows become circles around it, and
the height over the plane of the picture becomes the distance from the cylinder.  A standard
curve of the diagram, drawn on the cylinder of radius `r₀` with an angle function `Θ`, is at the
time `s` at the angle `Θ s`, at the height of its row coordinate and at the radius `r₀` plus its
height over the plane.

## Main definitions and results

* `Grid.Diagram.cylCurve`: the standard curve on the cylinder, for an angle function.
* `Grid.Diagram.flipAngle`: the angle function for which every horizontal segment runs
  counterclockwise, the rows whose `X` is on the left of their `O` running around the back.
* `Grid.Diagram.stair_of_mem_horizontal`, `Grid.Diagram.gridCurve_apply_zero_of_mem_horizontal`,
  `Grid.Diagram.gridCurve_apply_two_of_horizontal`: the standard curve along a horizontal
  segment, in terms of the time `x ∈ [0, 1]` spent on the segment.
* `Grid.Diagram.turns_add`: the number of turns grows by the same amount in every period.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

variable {n : ℕ}

open Braid.ClosedBraid in
/-- The standard curve of the component of the column `i`, drawn on the cylinder of radius `r₀`
with the angle function `Θ`: at the time `s` it is at the angle `Θ s`, at the height of the
standard curve (its row coordinate) and at the radius `r₀` plus the height of the standard curve
over the plane. -/
noncomputable def cylCurve (G : Diagram n) (r₀ : ℝ) (i : Fin n) (Θ : ℝ → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cyl (r₀ + G.gridCurve i s 2, G.gridCurve i s 1) (Θ s)

/-- The angle of the standard curve on the cylinder when the rows whose `X` is on the left of
their `O` are run around the back: `κ` times the column coordinate plus `2π` times the staircase
of the numbers `W q` of turns made before the `q`-th column of the component. -/
noncomputable def flipAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (s : ℝ) : ℝ :=
  κ * G.gridCurve i s 0 +
    2 * π * Real.stair (fun q => (W q : ℝ)) (s / (π / Function.minimalPeriod G.next i))

/-- The first coordinate of a standard curve on the cylinder. -/
theorem cylCurve_apply_zero (G : Diagram n) (r₀ : ℝ) (i : Fin n) (Θ : ℝ → ℝ) (s : ℝ) :
    G.cylCurve r₀ i Θ s 0 = (r₀ + G.gridCurve i s 2) * cos (Θ s) := rfl

/-- The second coordinate of a standard curve on the cylinder. -/
theorem cylCurve_apply_one (G : Diagram n) (r₀ : ℝ) (i : Fin n) (Θ : ℝ → ℝ) (s : ℝ) :
    G.cylCurve r₀ i Θ s 1 = (r₀ + G.gridCurve i s 2) * sin (Θ s) := rfl

/-- The third coordinate of a standard curve on the cylinder. -/
theorem cylCurve_apply_two (G : Diagram n) (r₀ : ℝ) (i : Fin n) (Θ : ℝ → ℝ) (s : ℝ) :
    G.cylCurve r₀ i Θ s 2 = G.gridCurve i s 1 := rfl

/-- The coordinates of the standard curve are smooth. -/
theorem contDiff_gridCurve_apply (G : Diagram n) (i : Fin n) (j : Fin 3) :
    ContDiff ℝ ∞ fun s => G.gridCurve i s j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (contDiff_gridCurve G i)

/-- A standard curve on the cylinder is smooth if its angle function is. -/
theorem contDiff_cylCurve (G : Diagram n) (r₀ : ℝ) (i : Fin n) {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) : ContDiff ℝ ∞ (G.cylCurve r₀ i Θ) :=
  Braid.ClosedBraid.contDiff_cyl
    ((contDiff_const.add (contDiff_gridCurve_apply G i 2)).prodMk (contDiff_gridCurve_apply G i 1))
    hΘ

/-- The height of the standard curve over the plane is at most `1` in absolute value. -/
theorem abs_gridCurve_apply_two_le (G : Diagram n) (i : Fin n) (s : ℝ) :
    |G.gridCurve i s 2| ≤ 1 := by
  rw [gridCurve_apply_two]
  exact abs_sin_le_one _

/-- On a cylinder of radius greater than `1` the standard curve stays off the axis. -/
theorem radius_pos (G : Diagram n) {r₀ : ℝ} (hr₀ : 1 < r₀) (i : Fin n) (s : ℝ) :
    0 < r₀ + G.gridCurve i s 2 := by
  have := abs_le.1 (abs_gridCurve_apply_two_le G i s)
  linarith [this.1]

/-- The angle function for which the rows run around the back is smooth. -/
theorem contDiff_flipAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) :
    ContDiff ℝ ∞ (G.flipAngle κ i W) :=
  (contDiff_const.mul (contDiff_gridCurve_apply G i 0)).add
    (contDiff_const.mul ((Real.contDiff_stair _).comp (contDiff_id.div_const _)))

/-! ### The standard curve along a horizontal segment -/

/-- Along the `q`-th horizontal segment a staircase function of the time follows the smooth
transition in the time `x = s / e - (2q + 1)` spent on the segment. -/
theorem stair_of_mem_horizontal (G : Diagram n) (i : Fin n) (a : ℤ → ℝ) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    Real.stair a (s / (π / Function.minimalPeriod G.next i)) = a q + (a (q + 1) - a q) *
      smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)) := by
  have he := partLength_pos G i
  have h1 : 2 * (q : ℝ) + 1 ≤ s / (π / Function.minimalPeriod G.next i) :=
    (le_div_iff₀ he).2 hs.1
  have h2 : s / (π / Function.minimalPeriod G.next i) ≤ 2 * q + 2 := (div_le_iff₀ he).2 hs.2
  rw [Real.stair_eq a (q := q) (by linarith) (by linarith)]
  congr 3
  ring

/-- Along the `q`-th vertical segment a staircase function of the time is constant. -/
theorem stair_of_mem_vertical (G : Diagram n) (i : Fin n) (a : ℤ → ℝ) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (π / Function.minimalPeriod G.next i))) :
    Real.stair a (s / (π / Function.minimalPeriod G.next i)) = a q := by
  have he := partLength_pos G i
  exact Real.stair_of_mem_Icc a ((le_div_iff₀ he).2 hs.1) ((div_le_iff₀ he).2 hs.2)

/-- The time spent on the `q`-th horizontal segment lies in `[0, 1]`. -/
theorem horizontalTime_mem (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    s / (π / Function.minimalPeriod G.next i) - (2 * q + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have he := partLength_pos G i
  have h1 : 2 * (q : ℝ) + 1 ≤ s / (π / Function.minimalPeriod G.next i) :=
    (le_div_iff₀ he).2 hs.1
  have h2 : s / (π / Function.minimalPeriod G.next i) ≤ 2 * q + 2 := (div_le_iff₀ he).2 hs.2
  exact ⟨by linarith, by linarith⟩

/-- The time spent on the `q`-th horizontal segment lies in `(0, 1)` in its interior. -/
theorem horizontalTime_mem_Ioo (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    s / (π / Function.minimalPeriod G.next i) - (2 * q + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have he := partLength_pos G i
  have h1 : 2 * (q : ℝ) + 1 < s / (π / Function.minimalPeriod G.next i) :=
    (lt_div_iff₀ he).2 hs.1
  have h2 : s / (π / Function.minimalPeriod G.next i) < 2 * q + 2 := (div_lt_iff₀ he).2 hs.2
  exact ⟨by linarith, by linarith⟩

/-- Along the `q`-th horizontal segment the column coordinate of the standard curve moves from
the `q`-th column to the next one along the smooth transition. -/
theorem gridCurve_apply_zero_of_mem_horizontal (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    G.gridCurve i s 0 = 1 / 2 + (((G.next ^ q) i : ℕ) : ℝ) +
      ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
        smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)) := by
  show 1 / 2 + Real.stair (fun q => (((G.next ^ q) i : ℕ) : ℝ))
    (s / (π / Function.minimalPeriod G.next i)) = _
  rw [stair_of_mem_horizontal G i _ q hs]
  ring

/-- At the time `x` spent on the `q`-th horizontal segment the standard curve is at the depth
`sin (π x)` under the plane. -/
theorem gridCurve_apply_two_of_horizontal (G : Diagram n) (i : Fin n) (q : ℤ) (s : ℝ) :
    G.gridCurve i s 2 =
      -sin (π * (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1))) := by
  rw [gridCurve_apply_two, minimalPeriod_mul]
  set τ := s / (π / (Function.minimalPeriod G.next i : ℝ)) with hτ
  rw [show τ * π = π * (τ - (2 * q + 1)) + π + q * (2 * π) by ring, sin_add_int_mul_two_pi,
    sin_add_pi]

/-- The rate of change of the height of the standard curve over the plane, at the time `x`
spent on the `q`-th horizontal segment. -/
theorem cos_minimalPeriod_mul_of_horizontal (G : Diagram n) (i : Fin n) (q : ℤ) (s : ℝ) :
    cos (Function.minimalPeriod G.next i * s) =
      -cos (π * (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1))) := by
  rw [minimalPeriod_mul]
  set τ := s / (π / (Function.minimalPeriod G.next i : ℝ)) with hτ
  rw [show τ * π = π * (τ - (2 * q + 1)) + π + q * (2 * π) by ring, cos_add_int_mul_two_pi,
    cos_add_pi]

/-- The velocity of the column coordinate of the standard curve along the `q`-th horizontal
segment. -/
theorem hasDerivAt_gridCurve_zero (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    HasDerivAt (fun t => G.gridCurve i t 0)
      (((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
        deriv smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)) *
          (1 / (π / Function.minimalPeriod G.next i))) s := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) + 1 < s / e := (lt_div_iff₀ he).2 hs.1
  have h2 : s / e < 2 * q + 2 := (div_lt_iff₀ he).2 hs.2
  have h3 := Real.hasDerivAt_stair (fun q => (((G.next ^ q) i : ℕ) : ℝ))
    (q := q) (τ := s / e) (by linarith) (by linarith)
  have h4 : HasDerivAt (fun t : ℝ => t / e) (1 / e) s := (hasDerivAt_id s).div_const e
  have h5 := (h3.comp s h4).const_add (1 / 2)
  rw [show s / e - (2 * (q : ℝ) + 1) = s / e - 2 * q - 1 by ring]
  exact h5

/-- The velocity of a staircase function of the time along the `q`-th horizontal segment. -/
theorem hasDerivAt_stair_of_mem_horizontal (G : Diagram n) (i : Fin n) (a : ℤ → ℝ) (q : ℤ)
    {s : ℝ} (hs : s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    HasDerivAt (fun t => Real.stair a (t / (π / Function.minimalPeriod G.next i)))
      ((a (q + 1) - a q) *
        deriv smoothTransition (s / (π / Function.minimalPeriod G.next i) - (2 * q + 1)) *
          (1 / (π / Function.minimalPeriod G.next i))) s := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) + 1 < s / e := (lt_div_iff₀ he).2 hs.1
  have h2 : s / e < 2 * q + 2 := (div_lt_iff₀ he).2 hs.2
  have h3 := Real.hasDerivAt_stair a (q := q) (τ := s / e) (by linarith) (by linarith)
  have h4 : HasDerivAt (fun t : ℝ => t / e) (1 / e) s := (hasDerivAt_id s).div_const e
  have h5 := h3.comp s h4
  rw [show s / e - (2 * (q : ℝ) + 1) = s / e - 2 * q - 1 by ring]
  exact h5

/-! ### The number of turns -/

/-- If `W` grows by one at the steps of a component that go to the left and is constant at the
others, it grows by the same amount `W p - W 0` in every period `p` of the component. -/
theorem turns_add (G : Diagram n) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (q : ℤ) : W (q + Function.minimalPeriod G.next i) =
      W q + (W (Function.minimalPeriod G.next i) - W 0) := by
  set p : ℤ := (Function.minimalPeriod G.next i : ℤ) with hp
  have hstep : ∀ q, W (q + 1 + p) - W (q + p) = W (q + 1) - W q := by
    intro q
    have h1 := hW (q + p)
    have h2 := hW q
    rw [show q + p + 1 = q + 1 + p by ring, zpow_add_minimalPeriod G i (q + 1),
      zpow_add_minimalPeriod G i q] at h1
    rw [h1, h2]
    ring
  have key : ∀ q, W (q + p) - W q = W p - W 0 := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have := hstep k
      linarith
    | pred k ih =>
      have := hstep (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
      linarith
  have := key q
  linarith

/-- In a period the angle of the flipped curve grows by `2π` times the number of turns of the
period. -/
theorem flipAngle_add_two_pi (G : Diagram n) (κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (s : ℝ) : G.flipAngle κ i W (s + 2 * π) =
      G.flipAngle κ i W s + 2 * π * (W (Function.minimalPeriod G.next i) - W 0) := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  have h1 : (s + 2 * π) / (π / Function.minimalPeriod G.next i) =
      s / (π / Function.minimalPeriod G.next i) +
        2 * ((Function.minimalPeriod G.next i : ℤ) : ℝ) := by
    push_cast
    field_simp
  have h2 := Real.stair_shift (fun q => (W q : ℝ)) (Function.minimalPeriod G.next i : ℤ)
    (s / (π / Function.minimalPeriod G.next i))
  have h3 : (fun q : ℤ => ((W (q + (Function.minimalPeriod G.next i : ℤ)) : ℤ) : ℝ)) =
      fun q => (W q : ℝ) + ((W (Function.minimalPeriod G.next i) : ℝ) - W 0) := by
    funext q
    rw [turns_add G i hW q]
    push_cast
    ring
  rw [h3, stair_add_const] at h2
  simp only [flipAngle]
  rw [h1, ← h2, (periodic_gridCurve G i) s]
  ring

/-- The flipped curve on the cylinder is closed. -/
theorem periodic_cylCurve_flipAngle (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0) :
    Function.Periodic (G.cylCurve r₀ i (G.flipAngle κ i W)) (2 * π) := by
  intro s
  simp only [cylCurve]
  rw [flipAngle_add_two_pi G κ i hW, (periodic_gridCurve G i) s,
    show G.flipAngle κ i W s + 2 * π * ((W (Function.minimalPeriod G.next i) : ℝ) - W 0) =
      G.flipAngle κ i W s +
        ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Braid.ClosedBraid.cyl_add_int_mul_two_pi]

/-- The bent curve on the cylinder is closed. -/
theorem periodic_cylCurve_bent (G : Diagram n) (r₀ κ : ℝ) (i : Fin n) :
    Function.Periodic (G.cylCurve r₀ i fun s => κ * G.gridCurve i s 0) (2 * π) := by
  intro s
  simp only [cylCurve]
  rw [(periodic_gridCurve G i) s]

end Diagram

end Grid
