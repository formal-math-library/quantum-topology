/-
The link of the trefoil diagram of grid number five is the left-handed trefoil.
-/
import Canon.Lemmas.Grid.TrefoilFiveWinding
import Canon.Lemmas.Grid.BraidedGridCurve
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Knot.Standard

/-!
# The link of the trefoil diagram of grid number five

The standard link of the grid diagram `Grid.Diagram.trefoilFive` is isotopic to the left-handed
trefoil `Knot.leftTrefoil`, the curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`
on a torus of revolution.  Hence the diagram is a grid presentation of this knot.

The isotopy has four stages.  The standard curve of the diagram is turned a little about the
vertical axis through the point `(3, 2)`, around which all segments of the picture run
counterclockwise, so that it winds around the axis with positive angular velocity and stays near
grid position (`Grid.Diagram.exists_isNearGridCurve_braided`).  With `Θ` the polar angle of the
braided curve about the axis, the heights are then moved along segments to
`sin (3Θ / 2 - π / 8)`, the projection to the plane being kept, and after that the distances
from the axis are moved along segments to `2 + cos (3Θ / 2 - π / 8)`, the heights and the polar
angle being kept; both motions go through embedded curves by the two facts of
`Canon.Lemmas.Grid.TrefoilFiveWinding`.  The result is the trefoil curve run with the parameter
`Θ / 2 - π / 24`, turned by the angle `π / 12` about its axis and translated.

## Main results

* `Knot.Link.exists_isotopic_of_segment`: a straight-line isotopy from a link to a family of
  curves.
* `Grid.Diagram.isotopic_leftTrefoil_of_isNearGridCurve`: a braided link near grid position for
  the trefoil diagram is the left-handed trefoil.
* `Grid.Diagram.isotopic_gridLink_trefoilFive`: the standard link of the trefoil diagram is the
  left-handed trefoil.
* `Grid.Diagram.presentsAt_leftTrefoil`, `Grid.Diagram.presents_leftTrefoil`: the trefoil diagram
  of grid number five presents the left-handed trefoil.
-/

open Real
open scoped Manifold ContDiff

namespace Knot

namespace Link

/-- **Straight-line isotopy to a family of curves.**  If every convex combination of the
components of a link `L` in a real normed space with the curves of a smooth periodic family `c`
is regular and injective up to the period, the combinations of different components being
disjoint, then the curves `c` form a link isotopic to `L`. -/
theorem exists_isotopic_of_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : Link 𝓘(ℝ, F) F n) (c : Fin n → ℝ → F) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Function.Periodic (c i) (2 * π))
    (hderiv : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i t, (1 - a) • deriv (L i) t + a • deriv (c i) t ≠ 0)
    (hinj : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • L i s + a • c i s = (1 - a) • L j t + a • c j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) :
    ∃ L' : Link 𝓘(ℝ, F) F n, (∀ i t, L' i t = c i t) ∧ L.IsotopicB L' := by
  have h1 : ∀ i t, deriv (c i) t ≠ 0 := fun i t => by
    have := hderiv 1 ⟨zero_le_one, le_rfl⟩ i t
    simpa using this
  have h2 : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun i j s t h =>
    hinj 1 ⟨zero_le_one, le_rfl⟩ i j s t (by simpa using h)
  exact ⟨Link.ofContDiff c hc hper h1 h2, fun i t => rfl,
    isotopic_of_segment L (Link.ofContDiff c hc hper h1 h2) hderiv hinj⟩

end Link

end Knot

namespace Grid

namespace Diagram

/-- Every parameter of `[0, 2π)` lies on one of the ten parts of length `π / 5`. -/
theorem exists_part_index {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2 * π) :
    ∃ k : ℕ, k < 10 ∧ (k : ℝ) * (π / 5) ≤ t ∧ t ≤ (k + 1) * (π / 5) := by
  have hπ := Real.pi_pos
  have h5 : (0 : ℝ) < π / 5 := by positivity
  refine ⟨⌊t / (π / 5)⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt (by positivity), div_lt_iff₀ h5]
    push_cast
    linarith
  · have := Nat.floor_le (by positivity : 0 ≤ t / (π / 5))
    rwa [le_div_iff₀ h5] at this
  · have := Nat.lt_floor_add_one (t / (π / 5))
    rw [div_lt_iff₀ h5] at this
    exact this.le


section Steps

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {Θ u : ℝ → ℝ}

/-- **The first motion keeps the curve embedded.**  For a curve near grid position for the
trefoil diagram with polar angle `Θ` about the axis, two points of the first turn and of the
second turn that lie above each other are kept apart by every convex combination, with a
positive weight on the second, of the height of the curve and of `sin (3Θ / 2 - π / 8)`. -/
theorem height_combination_ne (hg : trefoilFive.IsNearGridCurve 0 (L 0)) (hu : ∀ t, 0 < u t)
    (hxe : ∀ t, L 0 t 0 - 3 = u t * cos (Θ t)) (hye : ∀ t, L 0 t 1 - 2 = u t * sin (Θ t))
    (hturn : ∀ k : ℕ, k < 10 → ∀ t, (k : ℝ) * (π / 5) ≤ t → t ≤ (k + 1) * (π / 5) →
      |Θ t - turnNumber k * (π / 2)| < π / 2)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) (hs0 : 0 ≤ s)
    (hs1 : s < 2 * π) (hΘst : Θ s = Θ t + 2 * π) (hx : L 0 s 0 = L 0 t 0)
    (hy : L 0 s 1 = L 0 t 1) :
    (1 - a) * L 0 s 2 + a * sin (3 / 2 * Θ s - π / 8) ≠
      (1 - a) * L 0 t 2 + a * sin (3 / 2 * Θ t - π / 8) := by
  have hcont : Continuous (L 0) := (L.contDiff 0).continuous
  obtain ⟨kt, hkt, h1t, h2t⟩ := exists_part_index ht0 ht1
  obtain ⟨ks, hks, h1s, h2s⟩ := exists_part_index hs0 hs1
  have hA := height_of_crossing (x := fun t => L 0 t 0 - 3) (y := fun t => L 0 t 1 - 2)
    (z := fun t => L 0 t 2) hu hxe hye hkt hks (inBox_of_isNearGridCurve hg hcont hkt h1t h2t)
    (hturn kt hkt t h1t h2t) (inBox_of_isNearGridCurve hg hcont hks h1s h2s)
    (hturn ks hks s h1s h2s) hΘst (by simp only [hx]) (by simp only [hy])
  have hsin : sin (3 / 2 * Θ s - π / 8) = -sin (3 / 2 * Θ t - π / 8) := by
    rw [hΘst, show 3 / 2 * (Θ t + 2 * π) - π / 8 = 3 / 2 * Θ t - π / 8 + π + 2 * π by ring,
      Real.sin_add_two_pi, Real.sin_add_pi]
  intro h
  rw [hsin] at h
  rcases hA with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e1 : 0 ≤ (1 - a) * (L 0 t 2 - L 0 s 2) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 < a * sin (3 / 2 * Θ t - π / 8) := mul_pos ha0 h1
    linarith
  · have e1 : 0 ≤ (1 - a) * (L 0 s 2 - L 0 t 2) := mul_nonneg (by linarith) (by linarith)
    have e2 : a * sin (3 / 2 * Θ t - π / 8) < 0 := mul_neg_of_pos_of_neg ha0 h1
    linarith

/-- **The second motion keeps the curve embedded.**  For a curve near grid position for the
trefoil diagram with polar angle `Θ` and distance `u` from the axis, two points of the first turn
and of the second turn in the same direction, at which `sin (3Θ / 2 - π / 8)` takes the same
value, are kept apart by every convex combination of the distance `u` and of
`2 + cos (3Θ / 2 - π / 8)`. -/
theorem radius_combination_ne (hg : trefoilFive.IsNearGridCurve 0 (L 0)) (hu : ∀ t, 0 < u t)
    (hxe : ∀ t, L 0 t 0 - 3 = u t * cos (Θ t)) (hye : ∀ t, L 0 t 1 - 2 = u t * sin (Θ t))
    (hturn : ∀ k : ℕ, k < 10 → ∀ t, (k : ℝ) * (π / 5) ≤ t → t ≤ (k + 1) * (π / 5) →
      |Θ t - turnNumber k * (π / 2)| < π / 2)
    (hmono : StrictMono Θ) (hΘper : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π)
    (hΘlo : 3 * π / 4 < Θ 0) (hΘhi : Θ 0 < π)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) (hs0 : 0 ≤ s)
    (hs1 : s < 2 * π) (hΘst : Θ s = Θ t + 2 * π)
    (hsin : sin (3 / 2 * Θ s - π / 8) = sin (3 / 2 * Θ t - π / 8)) :
    (1 - a) * u s + a * (2 + cos (3 / 2 * Θ s - π / 8)) ≠
      (1 - a) * u t + a * (2 + cos (3 / 2 * Θ t - π / 8)) := by
  have hπ := Real.pi_pos
  have hcont : Continuous (L 0) := (L.contDiff 0).continuous
  obtain ⟨kt, hkt, h1t, h2t⟩ := exists_part_index ht0 ht1
  obtain ⟨ks, hks, h1s, h2s⟩ := exists_part_index hs0 hs1
  have e : 3 / 2 * Θ s - π / 8 = 3 / 2 * Θ t - π / 8 + π + 2 * π := by
    rw [hΘst]
    ring
  have hsin' : sin (3 / 2 * Θ s - π / 8) = -sin (3 / 2 * Θ t - π / 8) := by
    rw [e, Real.sin_add_two_pi, Real.sin_add_pi]
  have hcos' : cos (3 / 2 * Θ s - π / 8) = -cos (3 / 2 * Θ t - π / 8) := by
    rw [e, Real.cos_add_two_pi, Real.cos_add_pi]
  have h0 : sin (3 / 2 * Θ t - π / 8) = 0 := by linarith
  have hlo : 3 * π / 4 < Θ t := lt_of_lt_of_le hΘlo (hmono.monotone ht0)
  have hhi : Θ t < 3 * π := by
    have h1 := hmono hs1
    rw [show (2 : ℝ) * π = 0 + 2 * π by ring, hΘper 0] at h1
    linarith
  have hB := radius_of_equal_height (x := fun t => L 0 t 0 - 3) (y := fun t => L 0 t 1 - 2)
    (z := fun t => L 0 t 2) hu hxe hye hkt hks (inBox_of_isNearGridCurve hg hcont hkt h1t h2t)
    (hturn kt hkt t h1t h2t) (inBox_of_isNearGridCurve hg hcont hks h1s h2s)
    (hturn ks hks s h1s h2s) hΘst hlo hhi h0
  intro h
  rw [hcos'] at h
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at h
    have e1 : 0 ≤ (1 - a) * (u t - u s) := mul_nonneg (by linarith) (by linarith)
    rcases ha0.eq_or_lt with rfl | ha0'
    · linarith
    · linarith
  · rw [h1] at h
    have e1 : 0 ≤ (1 - a) * (u s - u t) := mul_nonneg (by linarith) (by linarith)
    rcases ha0.eq_or_lt with rfl | ha0'
    · linarith
    · linarith

end Steps


/-! ### The two motions -/

/-- The curve with the projection of `c` to the plane of the first two coordinates and with the
height `sin (3Θ / 2 - π / 8)`. -/
noncomputable def liftedCurve (c : ℝ → EuclideanSpace ℝ (Fin 3)) (Θ : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[c t 0, c t 1, sin (3 / 2 * Θ t - π / 8)]

/-- The trefoil curve on the torus of revolution about the vertical axis through the point
`(3, 2)`, turned so that its heights vanish in the directions `π / 12 + 2kπ / 3`, and run with
the polar angle `Θ`. -/
noncomputable def roundTrefoil (Θ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + (2 + cos (3 / 2 * Θ t - π / 8)) * cos (Θ t),
    2 + (2 + cos (3 / 2 * Θ t - π / 8)) * sin (Θ t), sin (3 / 2 * Θ t - π / 8)]

section Curves

variable {c : ℝ → EuclideanSpace ℝ (Fin 3)} {Θ : ℝ → ℝ}

/-- The phase `3Θ / 2 - π / 8` of an angle that advances by two full turns over a period
advances by three full turns. -/
theorem phase_add_two_pi (hΘ : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π) (t : ℝ) :
    sin (3 / 2 * Θ (t + 2 * π) - π / 8) = sin (3 / 2 * Θ t - π / 8) ∧
      cos (3 / 2 * Θ (t + 2 * π) - π / 8) = cos (3 / 2 * Θ t - π / 8) ∧
      sin (Θ (t + 2 * π)) = sin (Θ t) ∧ cos (Θ (t + 2 * π)) = cos (Θ t) := by
  have e1 : 3 / 2 * Θ (t + 2 * π) - π / 8 = 3 / 2 * Θ t - π / 8 + ((3 : ℤ) : ℝ) * (2 * π) := by
    rw [hΘ t]
    push_cast
    ring
  have e2 : Θ (t + 2 * π) = Θ t + ((2 : ℤ) : ℝ) * (2 * π) := by
    rw [hΘ t]
    push_cast
    ring
  rw [e1, e2]
  exact ⟨Real.sin_add_int_mul_two_pi _ _, Real.cos_add_int_mul_two_pi _ _,
    Real.sin_add_int_mul_two_pi _ _, Real.cos_add_int_mul_two_pi _ _⟩

/-- The curve `Grid.Diagram.liftedCurve` is smooth. -/
theorem contDiff_liftedCurve (hc : ContDiff ℝ ∞ c) (hΘ : ContDiff ℝ ∞ Θ) :
    ContDiff ℝ ∞ (liftedCurve c Θ) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_euclidean.1 hc 0
  · exact contDiff_euclidean.1 hc 1
  · exact Real.contDiff_sin.comp ((contDiff_const.mul hΘ).sub contDiff_const)

/-- The curve `Grid.Diagram.liftedCurve` is closed. -/
theorem periodic_liftedCurve (hc : Function.Periodic c (2 * π))
    (hΘ : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π) : Function.Periodic (liftedCurve c Θ) (2 * π) := by
  intro t
  unfold liftedCurve
  rw [hc t, (phase_add_two_pi hΘ t).1]

/-- The curve `Grid.Diagram.roundTrefoil` is smooth. -/
theorem contDiff_roundTrefoil (hΘ : ContDiff ℝ ∞ Θ) : ContDiff ℝ ∞ (roundTrefoil Θ) := by
  have hφ : ContDiff ℝ ∞ fun t => 3 / 2 * Θ t - π / 8 := (contDiff_const.mul hΘ).sub contDiff_const
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.add ((contDiff_const.add (Real.contDiff_cos.comp hφ)).mul
      (Real.contDiff_cos.comp hΘ))
  · exact contDiff_const.add ((contDiff_const.add (Real.contDiff_cos.comp hφ)).mul
      (Real.contDiff_sin.comp hΘ))
  · exact Real.contDiff_sin.comp hφ

/-- The curve `Grid.Diagram.roundTrefoil` is closed. -/
theorem periodic_roundTrefoil (hΘ : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π) :
    Function.Periodic (roundTrefoil Θ) (2 * π) := by
  intro t
  obtain ⟨h1, h2, h3, h4⟩ := phase_add_two_pi hΘ t
  unfold roundTrefoil
  rw [h1, h2, h3, h4]

end Curves

section Motions

variable (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
  {Θ u : ℝ → ℝ}

/-- **The first motion.**  A braided link near grid position for the trefoil diagram is isotopic
to the link with the same projection to the plane and the height `sin (3Θ / 2 - π / 8)`, where
`Θ` is the polar angle about the axis. -/
theorem exists_isotopic_liftedCurve (hg : trefoilFive.IsNearGridCurve 0 (L 0))
    (hW : ∀ t, 0 < (L 0 t 0 - 3) * deriv (fun t => L 0 t 1) t -
      (L 0 t 1 - 2) * deriv (fun t => L 0 t 0) t)
    (hΘs : ContDiff ℝ ∞ Θ) (hmono : StrictMono Θ) (hΘper : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π)
    (hu : ∀ t, 0 < u t) (hxe : ∀ t, L 0 t 0 - 3 = u t * cos (Θ t))
    (hye : ∀ t, L 0 t 1 - 2 = u t * sin (Θ t))
    (hturn : ∀ k : ℕ, k < 10 → ∀ t, (k : ℝ) * (π / 5) ≤ t → t ≤ (k + 1) * (π / 5) →
      |Θ t - turnNumber k * (π / 2)| < π / 2) :
    ∃ LM : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ i t, LM i t = liftedCurve (L 0) Θ t) ∧ L.IsotopicB LM := by
  have hc : ContDiff ℝ ∞ (L 0) := L.contDiff 0
  have hd : Differentiable ℝ (L 0) := hc.differentiable (by simp)
  have hMs : ContDiff ℝ ∞ (liftedCurve (L 0) Θ) := contDiff_liftedCurve hc hΘs
  have hMd : Differentiable ℝ (liftedCurve (L 0) Θ) := hMs.differentiable (by simp)
  have hMper := periodic_liftedCurve (L.periodic 0) hΘper
  have hM0 : (fun t => liftedCurve (L 0) Θ t 0) = fun t => L 0 t 0 := rfl
  have hM1 : (fun t => liftedCurve (L 0) Θ t 1) = fun t => L 0 t 1 := rfl
  refine Knot.Link.exists_isotopic_of_segment L (fun _ => liftedCurve (L 0) Θ) (fun _ => hMs)
    (fun _ => hMper) ?_ ?_
  · -- the combinations are regular
    intro a ha i t h0
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hj : ∀ j : Fin 3, (1 - a) * deriv (fun t => L 0 t j) t +
        a * deriv (fun t => liftedCurve (L 0) Θ t j) t = 0 := by
      intro j
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
      rw [deriv_euclidean_apply (hd t) j, deriv_euclidean_apply (hMd t) j] at h1
      exact h1
    have h0' := hj 0
    have h1' := hj 1
    rw [hM0] at h0'
    rw [hM1] at h1'
    have hx' : deriv (fun t => L 0 t 0) t = 0 := by linarith
    have hy' : deriv (fun t => L 0 t 1) t = 0 := by linarith
    have := hW t
    rw [hx', hy'] at this
    simp at this
  · -- the combinations are embedded
    intro a ha i j s t h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨rfl, ?_⟩
    rcases ha.1.eq_or_lt with rfl | ha0
    · rw [sub_zero, one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero] at h
      exact (L.injective h).2
    have hcoord : ∀ s t : ℝ, (1 - a) • L 0 s + a • liftedCurve (L 0) Θ s =
        (1 - a) • L 0 t + a • liftedCurve (L 0) Θ t →
        L 0 s 0 = L 0 t 0 ∧ L 0 s 1 = L 0 t 1 ∧
          (1 - a) * L 0 s 2 + a * sin (3 / 2 * Θ s - π / 8) =
            (1 - a) * L 0 t 2 + a * sin (3 / 2 * Θ t - π / 8) := by
      intro s t h
      have hj : ∀ j : Fin 3, (1 - a) * L 0 s j + a * liftedCurve (L 0) Θ s j =
          (1 - a) * L 0 t j + a * liftedCurve (L 0) Θ t j := by
        intro j
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1
      have h0 := hj 0
      have h1 := hj 1
      have h2 := hj 2
      have e0 : ∀ r, liftedCurve (L 0) Θ r 0 = L 0 r 0 := fun _ => rfl
      have e1 : ∀ r, liftedCurve (L 0) Θ r 1 = L 0 r 1 := fun _ => rfl
      have e2 : ∀ r, liftedCurve (L 0) Θ r 2 = sin (3 / 2 * Θ r - π / 8) := fun _ => rfl
      rw [e0, e0] at h0
      rw [e1, e1] at h1
      rw [e2, e2] at h2
      exact ⟨by linarith, by linarith, h2⟩
    obtain ⟨hx, hy, -⟩ := hcoord s t h
    obtain ⟨-, m, hm⟩ := eq_and_exists_int_of_polar (hu s) (hu t)
      (by rw [← hxe, ← hxe, hx]) (by rw [← hye, ← hye, hy])
    refine exists_int_of_angle_sub (F := fun t => (1 - a) • L 0 t + a • liftedCurve (L 0) Θ t)
      (fun t => ?_) hmono hΘper (fun s t ht0 ht1 hs0 hs1 hΘst hF => ?_) hm h
    · show (1 - a) • L 0 (t + 2 * π) + a • liftedCurve (L 0) Θ (t + 2 * π) = _
      rw [L.periodic 0 t, hMper t]
    · obtain ⟨hx, hy, hz⟩ := hcoord s t hF
      exact height_combination_ne hg hu hxe hye hturn ha0 ha.2 ht0 ht1 hs0 hs1 hΘst hx hy hz

/-- **The second motion.**  The link with the projection of a braided link near grid position for
the trefoil diagram and with the height `sin (3Θ / 2 - π / 8)` is isotopic to the trefoil on a
torus of revolution about the axis, run with the polar angle `Θ`: the distance from the axis is
changed to `2 + cos (3Θ / 2 - π / 8)`. -/
theorem exists_isotopic_roundTrefoil (hg : trefoilFive.IsNearGridCurve 0 (L 0))
    (hW : ∀ t, 0 < (L 0 t 0 - 3) * deriv (fun t => L 0 t 1) t -
      (L 0 t 1 - 2) * deriv (fun t => L 0 t 0) t)
    {w : ℝ → ℝ} (hΘs : ContDiff ℝ ∞ Θ) (hΘd : ∀ t, HasDerivAt Θ (w t) t) (hw : ∀ t, 0 < w t)
    (hΘper : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π) (hΘlo : 3 * π / 4 < Θ 0) (hΘhi : Θ 0 < π)
    (hu : ∀ t, 0 < u t) (hxe : ∀ t, L 0 t 0 - 3 = u t * cos (Θ t))
    (hye : ∀ t, L 0 t 1 - 2 = u t * sin (Θ t))
    (hturn : ∀ k : ℕ, k < 10 → ∀ t, (k : ℝ) * (π / 5) ≤ t → t ≤ (k + 1) * (π / 5) →
      |Θ t - turnNumber k * (π / 2)| < π / 2)
    (LM : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hLM : ∀ i t, LM i t = liftedCurve (L 0) Θ t) :
    ∃ LE : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ i t, LE i t = roundTrefoil Θ t) ∧ LM.IsotopicB LE := by
  have hmono : StrictMono Θ := strictMono_of_deriv_pos fun t => by
    rw [(hΘd t).deriv]
    exact hw t
  have hMs : ContDiff ℝ ∞ (liftedCurve (L 0) Θ) := contDiff_liftedCurve (L.contDiff 0) hΘs
  have hMd : Differentiable ℝ (liftedCurve (L 0) Θ) := hMs.differentiable (by simp)
  have hMper := periodic_liftedCurve (L.periodic 0) hΘper
  have hEs : ContDiff ℝ ∞ (roundTrefoil Θ) := contDiff_roundTrefoil hΘs
  have hEd : Differentiable ℝ (roundTrefoil Θ) := hEs.differentiable (by simp)
  have hEper := periodic_roundTrefoil hΘper
  have hLM0 : ∀ i, LM i = liftedCurve (L 0) Θ := fun i => funext (hLM i)
  have hM0 : (fun t => liftedCurve (L 0) Θ t 0) = fun t => L 0 t 0 := rfl
  have hM1 : (fun t => liftedCurve (L 0) Θ t 1) = fun t => L 0 t 1 := rfl
  refine Knot.Link.exists_isotopic_of_segment LM (fun _ => roundTrefoil Θ) (fun _ => hEs)
    (fun _ => hEper) ?_ ?_
  · -- the combinations are regular
    intro a ha i t h0
    rw [hLM0 i] at h0
    have hj : ∀ j : Fin 3, (1 - a) * deriv (fun t => liftedCurve (L 0) Θ t j) t +
        a * deriv (fun t => roundTrefoil Θ t j) t = 0 := by
      intro j
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
      rw [deriv_euclidean_apply (hMd t) j, deriv_euclidean_apply (hEd t) j] at h1
      exact h1
    have hφd : HasDerivAt (fun t => 3 / 2 * Θ t - π / 8) (3 / 2 * w t) t :=
      ((hΘd t).const_mul (3 / 2)).sub_const _
    have hρd : HasDerivAt (fun t => 2 + cos (3 / 2 * Θ t - π / 8))
        (-sin (3 / 2 * Θ t - π / 8) * (3 / 2 * w t)) t := hφd.cos.const_add 2
    have hE0 : HasDerivAt (fun t => roundTrefoil Θ t 0)
        (-sin (3 / 2 * Θ t - π / 8) * (3 / 2 * w t) * cos (Θ t) +
          (2 + cos (3 / 2 * Θ t - π / 8)) * (-sin (Θ t) * w t)) t :=
      (hρd.mul (hΘd t).cos).const_add 3
    have hE1 : HasDerivAt (fun t => roundTrefoil Θ t 1)
        (-sin (3 / 2 * Θ t - π / 8) * (3 / 2 * w t) * sin (Θ t) +
          (2 + cos (3 / 2 * Θ t - π / 8)) * (cos (Θ t) * w t)) t :=
      (hρd.mul (hΘd t).sin).const_add 2
    have h0' := hj 0
    have h1' := hj 1
    rw [hE0.deriv, hM0] at h0'
    rw [hE1.deriv, hM1] at h1'
    have hWt := hW t
    rw [hxe t, hye t] at hWt
    have hD : 0 < cos (Θ t) * deriv (fun t => L 0 t 1) t -
        sin (Θ t) * deriv (fun t => L 0 t 0) t := by
      have h2 : 0 < u t * (cos (Θ t) * deriv (fun t => L 0 t 1) t -
          sin (Θ t) * deriv (fun t => L 0 t 0) t) := by linarith
      exact (mul_pos_iff_of_pos_left (hu t)).1 h2
    have hρ : 0 < 2 + cos (3 / 2 * Θ t - π / 8) := by
      linarith [Real.neg_one_le_cos (3 / 2 * Θ t - π / 8)]
    have hpos : 0 < (1 - a) * (cos (Θ t) * deriv (fun t => L 0 t 1) t -
        sin (Θ t) * deriv (fun t => L 0 t 0) t) +
        a * ((2 + cos (3 / 2 * Θ t - π / 8)) * w t) := by
      rcases ha.1.eq_or_lt with rfl | ha0
      · simpa using hD
      · have e1 := mul_nonneg (sub_nonneg.2 ha.2) hD.le
        have e2 := mul_pos ha0 (mul_pos hρ (hw t))
        linarith
    have hzero : (1 - a) * (cos (Θ t) * deriv (fun t => L 0 t 1) t -
        sin (Θ t) * deriv (fun t => L 0 t 0) t) +
        a * ((2 + cos (3 / 2 * Θ t - π / 8)) * w t) = 0 := by
      linear_combination cos (Θ t) * h1' - sin (Θ t) * h0' -
        a * (2 + cos (3 / 2 * Θ t - π / 8)) * w t * sin_sq_add_cos_sq (Θ t)
    linarith
  · -- the combinations are embedded
    intro a ha i j s t h
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rw [hLM0 i, hLM0 j] at h
    have hR : ∀ r, 0 < (1 - a) * u r + a * (2 + cos (3 / 2 * Θ r - π / 8)) := by
      intro r
      have h1 := Real.neg_one_le_cos (3 / 2 * Θ r - π / 8)
      rcases ha.1.eq_or_lt with rfl | ha0
      · simpa using hu r
      · have e1 := mul_nonneg (sub_nonneg.2 ha.2) (hu r).le
        have e2 := mul_pos ha0 (by linarith : 0 < 2 + cos (3 / 2 * Θ r - π / 8))
        linarith
    have hcoord : ∀ s t : ℝ, (1 - a) • liftedCurve (L 0) Θ s + a • roundTrefoil Θ s =
        (1 - a) • liftedCurve (L 0) Θ t + a • roundTrefoil Θ t →
        ((1 - a) * u s + a * (2 + cos (3 / 2 * Θ s - π / 8))) * cos (Θ s) =
          ((1 - a) * u t + a * (2 + cos (3 / 2 * Θ t - π / 8))) * cos (Θ t) ∧
        ((1 - a) * u s + a * (2 + cos (3 / 2 * Θ s - π / 8))) * sin (Θ s) =
          ((1 - a) * u t + a * (2 + cos (3 / 2 * Θ t - π / 8))) * sin (Θ t) ∧
        sin (3 / 2 * Θ s - π / 8) = sin (3 / 2 * Θ t - π / 8) := by
      intro s t h
      have hj : ∀ j : Fin 3, (1 - a) * liftedCurve (L 0) Θ s j + a * roundTrefoil Θ s j =
          (1 - a) * liftedCurve (L 0) Θ t j + a * roundTrefoil Θ t j := by
        intro j
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1
      have h0 := hj 0
      have h1 := hj 1
      have h2 := hj 2
      have e0 : ∀ r, liftedCurve (L 0) Θ r 0 = 3 + u r * cos (Θ r) := fun r => by
        show L 0 r 0 = _
        linarith [hxe r]
      have e1 : ∀ r, liftedCurve (L 0) Θ r 1 = 2 + u r * sin (Θ r) := fun r => by
        show L 0 r 1 = _
        linarith [hye r]
      have e2 : ∀ r, liftedCurve (L 0) Θ r 2 = sin (3 / 2 * Θ r - π / 8) := fun _ => rfl
      have f0 : ∀ r, roundTrefoil Θ r 0 =
          3 + (2 + cos (3 / 2 * Θ r - π / 8)) * cos (Θ r) := fun _ => rfl
      have f1 : ∀ r, roundTrefoil Θ r 1 =
          2 + (2 + cos (3 / 2 * Θ r - π / 8)) * sin (Θ r) := fun _ => rfl
      have f2 : ∀ r, roundTrefoil Θ r 2 = sin (3 / 2 * Θ r - π / 8) := fun _ => rfl
      rw [e0, e0, f0, f0] at h0
      rw [e1, e1, f1, f1] at h1
      rw [e2, e2, f2, f2] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨h0, h1, -⟩ := hcoord s t h
    obtain ⟨-, m, hm⟩ := eq_and_exists_int_of_polar (hR s) (hR t) h0 h1
    refine exists_int_of_angle_sub
      (F := fun t => (1 - a) • liftedCurve (L 0) Θ t + a • roundTrefoil Θ t)
      (fun t => ?_) hmono hΘper (fun s t ht0 ht1 hs0 hs1 hΘst hF => ?_) hm h
    · show (1 - a) • liftedCurve (L 0) Θ (t + 2 * π) + a • roundTrefoil Θ (t + 2 * π) = _
      rw [hMper t, hEper t]
    · obtain ⟨h0, h1, h2⟩ := hcoord s t hF
      obtain ⟨hRst, -⟩ := eq_and_exists_int_of_polar (hR s) (hR t) h0 h1
      exact radius_combination_ne hg hu hxe hye hturn hmono hΘper hΘlo hΘhi ha.1 ha.2 ht0 ht1
        hs0 hs1 hΘst h2 hRst

/-- **A braided link near grid position for the trefoil diagram is the left-handed trefoil.**
A link near grid position for the trefoil diagram of grid number five whose angular velocity
about the vertical axis through the point `(3, 2)` is positive is isotopic to the trefoil
`Knot.leftTrefoil` on the torus of revolution: first the heights are changed, then the distances
from the axis, at a fixed polar angle; the result is the trefoil curve run with another
parameter, turned about its axis and translated. -/
theorem isotopic_leftTrefoil_of_isNearGridCurve (hg : trefoilFive.IsNearGridCurve 0 (L 0))
    (hW : ∀ t, 0 < (L 0 t 0 - 3) * deriv (fun t => L 0 t 1) t -
      (L 0 t 1 - 2) * deriv (fun t => L 0 t 0) t) : L.IsotopicB Knot.leftTrefoil := by
  obtain ⟨Θ, u, w, hΘs, hΘd, hw, hΘper, hΘlo, hΘhi, hu, hxe, hye, -, hturn⟩ :=
    exists_winding (L.contDiff 0) (L.periodic 0) hg hW
  have hmono : StrictMono Θ := strictMono_of_deriv_pos fun t => by
    rw [(hΘd t).deriv]
    exact hw t
  obtain ⟨LM, hLM, h1⟩ := exists_isotopic_liftedCurve L hg hW hΘs hmono hΘper hu hxe hye hturn
  obtain ⟨LE, hLE, h2⟩ := exists_isotopic_roundTrefoil L hg hW hΘs hΘd hw hΘper hΘlo hΘhi hu
    hxe hye hturn LM hLM
  -- the change of parameter
  have hψs : ContDiff ℝ ∞ fun t => Θ t / 2 - π / 24 := (hΘs.div_const 2).sub contDiff_const
  have hψd : ∀ t, 0 < deriv (fun t => Θ t / 2 - π / 24) t := fun t => by
    have h : HasDerivAt (fun t => Θ t / 2 - π / 24) (w t / 2) t :=
      ((hΘd t).div_const 2).sub_const _
    rw [h.deriv]
    exact half_pos (hw t)
  have hψper : ∀ t, Θ (t + 2 * π) / 2 - π / 24 = Θ t / 2 - π / 24 + 2 * π := fun t => by
    rw [hΘper t]
    ring
  have h3 := Knot.Link.isotopic_reparam Knot.leftTrefoil (fun _ t => Θ t / 2 - π / 24)
    (fun _ => hψs) (fun _ => hψd) (fun _ => hψper)
  have h4 : (Knot.leftTrefoil.reparam (fun _ t => Θ t / 2 - π / 24) (fun _ => hψs)
      (fun _ => hψd) (fun _ => hψper)).IsotopicB LE := by
    refine Knot.Link.isotopic_of_rotation_third_axis_add (π / 12) !₂[3, 2, 0] (fun i t => ?_)
    have e3 : 3 * (Θ t / 2 - π / 24) = 3 / 2 * Θ t - π / 8 := by ring
    have hcosΘ : cos (Θ t) = cos (2 * (Θ t / 2 - π / 24)) * cos (π / 12) -
        sin (2 * (Θ t / 2 - π / 24)) * sin (π / 12) := by
      rw [← Real.cos_add]
      congr 1
      ring
    have hsinΘ : sin (Θ t) = sin (2 * (Θ t / 2 - π / 24)) * cos (π / 12) +
        cos (2 * (Θ t / 2 - π / 24)) * sin (π / 12) := by
      rw [← Real.sin_add]
      congr 1
      ring
    rw [hLE i t]
    ext j
    fin_cases j
    · show 3 + (2 + cos (3 / 2 * Θ t - π / 8)) * cos (Θ t) =
        (2 + cos (3 * (Θ t / 2 - π / 24))) * cos (2 * (Θ t / 2 - π / 24)) * cos (π / 12) -
          (2 + cos (3 * (Θ t / 2 - π / 24))) * sin (2 * (Θ t / 2 - π / 24)) * sin (π / 12) + 3
      rw [e3, hcosΘ]
      ring
    · show 2 + (2 + cos (3 / 2 * Θ t - π / 8)) * sin (Θ t) =
        (2 + cos (3 * (Θ t / 2 - π / 24))) * cos (2 * (Θ t / 2 - π / 24)) * sin (π / 12) +
          (2 + cos (3 * (Θ t / 2 - π / 24))) * sin (2 * (Θ t / 2 - π / 24)) * cos (π / 12) + 2
      rw [e3, hsinΘ]
      ring
    · show sin (3 / 2 * Θ t - π / 8) = sin (3 * (Θ t / 2 - π / 24)) + 0
      rw [e3, add_zero]
  exact (h1.trans h2).trans (h3.trans h4).symm

end Motions

/-! ### The link of the trefoil diagram -/

/-- The vertical segments of the picture of the trefoil diagram of grid number five run
counterclockwise around the point `(3, 2)`. -/
theorem trefoilFive_vertical (j : Fin 5) :
    0 < (((trefoilFive.O j : ℕ) : ℝ) - (trefoilFive.X j : ℕ)) * ((j : ℕ) + 1 / 2 - 3) := by
  have hX : ∀ j : Fin 5, (trefoilFive.X j : ℕ) = (j + 2 : ℕ) % 5 := by decide
  have hO : ∀ j : Fin 5, (trefoilFive.O j : ℕ) = j := by decide
  rw [hX, hO]
  fin_cases j <;> norm_num

/-- The horizontal segments of the picture of the trefoil diagram of grid number five run
counterclockwise around the point `(3, 2)`. -/
theorem trefoilFive_horizontal (j : Fin 5) :
    0 < (((trefoilFive.next j : ℕ) : ℝ) - (j : ℕ)) * (2 - ((trefoilFive.O j : ℕ) + 1 / 2)) := by
  have hN : ∀ j : Fin 5, (trefoilFive.next j : ℕ) = (j + 3 : ℕ) % 5 := by decide
  have hO : ∀ j : Fin 5, (trefoilFive.O j : ℕ) = j := by decide
  rw [hN, hO]
  fin_cases j <;> norm_num

/-- One column suffices to mark the component of the trefoil diagram. -/
theorem trefoilFive_injective : Function.Injective (trefoilFive.comp ∘ ![0]) :=
  Function.injective_of_subsingleton _

/-- The column `0` lies on the only component of the trefoil diagram. -/
theorem trefoilFive_bijective : Function.Bijective (trefoilFive.comp ∘ ![0]) := by
  refine ⟨trefoilFive_injective, fun c => ⟨0, ?_⟩⟩
  have : Subsingleton trefoilFive.Component :=
    Fintype.card_le_one_iff_subsingleton.1 trefoilFive_card_component.le
  exact Subsingleton.elim _ _

/-- **The standard link of the trefoil diagram of grid number five is the left-handed trefoil**,
up to isotopy: the standard curve is turned a little about the vertical axis through the point
`(3, 2)` so that it winds around this axis, and the braided curve is moved to the trefoil on a
torus of revolution about the axis. -/
theorem isotopic_gridLink_trefoilFive :
    (trefoilFive.gridLink ![0] trefoilFive_injective).IsotopicB Knot.leftTrefoil := by
  obtain ⟨N, hNs, hNper, hNg, hNz, hNW⟩ := exists_isNearGridCurve_braided
    (contDiff_gridCurve trefoilFive 0) (periodic_gridCurve trefoilFive 0)
    (isGridCurve_gridCurve trefoilFive 0) (deriv_gridCurve_ne_zero trefoilFive 0) 3 2
    trefoilFive_vertical trefoilFive_horizontal
  have hNd : Differentiable ℝ N := hNs.differentiable (by simp)
  have hstart : ∀ k : Fin 1, (![0] : Fin 1 → Fin 5) k = 0 := fun k => by
    rw [Matrix.cons_val_fin_one]
  have hNg' : ∀ k : Fin 1, trefoilFive.IsNearGridCurve ((![0] : Fin 1 → Fin 5) k) N :=
    fun k => by
      rw [hstart k]
      exact hNg
  have hinj : ∀ (i j : Fin 1) (s t : ℝ), N s = N t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun i j s t h =>
    injective_of_isNearGridCurve (γ := fun _ => N) trefoilFive_injective hNg'
      (fun _ => hNs.continuous) (fun _ => hNper) (k := i) (k' := j) h
  obtain ⟨LN, hLN⟩ : ∃ LN : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1, ∀ i, LN i = N :=
    ⟨Knot.Link.ofContDiff (fun _ => N) (fun _ => hNs) (fun _ => hNper)
      (fun _ s => hNg.deriv_ne_zero hNd hNz s) hinj, fun _ => rfl⟩
  have h1 : (trefoilFive.gridLink ![0] trefoilFive_injective).IsotopicB LN :=
    isotopic_of_isNearGridCurve trefoilFive_injective
      (isNearGridCurve_gridLink trefoilFive ![0] trefoilFive_injective)
      (fun k => by rw [hLN k]; exact hNg' k)
      (fun k m => by rw [hLN k, hstart k]; exact hNz m)
  exact h1.trans (isotopic_leftTrefoil_of_isNearGridCurve LN (by rw [hLN 0]; exact hNg)
    (by rw [hLN 0]; exact hNW))

/-- **The trefoil diagram of grid number five presents the left-handed trefoil**, its component
marked by the column `0`. -/
theorem presentsAt_leftTrefoil : trefoilFive.PresentsAt ![0] Knot.leftTrefoil.toSphere :=
  (presentsAt_iff_isotopic_gridLink trefoilFive_bijective).2
    isotopic_gridLink_trefoilFive.toSphere

/-- **The trefoil diagram of grid number five presents the left-handed trefoil.** -/
theorem presents_leftTrefoil : trefoilFive.Presents Knot.leftTrefoil.toSphere :=
  presentsAt_leftTrefoil.presents

end Diagram

end Grid
