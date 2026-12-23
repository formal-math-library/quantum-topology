/-
The rays of a disc after a full twist.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Spiral

/-!
# The rays of a disc after a full twist

A full twist about the vertex of a disc gives each of its rays one minimum below the vertex and one
maximum above it.

## Main definitions

* `FurtherNotions.PlanarIsotopy.turnedRay`: a ray after the twist.
* `FurtherNotions.PlanarIsotopy.IsTurned`: a set which consists, near and below a vertex, of the rays
  after the twist.

## Main results

* `FurtherNotions.PlanarIsotopy.ncard_turn_left`, `FurtherNotions.PlanarIsotopy.ncard_turn_right`: the
  number of points at a given height.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_eq_cone`: a drawing of a single disc consists of rays
  near the vertex.
-/

open Set Filter Topology ShadedPlanar
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The heights after a full twist

A full twist carries a ray which points upwards to a curve whose height, from the centre on,
increases up to a maximum above the centre, decreases down to a minimum below it and then increases
for ever. The points of the curve at a given height are counted on either side of the diagonal. -/

section TurnHeights

variable {θ ε l u y : ℝ}

/-- Beyond its minimum the twisted ray lies to the left of the diagonal and goes up. -/
theorem turn_outer (hε : 0 < ε) (hθ : Real.pi / 4 + 2 * ε ≤ θ) (hθ' : θ < 3 * Real.pi / 4)
    (hu : l + θ - 5 * Real.pi / 4 < u) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ u).re <
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).im ∧
      0 < deriv (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) u := by
  have hpi := Real.pi_pos
  have h0 := (twistAngle_mem hε Real.two_pi_pos.le l u).1
  have hφ : θ + twistAngle (2 * Real.pi) ε l u < 5 * Real.pi / 4 ∧
      (u ≤ l - ε ∨ θ + twistAngle (2 * Real.pi) ε l u < Real.pi) := by
    rcases le_or_gt u (l - ε) with h | h
    · rw [twistAngle_of_mem hε (by linarith) h]
      exact ⟨by linarith, Or.inl h⟩
    · have h1 := antitone_twistAngle hε Real.two_pi_pos.le l h.le
      rw [twistAngle_of_mem hε (by linarith) le_rfl] at h1
      exact ⟨by linarith, Or.inr (by linarith)⟩
  have hD : (spiral (twistAngle (2 * Real.pi) ε l) θ u).re <
      (spiral (twistAngle (2 * Real.pi) ε l) θ u).im := by
    rw [spiral_re, spiral_im]
    exact mul_lt_mul_of_pos_left (cos_lt_sin (by linarith) hφ.1) (Real.exp_pos u)
  refine ⟨hD, deriv_spiral_im_pos hε Real.two_pi_pos.le hD ?_⟩
  rcases hφ.2 with h | h
  · exact Or.inl ⟨by linarith, h⟩
  · refine Or.inr ?_
    rw [spiral_im]
    exact mul_pos (Real.exp_pos u) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h)

/-- Between its maximum and its minimum the twisted ray lies to the right of the diagonal and goes
down. -/
theorem turn_middle (hε : 0 < ε) (hθ : Real.pi / 4 + 2 * ε ≤ θ) (hθ' : θ < 3 * Real.pi / 4)
    (hu : l + θ - 9 * Real.pi / 4 < u) (hu' : u < l + θ - 5 * Real.pi / 4) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ u).im <
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).re ∧
      deriv (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) u < 0 := by
  have hpi := Real.pi_pos
  have hD : (spiral (twistAngle (2 * Real.pi) ε l) θ u).im <
      (spiral (twistAngle (2 * Real.pi) ε l) θ u).re := by
    rw [spiral_re, spiral_im, twistAngle_of_mem hε (by linarith) (by linarith)]
    exact mul_lt_mul_of_pos_left (sin_lt_cos (by linarith) (by linarith)) (Real.exp_pos u)
  exact ⟨hD, deriv_spiral_im_neg hε Real.two_pi_pos.le hD (Or.inl ⟨by linarith, by linarith⟩)⟩

/-- Before its maximum the twisted ray lies above the centre and to the left of the diagonal, and
goes up. -/
theorem turn_inner (hε : 0 < ε) (hθ : Real.pi / 4 + 2 * ε ≤ θ) (hθ' : θ < 3 * Real.pi / 4)
    (hu : u < l + θ - 9 * Real.pi / 4) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ u).re <
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).im ∧
      0 < (spiral (twistAngle (2 * Real.pi) ε l) θ u).im ∧
      0 < deriv (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) u := by
  have hpi := Real.pi_pos
  have h0 := (twistAngle_mem hε Real.two_pi_pos.le l u).2
  have hφ : 9 * Real.pi / 4 < θ + twistAngle (2 * Real.pi) ε l u := by
    rcases le_or_gt (l - 2 * Real.pi + ε) u with h | h
    · rw [twistAngle_of_mem hε h (by linarith)]
      linarith
    · have h1 := antitone_twistAngle hε Real.two_pi_pos.le l h.le
      rw [twistAngle_of_mem hε le_rfl (by linarith)] at h1
      linarith
  have hD : (spiral (twistAngle (2 * Real.pi) ε l) θ u).re <
      (spiral (twistAngle (2 * Real.pi) ε l) θ u).im := by
    rw [spiral_re, spiral_im, ← Real.cos_sub_two_pi, ← Real.sin_sub_two_pi]
    exact mul_lt_mul_of_pos_left (cos_lt_sin (by linarith) (by linarith)) (Real.exp_pos u)
  have him : 0 < (spiral (twistAngle (2 * Real.pi) ε l) θ u).im := by
    rw [spiral_im, ← Real.sin_sub_two_pi]
    exact mul_pos (Real.exp_pos u) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  exact ⟨hD, him, deriv_spiral_im_pos hε Real.two_pi_pos.le hD (Or.inr him)⟩

/-- The minimum of the twisted ray lies on the diagonal. -/
theorem turn_min (hε : 0 < ε) (hθ : Real.pi / 4 + 2 * ε ≤ θ) (hθ' : θ < 3 * Real.pi / 4) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ (l + θ - 5 * Real.pi / 4)).re =
        -(Real.exp (l + θ - 5 * Real.pi / 4) * (√2 / 2)) ∧
      (spiral (twistAngle (2 * Real.pi) ε l) θ (l + θ - 5 * Real.pi / 4)).im =
        -(Real.exp (l + θ - 5 * Real.pi / 4) * (√2 / 2)) := by
  have hpi := Real.pi_pos
  rw [spiral_re, spiral_im, twistAngle_of_mem hε (by linarith) (by linarith),
    show θ + (l - (l + θ - 5 * Real.pi / 4)) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨by ring, by ring⟩

/-- The maximum of the twisted ray lies on the diagonal. -/
theorem turn_max (hε : 0 < ε) (hθ : Real.pi / 4 + 2 * ε ≤ θ) (hθ' : θ < 3 * Real.pi / 4) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ (l + θ - 9 * Real.pi / 4)).re =
        Real.exp (l + θ - 9 * Real.pi / 4) * (√2 / 2) ∧
      (spiral (twistAngle (2 * Real.pi) ε l) θ (l + θ - 9 * Real.pi / 4)).im =
        Real.exp (l + θ - 9 * Real.pi / 4) * (√2 / 2) := by
  have hpi := Real.pi_pos
  rw [spiral_re, spiral_im, twistAngle_of_mem hε (by linarith) (by linarith),
    show θ + (l - (l + θ - 9 * Real.pi / 4)) = Real.pi / 4 + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, rfl⟩

/-- An injective function takes a value once or never. -/
theorem ncard_eq_of_injOn {h : ℝ → ℝ} {I : Set ℝ} (hh : InjOn h I) (y : ℝ)
    [Decidable (y ∈ h '' I)] : {u ∈ I | h u = y}.ncard = if y ∈ h '' I then 1 else 0 := by
  split_ifs with hy
  · obtain ⟨u, hu, rfl⟩ := hy
    rw [ncard_eq_one]
    exact ⟨u, eq_singleton_iff_unique_mem.2 ⟨⟨hu, rfl⟩, fun t ht => hh ht.1 hu ht.2⟩⟩
  · rw [show {u ∈ I | h u = y} = ∅ from eq_empty_of_forall_notMem fun u hu => hy ⟨u, hu.1, hu.2⟩,
      ncard_empty]

/-- The height is continuous along a twisted ray. -/
theorem continuous_spiral_im (Ψ ε l θ : ℝ) :
    Continuous fun u => (spiral (twistAngle Ψ ε l) θ u).im :=
  Complex.continuous_im.comp (contDiff_spiral (contDiff_twistAngle Ψ ε l) θ).continuous

section Counts

variable (hε : 0 < ε) (hθ : Real.pi / 4 + 2 * ε ≤ θ) (hθ' : θ < 3 * Real.pi / 4)
include hε hθ hθ'

/-- The heights beyond the minimum. -/
theorem turn_outer_image (l : ℝ) :
    InjOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im)
        (Ioi (l + θ - 5 * Real.pi / 4)) ∧
      (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) ''
          Ioi (l + θ - 5 * Real.pi / 4) =
        Ioi (-(Real.exp (l + θ - 5 * Real.pi / 4) * (√2 / 2))) := by
  have hc := continuous_spiral_im (2 * Real.pi) ε l θ
  have hmono : StrictMonoOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im)
      (Ici (l + θ - 5 * Real.pi / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun u hu =>
      (turn_outer hε hθ hθ' (by simpa using hu)).2
  refine ⟨hmono.injOn.mono Ioi_subset_Ici_self, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro - ⟨u, hu, rfl⟩
    have h := hmono self_mem_Ici (Ioi_subset_Ici_self hu) hu
    rwa [← (turn_min hε hθ hθ').2]
  · have hpi := Real.pi_pos
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hlim : Tendsto (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) atTop atTop := by
      refine (Real.tendsto_exp_atTop.atTop_mul_const hsin).congr' ?_
      filter_upwards [eventually_ge_atTop (l + ε)] with u hu
      rw [spiral_im, twistAngle_of_ge hε Real.two_pi_pos.le hu, add_zero]
    obtain ⟨U, hU, hU'⟩ := ((hlim.eventually_ge_atTop y).and
      (eventually_ge_atTop (l + θ - 5 * Real.pi / 4))).exists
    rw [mem_Ioi, ← (turn_min hε hθ hθ').2] at hy
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hU' hc.continuousOn ⟨hy.le, hU⟩
    exact ⟨u, lt_of_le_of_ne hu.1 fun h => by simp [h] at hy, rfl⟩

/-- The heights between the maximum and the minimum. -/
theorem turn_middle_image (l : ℝ) :
    InjOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im)
        (Ioo (l + θ - 9 * Real.pi / 4) (l + θ - 5 * Real.pi / 4)) ∧
      (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) ''
          Ioo (l + θ - 9 * Real.pi / 4) (l + θ - 5 * Real.pi / 4) =
        Ioo (-(Real.exp (l + θ - 5 * Real.pi / 4) * (√2 / 2)))
          (Real.exp (l + θ - 9 * Real.pi / 4) * (√2 / 2)) := by
  have hc := continuous_spiral_im (2 * Real.pi) ε l θ
  have hle : l + θ - 9 * Real.pi / 4 ≤ l + θ - 5 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hanti : StrictAntiOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im)
      (Icc (l + θ - 9 * Real.pi / 4) (l + θ - 5 * Real.pi / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact (turn_middle hε hθ hθ' hu.1 hu.2).2
  refine ⟨hanti.injOn.mono Ioo_subset_Icc_self, Subset.antisymm ?_ ?_⟩
  · rintro - ⟨u, hu, rfl⟩
    rw [← (turn_min hε hθ hθ').2, ← (turn_max hε hθ hθ').2]
    exact ⟨hanti (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hle) hu.2,
      hanti (left_mem_Icc.2 hle) (Ioo_subset_Icc_self hu) hu.1⟩
  · rw [← (turn_min hε hθ hθ').2, ← (turn_max hε hθ hθ').2]
    exact intermediate_value_Ioo' hle hc.continuousOn

/-- The heights before the maximum. -/
theorem turn_inner_image (l : ℝ) :
    InjOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im)
        (Iio (l + θ - 9 * Real.pi / 4)) ∧
      (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) ''
          Iio (l + θ - 9 * Real.pi / 4) =
        Ioo 0 (Real.exp (l + θ - 9 * Real.pi / 4) * (√2 / 2)) := by
  have hc := continuous_spiral_im (2 * Real.pi) ε l θ
  have hmono : StrictMonoOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im)
      (Iic (l + θ - 9 * Real.pi / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn fun u hu =>
      (turn_inner hε hθ hθ' (by simpa using hu)).2.2
  refine ⟨hmono.injOn.mono Iio_subset_Iic_self, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro - ⟨u, hu, rfl⟩
    have h := hmono (Iio_subset_Iic_self hu) self_mem_Iic hu
    rw [← (turn_max hε hθ hθ').2]
    exact ⟨(turn_inner hε hθ hθ' hu).2.1, h⟩
  · obtain ⟨U, hU, hU'⟩ := ((Real.tendsto_exp_atBot.eventually_lt_const hy.1).and
      (eventually_le_atBot (l + θ - 9 * Real.pi / 4))).exists
    have h1 : (spiral (twistAngle (2 * Real.pi) ε l) θ U).im ≤ y := by
      rw [spiral_im]
      exact (mul_le_of_le_one_right (Real.exp_pos U).le (Real.sin_le_one _)).trans hU.le
    have hy2 := hy.2
    rw [← (turn_max hε hθ hθ').2] at hy2
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hU' hc.continuousOn ⟨h1, hy2.le⟩
    exact ⟨u, lt_of_le_of_ne hu.2 fun h => by simp [h] at hy2, rfl⟩

/-- The points of the twisted ray to the left of the diagonal lie beyond the minimum or before the
maximum. -/
theorem turn_left_iff (l u : ℝ) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ u).re <
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).im ↔
      l + θ - 5 * Real.pi / 4 < u ∨ u < l + θ - 9 * Real.pi / 4 := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => (turn_outer hε hθ hθ' h).1)
    fun h => (turn_inner hε hθ hθ' h).1⟩
  by_contra! hu
  rcases hu.1.eq_or_lt with h1 | h1
  · rw [h1, (turn_min hε hθ hθ').1, (turn_min hε hθ hθ').2] at h
    exact h.false
  rcases hu.2.eq_or_lt with h2 | h2
  · rw [← h2, (turn_max hε hθ hθ').1, (turn_max hε hθ hθ').2] at h
    exact h.false
  · exact lt_asymm h (turn_middle hε hθ hθ' h2 h1).1

/-- The points of the twisted ray to the right of the diagonal lie between the maximum and the
minimum. -/
theorem turn_right_iff (l u : ℝ) :
    (spiral (twistAngle (2 * Real.pi) ε l) θ u).im <
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).re ↔
      l + θ - 9 * Real.pi / 4 < u ∧ u < l + θ - 5 * Real.pi / 4 := by
  refine ⟨fun h => ?_, fun h => (turn_middle hε hθ hθ' h.1 h.2).1⟩
  constructor <;> by_contra! hu
  · rcases hu.eq_or_lt with h1 | h1
    · rw [h1, (turn_max hε hθ hθ').1, (turn_max hε hθ hθ').2] at h
      exact h.false
    · exact lt_asymm h (turn_inner hε hθ hθ' h1).1
  · rcases hu.eq_or_lt with h1 | h1
    · rw [← h1, (turn_min hε hθ hθ').1, (turn_min hε hθ hθ').2] at h
      exact h.false
    · exact lt_asymm h (turn_outer hε hθ hθ' h1).1

/-- The twisted ray has finitely many points at every height. -/
theorem finite_turn_level (l y : ℝ) :
    {u | (spiral (twistAngle (2 * Real.pi) ε l) θ u).im = y}.Finite := by
  have hf : ∀ I : Set ℝ, InjOn (fun u => (spiral (twistAngle (2 * Real.pi) ε l) θ u).im) I →
      {u ∈ I | (spiral (twistAngle (2 * Real.pi) ε l) θ u).im = y}.Finite := fun I hI =>
    Set.Subsingleton.finite fun a ha b hb => hI ha.1 hb.1 (ha.2.trans hb.2.symm)
  refine ((((hf _ (turn_outer_image hε hθ hθ' l).1).union
    (hf _ (turn_middle_image hε hθ hθ' l).1)).union
    (hf _ (turn_inner_image hε hθ hθ' l).1)).union (toFinite
      {l + θ - 5 * Real.pi / 4, l + θ - 9 * Real.pi / 4})).subset fun u hu => ?_
  simp only [mem_union, mem_ofPred_eq, mem_Ioi, mem_Ioo, mem_Iio, mem_insert_iff,
    mem_singleton_iff] at hu ⊢
  rcases lt_trichotomy u (l + θ - 5 * Real.pi / 4) with h | h | h <;>
    rcases lt_trichotomy u (l + θ - 9 * Real.pi / 4) with h' | h' | h' <;> simp [*]

/-- **Points on the left.** The number of points of the twisted ray at the height `y` to the left
of the diagonal. -/
theorem ncard_turn_left (l y : ℝ) :
    {u | (spiral (twistAngle (2 * Real.pi) ε l) θ u).im = y ∧
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).re <
          (spiral (twistAngle (2 * Real.pi) ε l) θ u).im}.ncard =
      (if -(Real.exp (l + θ - 5 * Real.pi / 4) * (√2 / 2)) < y then 1 else 0) +
        if 0 < y ∧ y < Real.exp (l + θ - 9 * Real.pi / 4) * (√2 / 2) then 1 else 0 := by
  classical
  have h1 := (ncard_eq_of_injOn (turn_outer_image hε hθ hθ' l).1 y).trans
    (if_congr (Set.ext_iff.1 (turn_outer_image hε hθ hθ' l).2 y) rfl rfl)
  have h2 := (ncard_eq_of_injOn (turn_inner_image hε hθ hθ' l).1 y).trans
    (if_congr (Set.ext_iff.1 (turn_inner_image hε hθ hθ' l).2 y) rfl rfl)
  have hf : ∀ I : Set ℝ, {u ∈ I | (spiral (twistAngle (2 * Real.pi) ε l) θ u).im = y}.Finite :=
    fun I => (finite_turn_level hε hθ hθ' l y).subset fun u hu => hu.2
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1 h2)
  rw [← ncard_union_eq ?_ (hf _) (hf _)]
  · congr 1
    ext u
    simp only [mem_ofPred_eq, mem_union, turn_left_iff hε hθ hθ', mem_Ioi, mem_Iio]
    tauto
  · refine disjoint_left.2 fun u hu hu' => ?_
    have h3 : l + θ - 5 * Real.pi / 4 < u := hu.1
    have h4 : u < l + θ - 9 * Real.pi / 4 := hu'.1
    linarith [Real.pi_pos]

/-- **Points on the right.** The number of points of the twisted ray at the height `y` to the right
of the diagonal. -/
theorem ncard_turn_right (l y : ℝ) :
    {u | (spiral (twistAngle (2 * Real.pi) ε l) θ u).im = y ∧
        (spiral (twistAngle (2 * Real.pi) ε l) θ u).im <
          (spiral (twistAngle (2 * Real.pi) ε l) θ u).re}.ncard =
      if -(Real.exp (l + θ - 5 * Real.pi / 4) * (√2 / 2)) < y ∧
        y < Real.exp (l + θ - 9 * Real.pi / 4) * (√2 / 2) then 1 else 0 := by
  classical
  refine Eq.trans ?_ ((ncard_eq_of_injOn (turn_middle_image hε hθ hθ' l).1 y).trans
    (if_congr (Set.ext_iff.1 (turn_middle_image hε hθ hθ' l).2 y) rfl rfl))
  congr 1
  ext u
  simp only [mem_ofPred_eq, turn_right_iff hε hθ hθ', mem_Ioo]
  tauto

end Counts

end TurnHeights

/-! ### The picture of a full turn

The rays of a disc are twisted once around their vertex. Each of them gets a minimum below the
vertex and a maximum above it. The strands on the left of these points and of the vertex are
counted. -/

section TurnPicture

/-- The ray to the marked point number `j` of a disc with `n` marked points and vertex `p` after a
full twist about `p`, anticlockwise from outside to inside or, for `σ = -1`, clockwise. -/
def turnedRay (p : ℂ) (σ l : ℝ) (n j : ℕ) : ℝ → ℂ :=
  twistedRay p σ (2 * Real.pi) (Real.pi / (4 * (n + 1))) l (markAngle n j)

/-- Below the height `η` above the point `p` the set `S` consists of `p` and the twisted rays. -/
def IsTurned (p : ℂ) (σ l η : ℝ) (n : ℕ) (S : Set ℂ) : Prop :=
  ∀ w : ℂ, w.im < p.im + η → (w ∈ S ↔ w = p ∨ ∃ (j : Fin n) (u : ℝ), turnedRay p σ l n j u = w)

variable {p : ℂ} {σ l η : ℝ} {n : ℕ} {S : Set ℂ} {i j : Fin n} {u : ℝ}

/-- The distance from the vertex determines the parameter on a twisted ray. -/
theorem norm_twistedRay_sub (hσ : σ = 1 ∨ σ = -1) (p : ℂ) (Ψ ε l θ u : ℝ) :
    ‖twistedRay p σ Ψ ε l θ u - p‖ = Real.exp u := by
  have h1 : ‖stretch σ (spiral (twistAngle Ψ ε l) θ u)‖ = ‖spiral (twistAngle Ψ ε l) θ u‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    rcases hσ with rfl | rfl <;> simp
  rw [twistedRay, add_sub_cancel_left, h1, spiral, Complex.norm_exp]
  simp

/-- Different rays stay disjoint after a twist. -/
theorem eq_of_twistedRay_eq (hσ : σ = 1 ∨ σ = -1) {Ψ ε θ θ' : ℝ} (hθ : |θ - θ'| < 2 * Real.pi)
    (h : twistedRay p σ Ψ ε l θ u = twistedRay p σ Ψ ε l θ' u) : θ = θ' := by
  have h1 : spiral (twistAngle Ψ ε l) θ u = spiral (twistAngle Ψ ε l) θ' u := by
    have h2 := add_left_cancel h
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    rw [stretch_re, stretch_re] at hre
    rw [stretch_im, stretch_im] at him
    refine Complex.ext (mul_left_cancel₀ ?_ hre) him
    rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h3 := congrArg Complex.im hk
  simp at h3
  have h4 : θ - θ' = k * (2 * Real.pi) := by linarith
  have hpi := Real.two_pi_pos
  rw [h4, abs_mul, abs_of_pos hpi] at hθ
  have h5 : |(k : ℝ)| < 1 := by
    by_contra! h6
    nlinarith
  have h6 : k = 0 := by
    rw [← Int.abs_lt_one_iff]
    exact_mod_cast h5
  rw [h6, Int.cast_zero, zero_mul] at h4
  linarith

/-- Different rays of a disc stay disjoint after the twist. -/
theorem eq_of_turnedRay_eq (hσ : σ = 1 ∨ σ = -1)
    (h : turnedRay p σ l n i u = turnedRay p σ l n j u) : i = j := by
  have hi := markAngle_mem i.2
  have hj := markAngle_mem j.2
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have h1 := eq_of_twistedRay_eq hσ (by rw [abs_lt]; constructor <;> linarith) h
  rcases lt_trichotomy (i : ℕ) j with h2 | h2 | h2
  · exact absurd h1 (markAngle_lt h2).ne'
  · exact Fin.ext h2
  · exact absurd h1 (markAngle_lt h2).ne

/-- The twisted rays parametrise the set near their points. -/
theorem IsTurned.map_nhds (h : IsTurned p σ l η n S) (hσ : σ = 1 ∨ σ = -1)
    (hu : (turnedRay p σ l n j u).im < p.im + η) :
    map (turnedRay p σ l n j) (𝓝 u) = 𝓝[S] (turnedRay p σ l n j u) := by
  have hnorm : ∀ (j : Fin n) u, ‖turnedRay p σ l n j u - p‖ = Real.exp u := fun j u =>
    norm_twistedRay_sub hσ _ _ _ _ _ _
  have hne : turnedRay p σ l n j u ≠ p := fun h0 => by
    have h1 := hnorm j u
    rw [h0, sub_self, norm_zero] at h1
    exact (Real.exp_pos u).ne h1
  refine map_nhds_eq_of_family (J := Fin n) (γ := fun j => turnedRay p σ l n j)
    (r := fun w => Real.log ‖w - p‖) (fun j => (contDiff_twistedRay _ _ _ _ _ _).continuous)
    (fun j u => by rw [hnorm, Real.log_exp]) ?_ (fun i hi => eq_of_turnedRay_eq hσ hi) ?_
  · exact (continuous_id.sub continuous_const).norm.continuousAt.log
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  · filter_upwards [isOpen_ne.mem_nhds hne,
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hu] with w hw hw'
    rw [h w hw']
    exact or_iff_right hw

/-- The height, above the vertex, of the minimum of a twisted ray. -/
def turnLow (l : ℝ) (n j : ℕ) : ℝ :=
  -(Real.exp (l + markAngle n j - 5 * Real.pi / 4) * (√2 / 2))

/-- The height, above the vertex, of the maximum of a twisted ray. -/
def turnHigh (l : ℝ) (n j : ℕ) : ℝ :=
  Real.exp (l + markAngle n j - 9 * Real.pi / 4) * (√2 / 2)

/-- The minimum of a twisted ray lies below the vertex. -/
theorem turnLow_neg (l : ℝ) (n j : ℕ) : turnLow l n j < 0 :=
  neg_neg_of_pos (by positivity)

/-- The maximum of a twisted ray lies above the vertex. -/
theorem turnHigh_pos (l : ℝ) (n j : ℕ) : 0 < turnHigh l n j := by
  rw [turnHigh]
  positivity

/-- The minima lie higher from left to right. -/
theorem turnLow_lt_iff {i j : ℕ} : turnLow l n i < turnLow l n j ↔ i < j := by
  have key : ∀ {i j : ℕ}, i < j → turnLow l n i < turnLow l n j := fun h => by
    have h1 := markAngle_lt (n := n) h
    rw [turnLow, turnLow, neg_lt_neg_iff]
    gcongr
  refine ⟨fun h => ?_, key⟩
  by_contra! h1
  rcases h1.eq_or_lt with rfl | h1
  · exact h.false
  · exact lt_asymm h (key h1)

/-- The maxima lie lower from left to right. -/
theorem turnHigh_lt_iff {i j : ℕ} : turnHigh l n i < turnHigh l n j ↔ j < i := by
  have key : ∀ {i j : ℕ}, i < j → turnHigh l n j < turnHigh l n i := fun h => by
    have h1 := markAngle_lt (n := n) h
    rw [turnHigh, turnHigh]
    gcongr
  refine ⟨fun h => ?_, key⟩
  by_contra! h1
  rcases h1.eq_or_lt with rfl | h1
  · exact h.false
  · exact lt_asymm h (key h1)

/-- The strands to the left of a point on the diagonal through the vertex are counted ray by
ray. -/
theorem IsTurned.leftCount_eq (h : IsTurned p σ l η n S) (hσ : σ = 1 ∨ σ = -1) {z : ℂ} {y : ℝ}
    (hre : z.re = p.re + σ * y) (him : z.im = p.im + y) (hy : y < η) :
    leftCount S z = ∑ j : Fin n, if σ = 1 then
      (if turnLow l n j < y then 1 else 0) + (if 0 < y ∧ y < turnHigh l n j then 1 else 0)
      else if turnLow l n j < y ∧ y < turnHigh l n j then 1 else 0 := by
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have hset : ∀ j : Fin n, {u | (turnedRay p σ l n j u).im = z.im ∧
      (turnedRay p σ l n j u).re < z.re} =
      {u | (spiral (twistAngle (2 * Real.pi) (Real.pi / (4 * (n + 1))) l)
          (markAngle n j) u).im = y ∧
        σ * (spiral (twistAngle (2 * Real.pi) (Real.pi / (4 * (n + 1))) l) (markAngle n j) u).re <
          σ * (spiral (twistAngle (2 * Real.pi) (Real.pi / (4 * (n + 1))) l)
            (markAngle n j) u).im} := fun j => by
    ext u
    simp only [mem_ofPred_eq, turnedRay, twistedRay, Complex.add_im, Complex.add_re, stretch_im,
      stretch_re, him, hre, add_right_inj, add_lt_add_iff_left]
    exact and_congr_right fun h => by rw [h]
  have hnorm : ∀ (j : Fin n) u, ‖turnedRay p σ l n j u - p‖ = Real.exp u := fun j u =>
    norm_twistedRay_sub hσ _ _ _ _ _ _
  rw [leftCount_eq_sum (J := Fin n) (γ := fun j => turnedRay p σ l n j)
    (r := fun w => Real.log ‖w - p‖) (fun j u => by rw [hnorm, Real.log_exp])
    (fun i j u hi => eq_of_turnedRay_eq hσ hi) (fun w hw hw' => ?_) (fun j => ?_)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj := markAngle_mem j.2
    rw [hset]
    rcases hσ with rfl | rfl
    · rw [if_pos rfl]
      simp only [one_mul]
      exact ncard_turn_left h0 hj.1 hj.2 l y
    · rw [if_neg (by norm_num)]
      simp only [neg_mul, one_mul, neg_lt_neg_iff]
      exact ncard_turn_right h0 hj.1 hj.2 l y
  · rw [h w (by rw [hw, him]; linarith)]
    refine or_iff_right fun hwp => ?_
    rw [hwp] at hw hw'
    have hy0 : y = 0 := by linarith
    rw [hre, hy0, mul_zero, add_zero] at hw'
    exact hw'.false
  · have hj := markAngle_mem j.2
    rw [hset]
    exact (finite_turn_level h0 hj.1 hj.2 l y).subset fun u hu => hu.1

/-- The minimum of a twisted ray. -/
def turnMin (p : ℂ) (σ l : ℝ) (n j : ℕ) : ℂ :=
  turnedRay p σ l n j (l + markAngle n j - 5 * Real.pi / 4)

/-- The maximum of a twisted ray. -/
def turnMax (p : ℂ) (σ l : ℝ) (n j : ℕ) : ℂ :=
  turnedRay p σ l n j (l + markAngle n j - 9 * Real.pi / 4)

/-- The minimum of a twisted ray lies on a diagonal through the vertex. -/
theorem turnMin_eq (p : ℂ) (σ l : ℝ) (j : Fin n) :
    (turnMin p σ l n j).re = p.re + σ * turnLow l n j ∧
      (turnMin p σ l n j).im = p.im + turnLow l n j := by
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have h := turn_min (l := l) h0 (markAngle_mem j.2).1 (markAngle_mem j.2).2
  rw [turnMin, turnedRay, twistedRay, Complex.add_re, Complex.add_im, stretch_re, stretch_im, h.1,
    h.2]
  exact ⟨rfl, rfl⟩

/-- The maximum of a twisted ray lies on a diagonal through the vertex. -/
theorem turnMax_eq (p : ℂ) (σ l : ℝ) (j : Fin n) :
    (turnMax p σ l n j).re = p.re + σ * turnHigh l n j ∧
      (turnMax p σ l n j).im = p.im + turnHigh l n j := by
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have h := turn_max (l := l) h0 (markAngle_mem j.2).1 (markAngle_mem j.2).2
  rw [turnMax, turnedRay, twistedRay, Complex.add_re, Complex.add_im, stretch_re, stretch_im, h.1,
    h.2]
  exact ⟨rfl, rfl⟩

namespace IsTurned

variable (h : IsTurned p σ l η n S) (hσ : σ = 1 ∨ σ = -1)
include h hσ

/-- On the left of the minimum number `i` there are `i` strands. -/
theorem leftCount_min (hη : 0 < η) (i : Fin n) : leftCount S (turnMin p σ l n i) = i := by
  have hi := turnMin_eq p σ l i
  rw [h.leftCount_eq hσ hi.1 hi.2 ((turnLow_neg l n i).trans hη)]
  have h1 : ∀ j : Fin n, (if σ = 1 then (if turnLow l n j < turnLow l n i then 1 else 0) +
      (if 0 < turnLow l n i ∧ turnLow l n i < turnHigh l n j then 1 else 0)
      else if turnLow l n j < turnLow l n i ∧ turnLow l n i < turnHigh l n j then 1 else 0) =
      if j ∈ Finset.Iio i then 1 else 0 := fun j => by
    have h2 := turnLow_neg l n i
    have h3 := h2.trans (turnHigh_pos l n j)
    simp only [turnLow_lt_iff, h3, h2.not_gt, and_true, if_false, add_zero, ite_self,
      Finset.mem_Iio, Fin.lt_def]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_mem]
  simp

/-- On the left of the vertex there are as many strands as rays. -/
theorem leftCount_vertex (hη : 0 < η) : leftCount S p = n := by
  rw [h.leftCount_eq hσ (y := 0) (by simp) (by simp) hη]
  have h1 : ∀ j : Fin n, (if σ = 1 then (if turnLow l n j < 0 then 1 else 0) +
      (if (0 : ℝ) < 0 ∧ 0 < turnHigh l n j then 1 else 0)
      else if turnLow l n j < 0 ∧ 0 < turnHigh l n j then 1 else 0) = 1 := fun j => by
    simp [turnLow_neg, turnHigh_pos]
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  simp

/-- On the left of the maximum number `i` there are `i` strands and, if the twist is anticlockwise,
the strands which come up from the minima. -/
theorem leftCount_max (i : Fin n) (hη : turnHigh l n i < η) :
    leftCount S (turnMax p σ l n i) = (if σ = 1 then n else 0) + i := by
  have hi := turnMax_eq p σ l i
  rw [h.leftCount_eq hσ hi.1 hi.2 hη]
  have h1 : ∀ j : Fin n, (if σ = 1 then (if turnLow l n j < turnHigh l n i then 1 else 0) +
      (if 0 < turnHigh l n i ∧ turnHigh l n i < turnHigh l n j then 1 else 0)
      else if turnLow l n j < turnHigh l n i ∧ turnHigh l n i < turnHigh l n j then 1 else 0) =
      (if σ = 1 then 1 else 0) + if j ∈ Finset.Iio i then 1 else 0 := fun j => by
    have h2 := turnHigh_pos l n i
    have h3 := (turnLow_neg l n j).trans h2
    simp only [turnHigh_lt_iff, h3, h2, true_and, if_true, Finset.mem_Iio, Fin.lt_def]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_mem]
  split_ifs <;> simp

/-- The minima of the twisted rays are nondegenerate minima of the set. -/
theorem isMinAt (hη : 0 < η) (i : Fin n) :
    turnMin p σ l n i ∈ S ∧ IsMinAt S (turnMin p σ l n i) := by
  have hi := turnMin_eq p σ l i
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have ha := markAngle_mem i.2
  have h1 : (turnMin p σ l n i).im < p.im + η := by linarith [turnLow_neg l n i]
  have h2 := turn_min (l := l) h0 ha.1 ha.2
  refine ⟨(h _ h1).2 (Or.inr ⟨i, _, rfl⟩), isMinAt_twistedRay h0 Real.two_pi_pos.le ?_ ?_ ?_
    (h.map_nhds hσ h1) (h2.1.trans h2.2.symm) (h2.2.trans_lt (turnLow_neg l n i))⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · linarith [ha.1, Real.pi_pos]
  · linarith [ha.2, ha.1, Real.pi_pos]

/-- The maxima of the twisted rays are nondegenerate maxima of the set. -/
theorem isMaxAt (i : Fin n) (hη : turnHigh l n i < η) :
    turnMax p σ l n i ∈ S ∧ IsMaxAt S (turnMax p σ l n i) := by
  have hi := turnMax_eq p σ l i
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have ha := markAngle_mem i.2
  have h1 : (turnMax p σ l n i).im < p.im + η := by linarith
  have h2 := turn_max (l := l) h0 ha.1 ha.2
  refine ⟨(h _ h1).2 (Or.inr ⟨i, _, rfl⟩), isMaxAt_twistedRay h0 Real.two_pi_pos.le ?_ ?_ ?_
    (h.map_nhds hσ h1) (h2.1.trans h2.2.symm) (h2.2.symm ▸ turnHigh_pos l n i)⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · linarith [ha.1, ha.2, Real.pi_pos]
  · linarith [ha.2, ha.1, Real.pi_pos]

/-- All other points of the twisted rays are regular. -/
theorem isRegularAt {w : ℂ} (hw : w.im < p.im + η) (hwS : w ∈ S) :
    w = p ∨ (∃ i : Fin n, w = turnMin p σ l n i ∨ w = turnMax p σ l n i) ∨ IsRegularAt S w := by
  rcases (h w hw).1 hwS with rfl | ⟨j, u, rfl⟩
  · exact Or.inl rfl
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  have ha := markAngle_mem j.2
  refine Or.inr ?_
  have hreg := isRegularAt_twistedRay (h.map_nhds hσ hw)
  rcases lt_trichotomy u (l + markAngle n j - 5 * Real.pi / 4) with h1 | rfl | h1
  · rcases lt_trichotomy u (l + markAngle n j - 9 * Real.pi / 4) with h2 | rfl | h2
    · exact Or.inr (hreg (turn_inner h0 ha.1 ha.2 h2).2.2.ne')
    · exact Or.inl ⟨j, Or.inr rfl⟩
    · exact Or.inr (hreg (turn_middle h0 ha.1 ha.2 h2 h1).2.ne)
  · exact Or.inl ⟨j, Or.inl rfl⟩
  · exact Or.inr (hreg (turn_outer h0 ha.1 ha.2 h1).2.ne')

end IsTurned

end TurnPicture

/-! ### A drawing of a single disc

A drawing of a single disc without strands below it consists, up to a small height above the
vertex, of the rays to the marked points. -/

section SingleDisc

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {B : Set ℝ} {S : Set ℂ} {i : ι}

/-- A regular point is not a lowest point. -/
theorem IsRegularAt.exists_im_lt {z : ℂ} (h : IsRegularAt S z) (hz : z ∈ S) :
    ∃ w ∈ S, w.im < z.im := by
  obtain ⟨g, hg, h⟩ := h
  have hc : Tendsto (fun y : ℝ => (⟨g y, y⟩ : ℂ)) (𝓝 z.im) (𝓝 z) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (hg.continuous.prodMk continuous_id)).tendsto' _ _
        (Complex.ext (h.self_of_nhds.1 hz).symm rfl)
  obtain ⟨y, hy, hy'⟩ := ((hc.eventually h).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Iio z.im))).exists
  exact ⟨_, hy.2 rfl, hy'⟩

/-- The part of a drawing below a given height is compact if there is no strand at the bottom. -/
theorem IsDrawing.isCompact_below {w : List (Slice ι)} (h : IsDrawing X v s t r ∅ w B S) (a : ℝ) :
    IsCompact {z ∈ S | z.im ≤ a} := by
  refine ((isCompact_Icc (a := -r) (b := r)).reProdIm
    (isCompact_Icc (a := s) (b := a))).of_isClosed_subset
    (h.isClosed.inter (isClosed_le Complex.continuous_im continuous_const)) fun z hz => ?_
  have h1 := abs_lt.1 (h.abs_re_lt z hz.1)
  refine ⟨⟨h1.1.le, h1.2.le⟩, ?_, hz.2⟩
  by_contra! h2
  exact (h.below z h2.le).1 hz.1

/-- The vertex of a single disc without strands below it is the lowest point, and all other points
are regular. -/
theorem IsDrawing.single (h : IsDrawing X v s t r ∅ [Slice.disc 0 i] B S) :
    v i ∈ S ∧ IsVertexAt (2 * (X i).2) S (v i) ∧ (∀ z ∈ S, z = v i ∨ IsRegularAt S z) ∧
      ∀ z ∈ S, z.im ≤ (v i).im → z = v i := by
  obtain ⟨e, -, he, hreg⟩ := h.events
  obtain ⟨z, rfl⟩ : ∃ z, e = [z] := List.length_eq_one_iff.1 he.length_eq.symm
  obtain ⟨hz, -, hzi, hv⟩ := (List.forall₂_cons.1 he).1
  change v i = z at hzi
  subst hzi
  have hreg' : ∀ z ∈ S, z = v i ∨ IsRegularAt S z := fun z hz => by
    simpa using hreg z hz
  refine ⟨hz, hv, hreg', fun z₁ hz₁ him => ?_⟩
  have hmin : ∀ a, ∀ z₀ ∈ {z ∈ S | z.im ≤ a}, (∀ w ∈ {z ∈ S | z.im ≤ a}, z₀.im ≤ w.im) →
      z₀ = v i := fun a z₀ h₀ h₀' => (hreg' z₀ h₀.1).resolve_right fun h => by
    obtain ⟨w, hw, hlt⟩ := h.exists_im_lt h₀.1
    exact (h₀' w ⟨hw, hlt.le.trans h₀.2⟩).not_gt hlt
  obtain ⟨z₀, h₀, h₀'⟩ := (h.isCompact_below z₁.im).exists_isMinOn ⟨z₁, hz₁, le_rfl⟩
    Complex.continuous_im.continuousOn
  have h1 := hmin _ z₀ h₀ h₀'
  refine hmin z₁.im z₁ ⟨hz₁, le_rfl⟩ fun w hw => ?_
  exact (h1 ▸ him).trans (h₀' hw)

/-- **A single disc.** Up to a small height above the vertex, a drawing of a single disc consists
of the rays to its marked points. -/
theorem IsDrawing.exists_eq_cone (h : IsDrawing X v s t r ∅ [Slice.disc 0 i] B S) :
    ∃ η > 0, ∀ z : ℂ, z.im < (v i).im + η → (z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)) := by
  obtain ⟨hz, hv, -, hlow⟩ := h.single
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hv
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ z ∈ S, z.im < (v i).im + η → dist z (v i) < δ := by
    rcases ({z ∈ S | z.im ≤ (v i).im + 1} \ Metric.ball (v i) δ).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun z hz hz' => ?_⟩
      by_contra hd
      exact eq_empty_iff_forall_notMem.1 h0 z ⟨⟨hz, hz'.le⟩, hd⟩
    · obtain ⟨z₀, h₀, h₀'⟩ := ((h.isCompact_below _).diff Metric.isOpen_ball).exists_isMinOn h0
        Complex.continuous_im.continuousOn
      have h1 : (v i).im < z₀.im := by
        by_contra! h2
        exact h₀.2 (by rw [hlow z₀ h₀.1.1 h2]; exact Metric.mem_ball_self hδ)
      refine ⟨min 1 (z₀.im - (v i).im), lt_min one_pos (sub_pos.2 h1), fun z hz hz' => ?_⟩
      by_contra hd
      have h2 := min_le_left 1 (z₀.im - (v i).im)
      have h3 := min_le_right 1 (z₀.im - (v i).im)
      have h4 : z₀.im ≤ z.im := h₀' ⟨⟨hz, by linarith⟩, hd⟩
      linarith
  refine ⟨min η (δ / 2), by positivity, fun z hz => ⟨fun hzS => ?_, fun hc => ?_⟩⟩
  · exact (hball (hη' z hzS (hz.trans_le (by gcongr; exact min_le_left _ _)))).1 hzS
  · refine (hball ?_).2 hc
    have h1 := abs_re_le_im_of_mem_cone hc
    have h2 := Complex.norm_le_abs_re_add_abs_im (z - v i)
    rw [abs_of_nonneg ((abs_nonneg _).trans h1)] at h2
    have h3 := min_le_right η (δ / 2)
    rw [Complex.sub_im] at h1 h2
    rw [dist_eq_norm]
    linarith

end SingleDisc

end FurtherNotions.PlanarIsotopy
