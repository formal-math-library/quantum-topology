/-
The stadium around two coplanar circles in the coordinates of the band between them, and its
direction along the circles.
-/
import Canon.Lemmas.Kirby.CircleBandSum
import Canon.Lemmas.Knot.SingularCurves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Path

/-!
# The two arcs of the stadium in the band

The stadium `Kirby.CircleBand.curve` around the two circles of the link `Knot.unlink 2` crosses the
band `Kirby.CircleBand.band (π / 3)` between the circles in two arcs.

* `Kirby.CircleBand.lowerArc`, `Kirby.CircleBand.upperArc`: the two arcs in the coordinates of the
  band; `Kirby.CircleBand.preimage_band_range_curve`: these are all points of the stadium in the
  band.
* `Kirby.CircleBand.exists_mfderiv_unlink_eq`: the circles run along the two edges of a band in
  opposite directions.
* `Kirby.CircleBand.exists_deriv_curve_eq`: the stadium runs against both circles.
-/

open scoped Manifold ContDiff
open Real Set

namespace Kirby.CircleBand

/-! ### The two circles -/

/-- The first circle of the trivial link of two circles. -/
theorem unlink_two_zero (t : ℝ) : Knot.unlink 2 0 t = Knot.xyCircle 0 t := by
  rw [Knot.xyCircle, zero_add]
  exact unlink_zero_apply t

/-- The second circle of the trivial link of two circles. -/
theorem unlink_two_one (t : ℝ) : Knot.unlink 2 1 t = Knot.xyCircle 3 t :=
  unlink_one_apply t

/-- The points of the trivial link of two circles. -/
theorem carrier_unlink_two :
    (Knot.unlink 2).carrier = range (Knot.xyCircle 0) ∪ range (Knot.xyCircle 3) := by
  ext x
  rw [Knot.Link.mem_carrier, Fin.exists_fin_two]
  simp only [unlink_two_zero, unlink_two_one, mem_union, mem_range]

/-! ### The direction of the circles along a band -/

/-- The derivative of a band in the direction of its second coordinate. -/
theorem mfderiv_band (a : ℝ) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (band a) p ((0, 1) : ℝ × ℝ) =
      (2 * a) • (!₂[(2 * p.1 - 1) * sin (a * (2 * p.2 - 1)), cos (a * (2 * p.2 - 1)), 0] :
        EuclideanSpace ℝ (Fin 3)) := by
  have hb : HasFDerivAt (band a) (fderiv ℝ (band a) p) (p.1, p.2) :=
    ((contDiff_band a).differentiable (by simp) p).hasFDerivAt
  have h1 : HasDerivAt (fun t => band a (p.1, t)) (fderiv ℝ (band a) p (0, 1)) p.2 :=
    hb.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hφ : HasDerivAt (fun t : ℝ => a * (2 * t - 1)) (2 * a) p.2 := by
    have := (((hasDerivAt_id p.2).const_mul 2).sub_const 1).const_mul a
    simpa [mul_comm] using this
  have h2 : HasDerivAt (fun t => band a (p.1, t)) ((2 * a) •
      (!₂[(2 * p.1 - 1) * sin (a * (2 * p.2 - 1)), cos (a * (2 * p.2 - 1)), 0] :
        EuclideanSpace ℝ (Fin 3))) p.2 := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · have h3 := (hφ.cos.add ((((hφ.cos).const_mul 2).const_sub 3).const_mul p.1))
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      · change _ = 2 * a * ((2 * p.1 - 1) * sin (a * (2 * p.2 - 1)))
        ring
      · exact band_apply_zero a (p.1, t)
    · refine (hφ.sin.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => band_apply_one a (p.1, t))
      change _ = 2 * a * cos (a * (2 * p.2 - 1))
      ring
    · refine (hasDerivAt_const p.2 (0 : ℝ)).congr_deriv ?_
      change _ = 2 * a * 0
      ring
  have e : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (band a) p = fderiv ℝ (band a) p :=
    mfderiv_eq_fderiv
  rw [← h1.unique h2]
  exact congrArg (fun f : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f (0, 1)) e

/-- The first circle runs along its edge of a band in the direction of the second coordinate of the
band, and the second circle runs along its edge in the opposite direction. -/
theorem exists_mfderiv_unlink_eq {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) {k : Fin 2} {u : ℝ} (hu : Knot.unlink 2 k u = band a p) :
    ∃ r : ℝ, (p.1 = 0 → 0 < r) ∧ (p.1 = 1 → r < 0) ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Knot.unlink 2 k) u (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (band a) p ((0, 1) : ℝ × ℝ) := by
  rw [Knot.mfderiv_apply_one_eq_deriv, mfderiv_band]
  have hx : Knot.unlink 2 k u 0 = band a p 0 := by rw [hu]
  have hy : Knot.unlink 2 k u 1 = band a p 1 := by rw [hu]
  rw [band_apply_zero] at hx
  rw [band_apply_one] at hy
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have hp0 : p.1 = 0 := (band_mem_range_xyCircle_zero_iff ha ha' hp).1
      ⟨u, by rw [← hu, unlink_two_zero]⟩
    have hd : Knot.unlink 2 0 = Knot.xyCircle 0 := funext unlink_two_zero
    rw [hd, Knot.xyCircle_apply_zero, hp0] at hx
    rw [hd, Knot.xyCircle_apply_one] at hy
    have key : deriv (Knot.xyCircle 0) u = (2 * a)⁻¹ • (2 * a) •
        (!₂[(2 * p.1 - 1) * sin (a * (2 * p.2 - 1)), cos (a * (2 * p.2 - 1)), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [(Knot.hasDerivAt_xyCircle 0 u).deriv, inv_smul_smul₀ (by positivity), hp0, ← hy,
        show cos (a * (2 * p.2 - 1)) = cos u by linarith]
      congr 2
      ring
    rw [hd]
    exact ⟨(2 * a)⁻¹, fun _ => by positivity, fun h => by linarith, key⟩
  · have hp1 : p.1 = 1 := (band_mem_range_xyCircle_three_iff ha ha' hp).1
      ⟨u, by rw [← hu, unlink_two_one]⟩
    have hd : Knot.unlink 2 1 = Knot.xyCircle 3 := funext unlink_two_one
    rw [hd, Knot.xyCircle_apply_zero, hp1] at hx
    rw [hd, Knot.xyCircle_apply_one] at hy
    have key : deriv (Knot.xyCircle 3) u = -(2 * a)⁻¹ • (2 * a) •
        (!₂[(2 * p.1 - 1) * sin (a * (2 * p.2 - 1)), cos (a * (2 * p.2 - 1)), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [(Knot.hasDerivAt_xyCircle 3 u).deriv, neg_smul, inv_smul_smul₀ (by positivity), hp1,
        ← hy, show cos (a * (2 * p.2 - 1)) = -cos u by linarith]
      ext i
      fin_cases i
      · change -sin u = -((2 * 1 - 1) * sin u)
        ring
      · change cos u = -(-cos u)
        ring
      · exact neg_zero.symm
    rw [hd]
    exact ⟨-(2 * a)⁻¹, fun h => by linarith, fun _ => neg_lt_zero.2 (by positivity), key⟩

/-! ### The direction of the stadium along the circles -/

/-- The step function is constant to first order where it takes the value `0` or `1`. -/
theorem hasDerivAt_step {x : ℝ} (h : x ≤ -3 / 5 ∨ 3 / 5 ≤ x) : HasDerivAt step 0 x := by
  have hd : HasDerivAt step (deriv step x) x :=
    (contDiff_step.differentiable (by simp) x).hasDerivAt
  have h0 : deriv step x = 0 := by
    rcases h with h | h
    · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [step_of_le h]
      exact step_nonneg y
    · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [step_of_ge h]
      exact step_le_one y
  rwa [h0] at hd

/-- The velocity of the stadium on the two circles. -/
theorem hasDerivAt_curve {θ : ℝ} (h : cos θ ≤ -3 / 5 ∨ 3 / 5 ≤ cos θ) :
    HasDerivAt curve ((5 * π / 6 * cos θ) •
      (!₂[(1 - 2 * step (cos θ)) * sin (5 * π / 6 * sin θ), -cos (5 * π / 6 * sin θ), 0] :
        EuclideanSpace ℝ (Fin 3))) θ := by
  have hβ : HasDerivAt (fun θ : ℝ => 5 * π / 6 * sin θ) (5 * π / 6 * cos θ) θ :=
    (hasDerivAt_sin θ).const_mul _
  have hs : HasDerivAt (fun θ : ℝ => step (cos θ)) 0 θ :=
    ((hasDerivAt_step h).comp θ (hasDerivAt_cos θ)).congr_deriv (zero_mul _)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine ((hβ.cos.neg.add (hs.mul ((hβ.cos.const_mul 2).const_add 3))).congr_deriv ?_)
    change _ = 5 * π / 6 * cos θ * ((1 - 2 * step (cos θ)) * sin (5 * π / 6 * sin θ))
    ring
  · refine hβ.sin.neg.congr_deriv ?_
    change _ = 5 * π / 6 * cos θ * -cos (5 * π / 6 * sin θ)
    ring
  · refine (hasDerivAt_const θ (0 : ℝ)).congr_deriv ?_
    change _ = 5 * π / 6 * cos θ * 0
    ring

/-- The stadium runs along the two circles, where it meets them, against their directions. -/
theorem exists_deriv_curve_eq {θ v : ℝ} {l : Fin 2} (h : curve θ = Knot.unlink 2 l v) :
    ∃ r : ℝ, r < 0 ∧ deriv curve θ = r • deriv (Knot.unlink 2 l) v := by
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · have hl : Knot.unlink 2 0 = Knot.xyCircle 0 := funext unlink_two_zero
    rw [hl] at h ⊢
    have hc := (curve_mem_range_xyCircle_zero_iff θ).1 ⟨v, h.symm⟩
    have hx : -cos (5 * π / 6 * sin θ) + step (cos θ) * (3 + 2 * cos (5 * π / 6 * sin θ)) =
        0 + cos v := congrFun (congrArg WithLp.ofLp h) 0
    have hy : -sin (5 * π / 6 * sin θ) = sin v := congrFun (congrArg WithLp.ofLp h) 1
    refine ⟨5 * π / 6 * cos θ, by nlinarith [pi_pos], ?_⟩
    rw [(hasDerivAt_curve (Or.inl hc)).deriv, (Knot.hasDerivAt_xyCircle 0 v).deriv, step_of_le hc,
      ← hy]
    rw [step_of_le hc] at hx
    congr 4 <;> linarith
  · have hl : Knot.unlink 2 1 = Knot.xyCircle 3 := funext unlink_two_one
    rw [hl] at h ⊢
    have hc := (curve_mem_range_xyCircle_three_iff θ).1 ⟨v, h.symm⟩
    have hx : -cos (5 * π / 6 * sin θ) + step (cos θ) * (3 + 2 * cos (5 * π / 6 * sin θ)) =
        3 + cos v := congrFun (congrArg WithLp.ofLp h) 0
    have hy : -sin (5 * π / 6 * sin θ) = sin v := congrFun (congrArg WithLp.ofLp h) 1
    refine ⟨-(5 * π / 6 * cos θ), by nlinarith [pi_pos], ?_⟩
    rw [(hasDerivAt_curve (Or.inr hc)).deriv, (Knot.hasDerivAt_xyCircle 3 v).deriv, step_of_ge hc,
      ← hy, neg_smul, ← smul_neg]
    rw [step_of_ge hc] at hx
    congr 1
    ext i
    fin_cases i
    · change (1 - 2 * 1) * sin (5 * π / 6 * sin θ) = - - -sin (5 * π / 6 * sin θ)
      ring
    · change -cos (5 * π / 6 * sin θ) = -cos v
      linarith
    · exact neg_zero.symm

/-! ### The points of the stadium in the band and outside of it -/

/-- Outside the band the stadium has the same points as the two circles. -/
theorem range_curve_diff_band :
    range curve \ band (π / 3) '' Icc 0 1 = (Knot.unlink 2).carrier \ band (π / 3) '' Icc 0 1 := by
  rw [carrier_unlink_two]
  ext x
  refine and_congr_left fun hx => ⟨fun h => ?_, fun h => ?_⟩
  · rcases range_curve_subset h with (h | h) | h
    exacts [Or.inl h, (hx h).elim, Or.inr h]
  · rcases h with h | h
    · refine range_xyCircle_zero_diff_subset ⟨h, fun ⟨p, hp, e⟩ => hx ⟨p, ?_, e⟩⟩
      exact ⟨⟨hp.1.ge, hp.2.1.le⟩, ⟨hp.1.trans_le zero_le_one, hp.2.2.le⟩⟩
    · refine range_xyCircle_three_diff_subset ⟨h, fun ⟨p, hp, e⟩ => hx ⟨p, ?_, e⟩⟩
      exact ⟨⟨zero_le_one.trans hp.1.ge, hp.2.1.le⟩, ⟨hp.1.le, hp.2.2.le⟩⟩

/-- The height of the stadium at the corners of the band. -/
private theorem sqrt_corner {x : ℝ} (h : x = -3 / 5 ∨ x = 3 / 5) : √(1 - x ^ 2) = 4 / 5 := by
  rw [show 1 - x ^ 2 = (4 / 5) ^ 2 by rcases h with rfl | rfl <;> norm_num,
    sqrt_sq (by norm_num)]

/-- The points of the stadium in the band, in the coordinates of the band. -/
theorem band_mem_range_curve_iff {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    band (π / 3) p ∈ range curve ↔ ∃ x ∈ Icc (-3 / 5 : ℝ) (3 / 5),
      (step x, 5 / 4 * √(1 - x ^ 2) - 1) = p ∨ (step x, 2 - 5 / 4 * √(1 - x ^ 2)) = p := by
  have ha : 0 < π / 3 := by positivity
  have ha' : π / 3 < π / 2 := by linarith [pi_pos]
  constructor
  · rintro ⟨θ, hθ⟩
    -- a point on one of the two circles is a corner
    have hcorner : ∀ x : ℝ, x = -3 / 5 ∨ x = 3 / 5 → p.1 = step x → (p.1 = 0 ∨ p.1 = 1) →
        ∃ x ∈ Icc (-3 / 5 : ℝ) (3 / 5),
          (step x, 5 / 4 * √(1 - x ^ 2) - 1) = p ∨ (step x, 2 - 5 / 4 * √(1 - x ^ 2)) = p := by
      intro x hx h1 h01
      have hn : p.2 ∉ Ioo (0 : ℝ) 1 := fun h => disjoint_left.1 disjoint_range_curve ⟨θ, hθ⟩
        ⟨p, ⟨h01, h⟩, rfl⟩
      refine ⟨x, by rcases hx with rfl | rfl <;> norm_num, ?_⟩
      rw [sqrt_corner hx]
      rcases hp.1.2.eq_or_lt with h2 | h2
      · exact Or.inl (Prod.ext h1.symm (by rw [← h2]; norm_num))
      · have h3 : p.2 = 1 := le_antisymm hp.2.2 (not_lt.1 fun h => hn ⟨h2, h⟩)
        exact Or.inr (Prod.ext h1.symm (by rw [h3]; norm_num))
    rcases cases_parameter θ with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h0 : p.1 = 0 := (band_mem_range_xyCircle_zero_iff ha ha' hp).1
        (hθ ▸ (curve_mem_range_xyCircle_zero_iff θ).2 h)
      exact hcorner (-3 / 5) (Or.inl rfl) (by rw [h0, step_of_le le_rfl]) (Or.inl h0)
    · have h0 : p.1 = 1 := (band_mem_range_xyCircle_three_iff ha ha' hp).1
        (hθ ▸ (curve_mem_range_xyCircle_three_iff θ).2 h)
      exact hcorner (3 / 5) (Or.inr rfl) (by rw [h0, step_of_ge le_rfl]) (Or.inr h0)
    · refine ⟨cos θ, ⟨h1.le, h2.le⟩, Or.inl ?_⟩
      rw [← abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_pos (by linarith)]
      exact injOn_band ha ha' (top_mem h1 h2 h3).1 hp (by rw [← curve_eq_band, hθ])
    · refine ⟨cos θ, ⟨h1.le, h2.le⟩, Or.inr ?_⟩
      rw [← abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_neg (by linarith), mul_neg, sub_neg_eq_add,
        add_comm]
      exact injOn_band ha ha' (bottom_mem h1 h2 h3).1 hp (by rw [← curve_eq_band', hθ])
  · rintro ⟨x, hx, h | h⟩
    · refine ⟨arccos x, ?_⟩
      rw [curve_eq_band, sin_arccos, cos_arccos (by linarith [hx.1]) (by linarith [hx.2]), h]
    · refine ⟨-arccos x, ?_⟩
      rw [curve_eq_band', sin_neg, cos_neg, sin_arccos,
        cos_arccos (by linarith [hx.1]) (by linarith [hx.2]), ← h]
      congr 2
      ring

/-- The arc of the stadium in the lower quarter of the band, in the coordinates of the band. -/
noncomputable def lowerArc : Path ((0, 0) : ℝ × ℝ) (1, 0) where
  toFun u := (step (-3 / 5 + 6 / 5 * u), 5 / 4 * √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2) - 1)
  continuous_toFun := (contDiff_step.continuous.comp (by fun_prop)).prodMk (by fun_prop)
  source' := by
    rw [sqrt_corner (Or.inl (by simp)), step_of_le (by simp)]
    norm_num
  target' := by
    rw [sqrt_corner (Or.inr (by norm_num)), step_of_ge (by norm_num)]
    norm_num

/-- The arc of the stadium in the upper quarter of the band, in the coordinates of the band. -/
noncomputable def upperArc : Path ((0, 1) : ℝ × ℝ) (1, 1) where
  toFun u := (step (-3 / 5 + 6 / 5 * u), 2 - 5 / 4 * √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2))
  continuous_toFun := (contDiff_step.continuous.comp (by fun_prop)).prodMk (by fun_prop)
  source' := by
    rw [sqrt_corner (Or.inl (by simp)), step_of_le (by simp)]
    norm_num
  target' := by
    rw [sqrt_corner (Or.inr (by norm_num)), step_of_ge (by norm_num)]
    norm_num

/-- The height of the stadium over the band. -/
private theorem sqrt_mem (u : unitInterval) :
    √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2) ∈ Icc (4 / 5 : ℝ) 1 := by
  have h0 := u.2.1
  have h1 := u.2.2
  constructor
  · exact le_sqrt_of_sq_le (by nlinarith)
  · rw [sqrt_le_one]
    nlinarith [sq_nonneg (-3 / 5 + 6 / 5 * (u : ℝ))]

/-- The points of the lower arc. -/
theorem lowerArc_mem (u : unitInterval) :
    (lowerArc u).1 ∈ Icc (0 : ℝ) 1 ∧ (lowerArc u).2 ∈ Icc (0 : ℝ) (1 / 4) := by
  have h := sqrt_mem u
  refine ⟨⟨step_nonneg _, step_le_one _⟩, ?_, ?_⟩
  · change 0 ≤ 5 / 4 * √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2) - 1
    linarith [h.1]
  · change 5 / 4 * √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2) - 1 ≤ 1 / 4
    linarith [h.2]

/-- The points of the upper arc. -/
theorem upperArc_mem (u : unitInterval) :
    (upperArc u).1 ∈ Icc (0 : ℝ) 1 ∧ (upperArc u).2 ∈ Icc (3 / 4 : ℝ) 1 := by
  have h := sqrt_mem u
  refine ⟨⟨step_nonneg _, step_le_one _⟩, ?_, ?_⟩
  · change 3 / 4 ≤ 2 - 5 / 4 * √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2)
    linarith [h.2]
  · change 2 - 5 / 4 * √(1 - (-3 / 5 + 6 / 5 * (u : ℝ)) ^ 2) ≤ 1
    linarith [h.1]

/-- The two arcs are disjoint. -/
theorem disjoint_arcs : Disjoint (range lowerArc) (range upperArc) := by
  rw [disjoint_left]
  rintro p ⟨u, rfl⟩ ⟨v, h⟩
  linarith [(lowerArc_mem u).2.2, (upperArc_mem v).2.1, congrArg Prod.snd h]

/-- Between their ends the two arcs do not meet the edges of the band on the circles. -/
theorem arcs_fst_mem {u : unitInterval} (hu : u ∈ Ioo 0 1) :
    (lowerArc u).1 ∈ Ioo (0 : ℝ) 1 ∧ (upperArc u).1 ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) < u := hu.1
  have h1 : (u : ℝ) < 1 := hu.2
  have h : 0 < step (-3 / 5 + 6 / 5 * u) ∧ step (-3 / 5 + 6 / 5 * u) < 1 :=
    ⟨step_pos (by linarith), step_lt_one (by linarith)⟩
  exact ⟨h, h⟩

/-- The points of the stadium in the band are those of the two arcs. -/
theorem preimage_band_range_curve :
    band (π / 3) ⁻¹' range curve ∩ Icc 0 1 = range lowerArc ∪ range upperArc := by
  have hmem : ∀ u : unitInterval, -3 / 5 + 6 / 5 * (u : ℝ) ∈ Icc (-3 / 5 : ℝ) (3 / 5) := fun u => by
    constructor <;> linarith [u.2.1, u.2.2]
  ext p
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨x, hx, h⟩ := (band_mem_range_curve_iff hp).1 h
    obtain ⟨u, rfl⟩ : ∃ u : unitInterval, -3 / 5 + 6 / 5 * (u : ℝ) = x :=
      ⟨⟨5 / 6 * (x + 3 / 5), by constructor <;> linarith [hx.1, hx.2]⟩, by ring⟩
    exact h.imp (fun h => ⟨u, h⟩) fun h => ⟨u, h⟩
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · have h := lowerArc_mem u
      have hp : lowerArc u ∈ Icc (0 : ℝ × ℝ) 1 :=
        ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2.trans (by norm_num)⟩⟩
      exact ⟨(band_mem_range_curve_iff hp).2 ⟨_, hmem u, Or.inl rfl⟩, hp⟩
    · have h := upperArc_mem u
      have hp : upperArc u ∈ Icc (0 : ℝ × ℝ) 1 :=
        ⟨⟨h.1.1, le_trans (by norm_num) h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
      exact ⟨(band_mem_range_curve_iff hp).2 ⟨_, hmem u, Or.inr rfl⟩, hp⟩

end Kirby.CircleBand
