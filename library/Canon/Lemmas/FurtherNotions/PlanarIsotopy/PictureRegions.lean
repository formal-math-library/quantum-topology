/-
The regions of a picture.
-/
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Context
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Regions

/-!
# The regions of a picture

Discs about the vertices of a drawing are removed from the unit disc. The regions of the rest, their
shading and the stars of the discs are those of the picture.

## Main definitions

* `FurtherNotions.PlanarIsotopy.punctured`: the open unit disc without the discs.

## Main results

* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.exists_region`: the regions near a point.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.isPreconnected_punctured`: the unit disc without the
  discs.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.mem_iff_isShadedAt`: the black set.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.exists_region_of_isPreconnected`: the region.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.isShadedAt_gap`: its shading.
* `FurtherNotions.PlanarIsotopy.IsCutOut.bottom_mem_star`,
  `FurtherNotions.PlanarIsotopy.IsCutOut.bottom_mem_outer_star`: the stars of a tangle.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.isShadedAt_bottom`: the shading below a disc.
-/

open Set Metric Filter Topology ShadedPlanar
open PlanarAlgebra hiding Colour

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The regions of a drawing with discs

Round discs about the vertices of a drawing are removed from the open unit disc. Near every point of
the plane, the drawing leaves at most one region of each shading. -/

section Holes

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S H : Set ℂ} {q c m : ℂ} {n : ℕ}

/-- The open unit disc without the closed discs about the vertices. -/
def punctured (v : ι → ℂ) (ρ : ι → ℝ) : Set ℂ :=
  ball 0 1 \ ⋃ i, closedBall (v i) (ρ i)

/-- The unit disc without closed discs about finitely many vertices is open. -/
theorem isOpen_punctured [Finite ι] (v : ι → ℂ) (ρ : ι → ℝ) : IsOpen (punctured v ρ) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

/-- Outside a disc and near a point of its boundary, the plane is a half plane in logarithmic polar
coordinates. -/
theorem isConvexAt_exp (hq : q ≠ c) (hH : ∀ᶠ a in 𝓝 q, (a ∈ H ↔ dist q c < dist a c)) :
    IsConvexAt H q (fun ζ => c + (q - c) * Complex.exp ζ) (fun a => Complex.log ((a - c) / (q - c)))
      {ζ | 0 < ζ.re} := by
  have hq' : q - c ≠ 0 := sub_ne_zero.2 hq
  have h0 : Complex.log ((q - c) / (q - c)) = 0 := by rw [div_self hq', Complex.log_one]
  have hE : Continuous fun ζ => c + (q - c) * Complex.exp ζ := by fun_prop
  refine ⟨hE, ?_, ?_, convex_halfSpace_re_gt 0, ?_⟩
  · refine ContinuousAt.clog (by fun_prop) ?_
    rw [div_self hq']
    exact Complex.one_mem_slitPlane
  · filter_upwards [eventually_ne_nhds hq] with a ha
    rw [Complex.exp_log (div_ne_zero (sub_ne_zero.2 ha) hq'), mul_div_cancel₀ _ hq',
      add_sub_cancel]
  · rw [h0]
    have h1 : Tendsto (fun ζ => c + (q - c) * Complex.exp ζ) (𝓝 0) (𝓝 q) := by
      simpa using hE.tendsto 0
    filter_upwards [h1.eventually hH] with ζ hζ
    rw [hζ, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp,
      lt_mul_iff_one_lt_right (norm_pos_iff.2 hq'), Real.one_lt_exp_iff]

/-- Near a point of a ray to a marked point, there is no other ray. -/
theorem eventually_mem_cone (hm : m ∈ cone n) (hm0 : m ≠ 0) :
    ∀ᶠ a in 𝓝 m, (a ∈ cone n ↔ a.re * m.im = a.im * m.re) := by
  have him : 0 < m.im := by
    rcases hm with h | ⟨j, hj, t, ht, rfl⟩
    · exact absurd h hm0
    · rw [Complex.im_ofReal_mul]
      exact mul_pos (lt_of_le_of_ne ht (by rintro rfl; simp at hm0)) (markDir_im_pos hj)
  have h1 : ∀ a : ℂ, 0 < a.im → (a ∈ cone n ↔
      a.re / a.im ∈ (fun j => (markDir n j).re / (markDir n j).im) '' {j | j < n}) := by
    intro a ha
    have h2 := sub_mem_cone_iff (n := n) (z := 0) (w := a) ha.ne'
    rw [sub_zero] at h2
    rw [h2, Complex.zero_im, Complex.zero_re, sub_zero, and_iff_right ha]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    rw [zero_add, eq_comm (b := a.re / a.im), div_eq_iff ha.ne', mul_comm]
  have hfin : ((fun j => (markDir n j).re / (markDir n j).im) '' {j | j < n} \
      {m.re / m.im}).Finite := ((finite_lt_nat n).image _).sdiff
  have h3 : ContinuousAt (fun a : ℂ => a.re / a.im) m :=
    Complex.continuous_re.continuousAt.div Complex.continuous_im.continuousAt him.ne'
  filter_upwards [Complex.continuous_im.continuousAt.eventually_const_lt him,
    h3.eventually_mem (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with a h4 h5
  have h6 : a.re * m.im = a.im * m.re ↔ a.re / a.im = m.re / m.im := by
    rw [div_eq_div_iff h4.ne' him.ne', mul_comm a.im]
  rw [h1 a h4, h6]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h7
    exact h5 ⟨h, h7⟩
  · rw [h]
    exact (h1 m him).1 hm

/-- In logarithmic polar coordinates a ray is a line. -/
theorem eventually_mul_exp_mem_cone (hm : m ∈ cone n) (hm0 : m ≠ 0) :
    ∀ᶠ ζ in 𝓝 0, (m * Complex.exp ζ ∈ cone n ↔ ζ.im = 0) := by
  have h1 : Tendsto (fun ζ => m * Complex.exp ζ) (𝓝 0) (𝓝 m) := by
    have : Continuous fun ζ => m * Complex.exp ζ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h1.eventually (eventually_mem_cone hm hm0),
    Complex.continuous_im.continuousAt.eventually_lt_const (u := Real.pi) Real.pi_pos,
    Complex.continuous_im.continuousAt.eventually_const_lt (u := -Real.pi)
      (neg_neg_of_pos Real.pi_pos)] with ζ h2 h3 h4
  have h5 : 0 < m.re * m.re + m.im * m.im := Complex.normSq_pos.2 hm0
  have h6 : ζ.im = 0 ↔ (Complex.exp ζ).im = 0 := by
    rw [Complex.exp_im, mul_eq_zero, or_iff_right (Real.exp_pos _).ne',
      Real.sin_eq_zero_iff_of_lt_of_lt h4 h3]
  rw [h2, h6, Complex.mul_re, Complex.mul_im]
  constructor
  · intro h7
    have h8 : (m.re * m.re + m.im * m.im) * (Complex.exp ζ).im = 0 := by linarith
    exact (mul_eq_zero.1 h8).resolve_left h5.ne'
  · intro h7
    rw [h7]
    ring

namespace HasRoundDiscs

variable (h : HasRoundDiscs X v ρ S)
include h

/-- The discs about the vertices lie in the open unit disc. -/
theorem norm_lt_one {i : ι} (hq : q ∈ closedBall (v i) (ρ i)) : ‖q‖ < 1 :=
  mem_ball_zero_iff.1 (h.subset_ball i (closedBall_subset_closedBall (by linarith [h.pos i]) hq))

/-- Near the boundary circle of a disc only this disc is removed. -/
theorem eventually_mem_punctured [Finite ι] {i : ι} (hq : dist q (v i) = ρ i) :
    ∀ᶠ a in 𝓝 q, (a ∈ punctured v ρ ↔ dist q (v i) < dist a (v i)) := by
  have hq' : q ∈ closedBall (v i) (2 * ρ i) := by
    rw [mem_closedBall, hq]
    linarith [h.pos i]
  have h1 : ∀ᶠ a in 𝓝 q, ∀ j, j ≠ i → a ∉ closedBall (v j) (ρ j) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact .of_forall fun _ h => absurd hj h
    · refine mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds fun h2 => ?_)
        fun a ha _ => ha
      exact disjoint_left.1 (h.disjoint hj)
        (closedBall_subset_closedBall (by linarith [h.pos j]) h2) hq'
  filter_upwards [h1, isOpen_ball.mem_nhds (h.subset_ball i hq')] with a h2 h3
  simp only [punctured, Set.mem_sdiff, h3, mem_iUnion, not_exists, true_and, hq]
  refine ⟨fun h4 => by simpa using h4 i, fun h4 j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using h4
  · exact h2 j hj

/-- Near the unit circle no disc is removed. -/
theorem eventually_mem_punctured_zero [Finite ι] (hq : ‖q‖ = 1) :
    ∀ᶠ a in 𝓝 q, (a ∈ punctured v ρ ↔ a ∈ ball 0 1) := by
  have h1 : q ∉ ⋃ i, closedBall (v i) (ρ i) := by
    rw [mem_iUnion]
    rintro ⟨i, hi⟩
    exact (h.norm_lt_one hi).ne hq
  filter_upwards [(isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl.mem_nhds h1]
    with a ha
  exact and_iff_left ha

end HasRoundDiscs

namespace IsRoundDrawing

variable (h : IsRoundDrawing T v ρ S)
include h

/-- The strings leave the discs. -/
theorem mem_closure_of_dist_eq [Finite ι] {i : ι} (hq : dist q (v i) = ρ i) (hqS : q ∈ S) :
    q ∈ closure (S ∩ punctured v ρ) := by
  have h1 : Tendsto (fun t : ℝ => v i + t * (q - v i)) (𝓝[>] 1) (𝓝 q) := by
    have : Continuous fun t : ℝ => v i + t * (q - v i) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : q - v i ∈ cone (2 * (X i).2) := (h.mem_iff i q (by
    rw [mem_closedBall, hq]
    linarith [h.pos i])).1 hqS
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually (h.eventually_mem_punctured hq), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds one_lt_two)] with t h3 h4 h5
  have h6 : dist (v i + t * (q - v i)) (v i) = t * ρ i := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_pos.trans h4), ← dist_eq_norm, hq]
  refine ⟨(h.mem_iff i _ ?_).2 ?_, h3.2 ?_⟩
  · rw [mem_closedBall, h6]
    exact mul_le_mul_of_nonneg_right (le_of_lt h5) (h.pos i).le
  · rw [add_sub_cancel_left]
    exact (mul_mem_cone_iff (one_pos.trans h4)).2 h2
  · rw [h6, hq]
    exact lt_mul_of_one_lt_left (h.pos i) h4

/-- Near the unit circle the strings are vertical. -/
theorem eventually_mem_iff_re_eq (hq : ‖q‖ = 1) (hqS : q ∈ S) :
    ∀ᶠ a in 𝓝 q, (a ∈ S ↔ a.re = q.re) := by
  have h1 := abs_lt.1 (h.isDrawing.abs_re_lt q hqS)
  obtain ⟨h2, h3⟩ := (h.mem_iff_of_mem_sphere (mem_sphere_zero_iff_norm.2 hq)).1 hqS
  have h4 : 1 / 2 < q.im := by
    have h5 := Complex.sq_norm q
    rw [hq, Complex.normSq_apply] at h5
    nlinarith
  have hfin : (ends (2 * Y.2) \ {q.re}).Finite := h.isDrawing.finite_top.sdiff
  have h5 : ∀ᶠ a in 𝓝 q, a.re ∈ (ends (2 * Y.2) \ {q.re})ᶜ :=
    Complex.continuous_re.continuousAt.eventually_mem
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [h5, Complex.continuous_im.continuousAt.eventually_const_lt h4] with a h6 h7
  rw [h.isDrawing.above a h7.le]
  refine ⟨fun h8 => by_contra fun h9 => h6 ⟨h8, h9⟩, fun h8 => ?_⟩
  rwa [h8]

/-- The strings leave the unit disc. -/
theorem mem_closure_of_norm_eq_one [Finite ι] (hq : ‖q‖ = 1) (hqS : q ∈ S) :
    q ∈ closure (S ∩ punctured v ρ) := by
  have h0 : 0 < q.im := by
    linarith [((h.mem_iff_of_mem_sphere (mem_sphere_zero_iff_norm.2 hq)).1 hqS).1]
  have h1 : Tendsto (fun t : ℝ => (⟨q.re, t * q.im⟩ : ℂ)) (𝓝[<] 1) (𝓝 q) := by
    have : Continuous fun t : ℝ => (⟨q.re, t * q.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const))
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually (h.eventually_mem_punctured_zero hq),
    h1.eventually (h.eventually_mem_iff_re_eq hq hqS), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with t h2 h3 h4 h5
  refine ⟨h3.2 rfl, h2.2 ?_⟩
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  have h6 := Complex.sq_norm q
  rw [hq, Complex.normSq_apply] at h6
  have h7 : t * q.im < q.im := mul_lt_of_lt_one_left h0 h4
  have h8 : 0 < t * q.im := mul_pos h5 h0
  show q.re * q.re + t * q.im * (t * q.im) < 1
  nlinarith

/-- **Near every point of the plane the drawing leaves at most one region of each shading.** -/
theorem exists_region [Finite ι] (q : ℂ) : ∃ W ∈ 𝓝 q, ∀ a ∈ W, ∀ b ∈ W, a ∈ punctured v ρ \ S →
    b ∈ punctured v ρ \ S → (IsShadedAt Y.1 S a ↔ IsShadedAt Y.1 S b) →
      b ∈ connectedComponentIn (punctured v ρ \ S) a := by
  have hσ : IsShaded X Y.1 T.word := (valid_iff.1 T.valid).2
  have key : ∀ (E L : ℂ → ℂ) (G : Set ℂ), IsConvexAt (punctured v ρ) q E L G →
      (q ∈ S → (∀ i, v i ≠ q) ∧ q ∈ closure (S ∩ punctured v ρ) ∧
        ∀ᶠ ζ in 𝓝 (L q), (E ζ ∈ S ↔ ζ.im = 0)) →
      ∃ W ∈ 𝓝 q, ∀ a ∈ W, ∀ b ∈ W, a ∈ punctured v ρ \ S → b ∈ punctured v ρ \ S →
        (IsShadedAt Y.1 S a ↔ IsShadedAt Y.1 S b) →
          b ∈ connectedComponentIn (punctured v ρ \ S) a := by
    intro E L G hL hq
    by_cases hqS : q ∈ S
    · obtain ⟨h1, h2, h3⟩ := hq hqS
      exact h.isDrawing.exists_region hσ (fun i _ => h1 i) (isOpen_punctured v ρ) h2 hL h3
    · obtain ⟨W, hW, h1⟩ := hL.exists_region h.isDrawing.isClosed hqS
      exact ⟨W, hW, fun a ha b hb haO hbO _ => h1 a ha b hb haO.1 hbO.1⟩
  by_cases h1 : ∃ i, dist q (v i) ≤ ρ i
  · obtain ⟨i, hi⟩ := h1
    rcases hi.lt_or_eq with hi | hi
    · exact ⟨_, isOpen_ball.mem_nhds hi, fun a ha b _ haO => absurd
        (mem_iUnion_of_mem i (ball_subset_closedBall ha)) haO.1.2⟩
    · have hne : q ≠ v i := dist_pos.1 (hi ▸ h.pos i)
      refine key _ _ _ (isConvexAt_exp hne (h.eventually_mem_punctured hi)) fun hqS =>
        ⟨fun j hj => ?_, h.mem_closure_of_dist_eq hi hqS, ?_⟩
      · have h2 : q ∈ closedBall (v i) (2 * ρ i) := by
          rw [mem_closedBall, hi]
          linarith [h.pos i]
        by_cases hji : j = i
        · exact hne (hji ▸ hj.symm)
        · exact disjoint_left.1 (h.disjoint hji) (hj ▸ mem_closedBall_self (by linarith [h.pos j]))
            h2
      · have h3 : closedBall (v i) (2 * ρ i) ∈ 𝓝 q := closedBall_mem_nhds_of_mem (by
          rw [mem_ball, hi]
          linarith [h.pos i])
        have h4 : q - v i ≠ 0 := sub_ne_zero.2 hne
        rw [div_self h4, Complex.log_one]
        have h5 : Tendsto (fun ζ => v i + (q - v i) * Complex.exp ζ) (𝓝 0) (𝓝 q) := by
          have : Continuous fun ζ => v i + (q - v i) * Complex.exp ζ := by fun_prop
          simpa using this.tendsto 0
        filter_upwards [h5.eventually_mem h3, eventually_mul_exp_mem_cone
          ((h.mem_iff i q (mem_of_mem_nhds h3)).1 hqS) h4] with ζ h6 h7
        rw [h.mem_iff i _ h6, add_sub_cancel_left, h7]
  push Not at h1
  rcases lt_trichotomy ‖q‖ 1 with h2 | h2 | h2
  · have h3 : punctured v ρ ∈ 𝓝 q := (isOpen_punctured v ρ).mem_nhds
      ⟨mem_ball_zero_iff.2 h2, by simpa using h1⟩
    have hv : ∀ i, v i ≠ q := fun i hi => by
      have := h1 i
      rw [hi, dist_self] at this
      exact (h.pos i).not_gt this
    obtain ⟨φ, hφ⟩ : ∃ φ : ℂ ≃ₜ ℂ, q ∈ S → ∀ᶠ a in 𝓝 q, (a ∈ S ↔ (φ a).im = 0) := by
      by_cases hqS : q ∈ S
      · obtain ⟨φ, -, -, -, hφ⟩ := h.isDrawing.exists_homeomorph (fun i _ => hv i) hqS
        exact ⟨φ, fun _ => hφ⟩
      · exact ⟨.refl ℂ, fun h => absurd h hqS⟩
    refine key _ _ _ (isConvexAt_homeomorph φ convex_univ (mem_of_superset h3 fun a ha =>
      iff_of_true ha (mem_univ _))) fun hqS => ⟨hv, subset_closure ⟨hqS, mem_of_mem_nhds h3⟩, ?_⟩
    rw [← φ.map_nhds_eq, eventually_map]
    exact (hφ hqS).mono fun a ha => by rw [φ.symm_apply_apply, ha]
  · have hv : ∀ i, v i ≠ q := fun i hi => by
      refine (h.norm_lt_one (i := i) (q := q) ?_).ne h2
      rw [hi]
      exact mem_closedBall_self (h.pos i).le
    by_cases hqS : q ∈ S
    · obtain ⟨φ, hφ, -⟩ := exists_homeomorph_graph (continuous_const (y := q.re))
      refine key _ _ _ (isConvexAt_homeomorph φ (convex_ball (⟨0, -q.re⟩ : ℂ) 1)
        ((h.eventually_mem_punctured_zero h2).mono fun a ha => ?_)) fun hqS =>
        ⟨hv, h.mem_closure_of_norm_eq_one h2 hqS, ?_⟩
      · rw [ha, mem_ball_zero_iff, mem_ball, dist_eq_norm, hφ, ← sq_lt_one_iff₀ (norm_nonneg _),
          ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
          Complex.normSq_apply]
        simp [add_comm]
      · rw [← φ.map_nhds_eq, eventually_map]
        exact (h.eventually_mem_iff_re_eq h2 hqS).mono fun a ha => by
          rw [φ.symm_apply_apply, ha, hφ, sub_eq_zero]
    · exact key _ _ _ (isConvexAt_homeomorph (.refl ℂ) (convex_ball 0 1)
        (h.eventually_mem_punctured_zero h2)) fun h => absurd h hqS
  · refine ⟨_, (isOpen_lt continuous_const continuous_norm).mem_nhds h2, fun a ha b _ haO => ?_⟩
    exact absurd (mem_ball_zero_iff.1 haO.1.1) (lt_asymm ha)

end IsRoundDrawing

end Holes

/-! ### The shading is determined by one region

Without the discs of a picture the unit disc is connected. So a black set of regions which changes
across the strings is the black set of the picture, if it is so at one point. -/

section ShadingUnique

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S : Set ℂ}

/-- A property of the points of a dense subset `O` of a connected open set `U` holds everywhere, if
it holds at one point and spreads to all neighbours of every point. -/
theorem forall_of_locally {E : Type*} [TopologicalSpace E] {U O : Set E}
    (hU : IsPreconnected U) (hO : U ⊆ closure O) {D : E → Prop}
    (hloc : ∀ p ∈ U, ∃ W ∈ 𝓝 p, ∀ a ∈ W, ∀ b ∈ W, a ∈ O → b ∈ O → D a → D b) {a z : E}
    (haU : a ∈ U) (haO : a ∈ O) (hzU : z ∈ U) (hzO : z ∈ O) (ha : D a) : D z := by
  have hE : ∀ p ∈ U, ∃ W ∈ 𝓝 p, ∀ q, W ∈ 𝓝 q → q ∈ U →
      ((∀ᶠ u in 𝓝 q, u ∈ O → D u) ↔ ∀ u ∈ W, u ∈ O → D u) := fun p hp => by
    obtain ⟨W, hW, h1⟩ := hloc p hp
    refine ⟨W, hW, fun q hq hqU => ⟨fun h2 u hu huO => ?_, fun h2 => ?_⟩⟩
    · obtain ⟨b, ⟨hb, hb'⟩, hbO⟩ := mem_closure_iff_nhds.1 (hO hqU) _ (inter_mem hq h2)
      exact h1 b hb u hu hbO huO (hb' hbO)
    · filter_upwards [hq] with u hu using h2 u hu
  have hconst := hU.induction₂ (fun p q => (∀ᶠ u in 𝓝 p, u ∈ O → D u) ↔ ∀ᶠ u in 𝓝 q, u ∈ O → D u)
    (fun p hp => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) haU hzU
  · refine (hconst.1 ?_).self_of_nhds hzO
    obtain ⟨W, hW, h1⟩ := hloc a haU
    filter_upwards [hW] with u hu huO using h1 a (mem_of_mem_nhds hW) u hu haO huO ha
  · obtain ⟨W, hW, h1⟩ := hE p hp
    filter_upwards [nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hW), self_mem_nhdsWithin]
      with q hq hqU using (h1 p hW hp).trans (h1 q hq hqU).symm

namespace IsRoundDrawing

variable (h : IsRoundDrawing T v ρ S)
include h

/-- The open unit disc stays connected without the closed discs about the vertices. -/
theorem isPreconnected_punctured [Finite ι] : IsPreconnected (punctured v ρ) := by
  classical
  have := Fintype.ofFinite ι
  have hle : ∀ i, closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [h.pos i])
  have key : ∀ t : Finset ι, IsPreconnected (ball 0 1 \ ⋃ i ∈ t, closedBall (v i) (ρ i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (convex_ball (0 : ℂ) 1).isPreconnected
    | insert i t hi ih =>
      have hdisc : (fun z => v i + ρ i * z) '' closedBall (0 : ℂ) 1 = closedBall (v i) (ρ i) := by
        ext p
        obtain ⟨z, rfl, hz⟩ := IsSameDisc.exists_eq (h.pos i) (v i) p
        have hinj : Function.Injective fun z : ℂ => v i + ρ i * z := fun a b hab =>
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h.pos i).ne') (add_left_cancel hab)
        rw [hinj.mem_set_image, mem_closedBall_zero_iff, mem_closedBall, hz,
          mul_le_iff_le_one_right (h.pos i)]
      have h1 := Manifold.isPreconnected_sdiff_image_closedBall (φ := fun z => v i + ρ i * z)
        (isOpen_ball.sdiff (t.finite_toSet.isClosed_biUnion fun j _ => isClosed_closedBall)) ih
        (by fun_prop) (fun a _ b _ hab =>
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h.pos i).ne') (add_left_cancel hab)) (by
          rw [hdisc]
          refine fun z hz => ⟨h.subset_ball i (hle i hz), fun hz' => ?_⟩
          obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 hz'
          exact disjoint_left.1 (h.disjoint (ne_of_mem_of_not_mem hj hi)) (hle j hz') (hle i hz))
      rw [hdisc] at h1
      rwa [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
  simpa [punctured] using key Finset.univ

/-- **The shading of a tangle is determined by one region.** A union of regions that changes across
the strings is the set of the shaded points of the picture, if it is so at one point. -/
theorem mem_iff_isShadedAt [Finite ι] {B : Set ℂ}
    (hB : ∀ x ∈ B, connectedComponentIn (punctured v ρ \ S) x ⊆ B)
    (halt : ∀ x ∈ punctured v ρ \ S, ∀ y ∈ punctured v ρ \ S,
      connectedComponentIn (punctured v ρ \ S) x ≠ connectedComponentIn (punctured v ρ \ S) y →
      (closure (connectedComponentIn (punctured v ρ \ S) x) ∩
        closure (connectedComponentIn (punctured v ρ \ S) y)).Nonempty → (x ∈ B ↔ y ∉ B)) {a z : ℂ}
    (ha : a ∈ punctured v ρ \ S) (haB : a ∈ B ↔ IsShadedAt Y.1 S a) (hz : z ∈ punctured v ρ \ S) :
    z ∈ B ↔ IsShadedAt Y.1 S z := by
  have hσ : IsShaded X Y.1 T.word := (valid_iff.1 T.valid).2
  set O := punctured v ρ \ S with hO
  have hOS : Disjoint O S := disjoint_sdiff_left
  have hopen := isOpen_punctured v ρ
  have hcl : punctured v ρ ⊆ closure O := fun p hp => by
    rw [hO, sdiff_eq]
    exact h.isDrawing.dense_compl.open_subset_closure_inter hopen hp
  refine forall_of_locally (D := fun z => z ∈ B ↔ IsShadedAt Y.1 S z) h.isPreconnected_punctured hcl
    (fun p hp => ?_) ha.1 ha hz.1 hz haB
  obtain ⟨W, hW, h1⟩ := h.exists_region p
  have h2 : ∀ a ∈ W, ∀ b ∈ W, a ∈ O → b ∈ O → (IsShadedAt Y.1 S a ↔ IsShadedAt Y.1 S b) →
      (a ∈ B ↔ b ∈ B) := fun a ha b hb haO hbO hab => by
    have h3 := h1 a ha b hb haO hbO hab
    refine ⟨fun h4 => hB a h4 h3, fun h4 => hB b h4 ?_⟩
    rw [← connectedComponentIn_eq h3]
    exact mem_connectedComponentIn haO
  by_cases hpS : p ∈ S
  · refine ⟨W, hW, fun a ha b hb haO hbO hab => ?_⟩
    by_cases hs : IsShadedAt Y.1 S a ↔ IsShadedAt Y.1 S b
    · exact (h2 a ha b hb haO hbO hs).symm.trans (hab.trans hs)
    · have h3 : ∀ c ∈ W, c ∈ O → p ∈ closure (connectedComponentIn O c) := by
        intro c hc hcO
        refine mem_closure_iff_nhds.2 fun N hN => ?_
        obtain ⟨a', ha', b', hb', h4⟩ := h.isDrawing.exists_isShadedAt_ne hσ hpS (fun i _ hi =>
          hp.2 (mem_iUnion_of_mem i (hi ▸ mem_closedBall_self (h.pos i).le)))
          (inter_mem (inter_mem hN hW) (hopen.mem_nhds hp))
        by_cases h5 : IsShadedAt Y.1 S c ↔ IsShadedAt Y.1 S a'
        · exact ⟨a', ha'.1.1.1, h1 c hc a' ha'.1.1.2 hcO ⟨ha'.1.2, ha'.2⟩ h5⟩
        · exact ⟨b', hb'.1.1.1, h1 c hc b' hb'.1.1.2 hcO ⟨hb'.1.2, hb'.2⟩ (by tauto)⟩
      have h4 := halt a haO b hbO (fun h5 => hs (h.isDrawing.isShadedAt_iff hσ hOS (by
        rw [h5]
        exact mem_connectedComponentIn hbO))) ⟨p, h3 a ha haO, h3 b hb hbO⟩
      tauto
  · refine ⟨_, inter_mem hW (h.isDrawing.eventually_isShadedAt hσ hpS), ?_⟩
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ haO hbO hab
    exact (h2 a ha b hb haO hbO (ha'.trans hb'.symm)).symm.trans (hab.trans (ha'.trans hb'.symm))

end IsRoundDrawing

end ShadingUnique

/-! ### The regions next to the discs of a picture

An interval of the boundary circle of a disc, between two neighbouring marked points, lies in the
closure of one region. The shading of this region is given by the number of the interval. -/

section Stars

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S I : Set ℂ} {q z : ℂ} {n m : ℕ} {s t r : ℝ} {A B : Set ℝ} {w : List (Slice ι)} {σ : Bool}

/-- The shading at a height at which all points of the drawing are regular. -/
theorem IsDrawing.isShadedAt_iff_of_regular (hD : IsDrawing X v s t r A w B S) (hq : q ∉ S)
    (hreg : ∀ a ∈ row S q.im, IsRegularAt S ⟨a, q.im⟩) :
    IsShadedAt σ S q ↔ shade σ (leftCount S q) = true := by
  have ht : Tendsto (fun y => (q.re, y)) (𝓝[>] q.im) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    tendsto_const_nhds.prodMk (tendsto_id.mono_right nhdsWithin_le_nhds)
  have h1 : ∀ᶠ y in 𝓝[>] q.im, leftCount S ⟨q.re, y⟩ = leftCount S q := by
    filter_upwards [ht.eventually (eventually_leftCount_of_regular hD.isClosed hD.abs_re_lt
      (hD.finite_level _) hreg q.re), ((tendsto_mk q nhdsWithin_le_nhds).comp
      (tendsto_const_nhds.prodMk tendsto_id)).eventually (hD.isClosed.isOpen_compl.mem_nhds hq)]
      with y h1 h2 using h1 (iff_of_false h2 hq)
  rw [IsShadedAt, eventually_congr (h1.mono fun y hy => by rw [hy]), eventually_const]

/-- The intervals of a disc do not meet the rays to its marked points. -/
theorem gapDir_notMem_cone (hm : m ≤ n) : gapDir n m ∉ cone n := by
  have h : IsVertexAt n (cone n) 0 := .of_forall fun w => by rw [sub_zero]
  obtain ⟨u, hu, hu0⟩ := ((h.notMem_of_gap hm).and self_mem_nhdsWithin).exists
  rw [zero_add] at hu
  exact fun h1 => hu ((mul_mem_cone_iff hu0).2 h1)

/-- The direction of an interval between marked points has length one. -/
theorem norm_gapDir (n m : ℕ) : ‖gapDir n m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The shading near a vertex, between the rays to its marked points. -/
theorem IsDrawing.eventually_isShadedAt_gap (hD : IsDrawing X v s t r A w B S)
    (hσ : IsShaded X σ w) {i : ι} (hi : i ∈ discs w) (hm : m ≤ 2 * (X i).2) : ∀ᶠ u : ℝ in 𝓝[>] 0,
      (IsShadedAt σ S (v i + u * gapDir (2 * (X i).2) m) ↔ shade (X i).1 m = true) := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  obtain ⟨k, hk, h1, p, h2⟩ := hz.exists_vertex hi
  have hev := hz.event k hk
  have hp := hσ _ (List.getElem_mem hk)
  rw [h2] at hev hp
  have hp' : shade σ p = (X i).1 := hp i rfl
  obtain ⟨hkS, hpos, -, hvert⟩ := hev
  rw [h1]
  have h6 : ∀ᶠ y in 𝓝[>] (z k).im, ∀ i < w.length, (z i).im ≠ y := by
    filter_upwards [(eventually_storey_near hz.im_lt hk).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hy' using (hy.2 hy').1
  filter_upwards [hvert.notMem_of_gap hm, hvert.leftCount_gap hD.isClosed hD.abs_re_lt hkS
    (hD.finite_level _) (hz.regular_row hk) hm, (tendsto_im_ray (gap_mem hm)).eventually h6]
    with u h3 h4 h5
  rw [hD.isShadedAt_iff_of_regular h3 fun a ha => hz.regular _ ha fun i hi h => h5 i hi ?_, h4,
    hpos, shade_add]
  · show shade (shade σ p) m = true ↔ _
    rw [hp']
  · rw [← h]
    rfl

namespace HasRoundDiscs

variable (h : HasRoundDiscs X v ρ S)
include h

/-- The circles about the vertices belong to the boundary of the rest of the unit disc. -/
theorem sphere_subset_closure [Finite ι] (i : ι) :
    sphere (v i) (ρ i) ⊆ closure (punctured v ρ) := by
  intro q hq
  have h1 : Tendsto (fun t : ℝ => v i + t * (q - v i)) (𝓝[>] 1) (𝓝 q) := by
    have : Continuous fun t : ℝ => v i + t * (q - v i) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually (h.eventually_mem_punctured hq), self_mem_nhdsWithin] with t h3 h4
  refine h3.2 ?_
  rw [dist_eq_norm (v i + _), add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (one_pos.trans h4).le, ← dist_eq_norm, mem_sphere.1 hq]
  exact lt_mul_of_one_lt_left (h.pos i) h4

/-- The unit circle belongs to the boundary of the rest of the unit disc. -/
theorem sphere_zero_subset_closure [Finite ι] : sphere 0 1 ⊆ closure (punctured v ρ) := by
  intro q hq
  rw [mem_sphere_zero_iff_norm] at hq
  have h1 : Tendsto (fun t : ℝ => t * q) (𝓝[<] 1) (𝓝 q) := by
    have : Continuous fun t : ℝ => t * q := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually (h.eventually_mem_punctured_zero hq), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with t h3 h4 h5
  refine h3.2 ?_
  rwa [mem_ball_zero_iff, norm_mul, hq, mul_one, Complex.norm_real, Real.norm_of_nonneg h5.le]

end HasRoundDiscs

namespace IsRoundDrawing

variable (h : IsRoundDrawing T v ρ S)
include h

/-- The shading next to an interval of a disc. -/
theorem isShadedAt_gap (i : ι) (hm : m ≤ 2 * (X i).2) :
    IsShadedAt Y.1 S (v i + ρ i * gapDir (2 * (X i).2) m) ↔ shade (X i).1 m = true := by
  have hσ : IsShaded X Y.1 T.word := (valid_iff.1 T.valid).2
  obtain ⟨u, hu, hu0, hu1⟩ := ((h.isDrawing.eventually_isShadedAt_gap hσ (T.mem i) hm).and
    (Ioo_mem_nhdsGT (h.pos i))).exists
  have h1 : ∀ t ∈ Icc u (ρ i), v i + t * gapDir (2 * (X i).2) m ∈ Sᶜ := fun t ht => by
    have ht0 : 0 < t := hu0.trans_le ht.1
    rw [mem_compl_iff, h.mem_iff i, add_sub_cancel_left, mul_mem_cone_iff ht0]
    · exact gapDir_notMem_cone hm
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_gapDir, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith [ht.2, h.pos i]
  have h2 : IsPreconnected ((fun t : ℝ => v i + t * gapDir (2 * (X i).2) m) '' Icc u (ρ i)) :=
    isPreconnected_Icc.image _ (by fun_prop)
  exact (h.isDrawing.isShadedAt_iff hσ disjoint_compl_left (h2.subset_connectedComponentIn
    (F := Sᶜ) (mem_image_of_mem _ (right_mem_Icc.2 hu1.le)) (image_subset_iff.2 h1)
    (mem_image_of_mem _ (left_mem_Icc.2 hu1.le)))).trans hu

/-- **The region next to an interval of the boundary.** -/
theorem exists_region_of_isPreconnected [Finite ι] (hI : IsPreconnected I)
    (hIS : I ⊆ closure (punctured v ρ) \ S) (hz : z ∈ I) :
    ∃ x ∈ punctured v ρ \ S, (IsShadedAt Y.1 S x ↔ IsShadedAt Y.1 S z) ∧
      I ⊆ closure (connectedComponentIn (punctured v ρ \ S) x) := by
  have hσ : IsShaded X Y.1 T.word := (valid_iff.1 T.valid).2
  set O := punctured v ρ \ S
  have hloc : ∀ q ∈ I, ∃ W ∈ 𝓝 q, ∀ a ∈ W, ∀ b ∈ W, a ∈ O → b ∈ O →
      b ∈ connectedComponentIn O a ∧ (IsShadedAt Y.1 S a ↔ IsShadedAt Y.1 S q) := by
    intro q hq
    obtain ⟨W, hW, h1⟩ := h.exists_region q
    have h2 := h.isDrawing.eventually_isShadedAt hσ (hIS hq).2
    exact ⟨_, inter_mem hW h2, fun a ha b hb haO hbO =>
      ⟨h1 a ha.1 b hb.1 haO hbO (ha.2.trans hb.2.symm), ha.2⟩⟩
  have hO : ∀ q ∈ I, ∀ N ∈ 𝓝 q, ∃ a ∈ N, a ∈ O := by
    intro q hq N hN
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.1 (hIS hq).1 _
      (inter_mem hN (h.isDrawing.isClosed.isOpen_compl.mem_nhds (hIS hq).2))
    exact ⟨a, ha.1, ha', ha.2⟩
  obtain ⟨W, hW, h1⟩ := hloc z hz
  obtain ⟨x, hxW, hx⟩ := hO z hz W hW
  set C := connectedComponentIn O x with hC
  have key : ∀ q' ∈ I, ∀ W ∈ 𝓝 q',
      (∀ a ∈ W, ∀ b ∈ W, a ∈ O → b ∈ O → b ∈ connectedComponentIn O a) →
      (∃ a ∈ W, a ∈ C) → q' ∈ closure C := by
    rintro q' hq' W hW h2 ⟨a, haW, haC⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨b, hb, hbO⟩ := hO q' hq' _ (inter_mem hN hW)
    refine ⟨b, hb.1, ?_⟩
    rw [hC, connectedComponentIn_eq haC]
    exact h2 a haW b hb.2 (connectedComponentIn_subset _ _ haC) hbO
  have hzC : z ∈ closure C := key z hz W hW (fun a ha b hb haO hbO => (h1 a ha b hb haO hbO).1)
    ⟨x, hxW, mem_connectedComponentIn hx⟩
  refine ⟨x, hx, (h1 x hxW x hxW hx hx).2, fun q hq => ?_⟩
  refine (hI.induction₂ (fun q q' => q ∈ closure C ↔ q' ∈ closure C) (fun q hq => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hz hq).1 hzC
  obtain ⟨W, hW, h2⟩ := hloc q hq
  have h3 : ∀ a ∈ W, ∀ b ∈ W, a ∈ O → b ∈ O → b ∈ connectedComponentIn O a :=
    fun a ha b hb haO hbO => (h2 a ha b hb haO hbO).1
  filter_upwards [nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hW), self_mem_nhdsWithin]
    with q' hW' hq'
  exact ⟨fun h4 => key q' hq' W hW' h3 (mem_closure_iff_nhds.1 h4 W hW),
    fun h4 => key q hq W hW h3 (mem_closure_iff_nhds.1 h4 W hW')⟩

end IsRoundDrawing

end Stars

/-! ### Stars at the bottom of the discs

All marked points of a disc of a picture are on the upper half of its boundary circle. So the lowest
point of the circle belongs to the interval on the left of all marked points, and this interval is
the star if the region there is white. -/

section BottomStars

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S M : Set ℂ} {n : ℕ} {e : ι ≃ Fin n} {R : PlanarTangle} {c z : ℂ} {r : ℝ}

/-- If all marked points are on the upper half of a circle, its lowest point belongs to the interval
on their left. -/
theorem bottom_mem_connectedComponentIn (hM : ∀ a ∈ M, c.im < a.im ∧ z.re ≤ a.re)
    (hz : z ∈ sphere c r \ M) (hzc : c.im < z.im) :
    c - r * Complex.I ∈ connectedComponentIn (sphere c r \ M) z := by
  have hr : ‖z - c‖ = r := by rw [← dist_eq_norm, mem_sphere.1 hz.1]
  have him' : 0 < (z - c).im := by
    rw [Complex.sub_im]
    linarith
  have hr0 : 0 < r := hr ▸ norm_pos_iff.2 fun h => by simp [h] at him'
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, ∀ α, f α = c + r * Complex.exp (α * Complex.I) := ⟨_, fun _ => rfl⟩
  have hfz : f (z - c).arg = z := by rw [hf, ← hr, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hre : ∀ α, (f α).re = c.re + r * Real.cos α := fun α => by
    rw [hf, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ∀ α, (f α).im = c.im + r * Real.sin α := fun α => by
    rw [hf, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hθ : (z - c).arg ∈ Ioo 0 Real.pi :=
    ⟨(Complex.arg_nonneg_iff.2 him'.le).lt_of_ne' fun h => him'.ne' (Complex.arg_eq_zero_iff.1 h).2,
      Complex.arg_lt_pi_iff.2 (Or.inr him'.ne')⟩
  have hfb : f (3 * Real.pi / 2) = c - r * Complex.I := by
    have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    apply Complex.ext
    · rw [hre, h1, Real.cos_add_pi, Real.cos_pi_div_two]
      simp
    · rw [him, h1, Real.sin_add_pi, Real.sin_pi_div_two]
      simp [sub_eq_add_neg]
  have hcont : Continuous f := by
    rw [funext hf]
    fun_prop
  have hpi := Real.pi_pos
  have hle : (z - c).arg ≤ 3 * Real.pi / 2 := by linarith [hθ.2]
  refine (isPreconnected_Icc.image f hcont.continuousOn).subset_connectedComponentIn
    ⟨_, left_mem_Icc.2 hle, hfz⟩ ?_ ⟨_, right_mem_Icc.2 hle, hfb⟩
  rintro _ ⟨α, hα, rfl⟩
  refine ⟨?_, fun ha => ?_⟩
  · rw [hf, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  · obtain ⟨h1, h2⟩ := hM _ ha
    rw [him, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hr0] at h1
    have h3 : α < Real.pi := by
      by_contra h3
      have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := α - Real.pi) (by linarith)
        (by linarith [hα.2])
      rw [Real.sin_sub_pi] at h4
      linarith
    rw [← hfz, hre, hre, add_le_add_iff_left, mul_le_mul_iff_right₀ hr0,
      Real.strictAntiOn_cos.le_iff_ge ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans hα.1, h3.le⟩] at h2
    rw [le_antisymm h2 hα.1, hfz] at ha
    exact hz.2 ha

/-- The marked points of a disc are above its centre. -/
theorem IsRoundDrawing.im_lt (h : IsRoundDrawing T v ρ S) {i : ι}
    (hz : z ∈ S ∩ sphere (v i) (ρ i)) : (v i).im < z.im := by
  obtain ⟨j, hj, rfl⟩ := h.mem_inter_sphere_iff.1 hz
  have h1 := mul_pos (h.pos i) (dir_im_pos (mark_mem hj).1 (mark_mem hj).2)
  rw [Complex.add_im, Complex.im_ofReal_mul]
  exact lt_add_of_pos_right _ h1

/-- The lowest point of a disc is not a marked point. -/
theorem IsRoundDrawing.bottom_notMem (h : IsRoundDrawing T v ρ S) (i : ι) :
    v i - ρ i * Complex.I ∉ S := fun h1 => by
  have h2 := h.im_lt (i := i) ⟨h1, by simp [abs_of_pos (h.pos i)]⟩
  have h3 := h.pos i
  simp at h2
  linarith

/-- The shading of the region right below a disc. -/
theorem IsRoundDrawing.isShadedAt_bottom (h : IsRoundDrawing T v ρ S) (i : ι) :
    IsShadedAt Y.1 S (v i - ρ i * Complex.I) ↔ (X i).1 = true := by
  obtain ⟨h1, h2, h3⟩ := h.gapDir_spec (Nat.zero_le (2 * (X i).2))
  have hfin : (S ∩ sphere (v i) (ρ i)).Finite := ((finite_lt_nat (2 * (X i).2)).image
    fun j : ℕ => v i + ρ i * dir (((j : ℝ) + 1) / ((2 * (X i).2 : ℕ) + 1))).subset
      fun z hz => h.mem_inter_sphere_iff.1 hz
  rw [ncard_eq_zero (hfin.subset (sep_subset _ _)), sep_eq_empty_iff_mem_false] at h3
  have h4 := bottom_mem_connectedComponentIn (M := S ∩ sphere (v i) (ρ i)) (fun a ha => ⟨h.im_lt ha,
    not_lt.1 (h3 a ha)⟩) (by rwa [sdiff_inter_self_eq_sdiff]) h2
  rw [sdiff_inter_self_eq_sdiff] at h4
  rw [← h.isDrawing.isShadedAt_iff (valid_iff.1 T.valid).2 disjoint_sdiff_left h4,
    h.isShadedAt_gap i (Nat.zero_le _)]
  simp [shade]

namespace IsCutOut

variable (h : IsCutOut T e v ρ S R)
include h

/-- If the region below a disc is white, the lowest point of the disc belongs to its star. -/
theorem bottom_mem_star {i : ι} {j : Fin (R.diagram.n + 1)} (hj : (j : ℕ) = e i + 1)
    (hX : (X i).2 ≠ 0) (hw : (X i).1 = false) : v i - ρ i * Complex.I ∈ R.star j := by
  obtain ⟨z, hz, him, hcard⟩ := h.star i j hj hX
  obtain ⟨h1, h2⟩ := star_eq R hz
  rw [hw, Bool.toNat_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  rw [IsSameDisc.image_sphere (h.pos i) (h.disc_eq i j hj)] at h1 h2
  rw [h2]
  refine bottom_mem_connectedComponentIn (fun a ha => ⟨h.im_lt ?_, not_lt.1 (hcard ha)⟩) h1 him
  rwa [← h.marks_eq hj]

/-- If the region on the left is white, the lowest point of the unit circle belongs to the outer
star. -/
theorem bottom_mem_outer_star (hY : Y.2 ≠ 0) (hw : Y.1 = false) : -Complex.I ∈ R.star 0 := by
  obtain ⟨z, hz, him, hcard⟩ := h.outer_star hY
  obtain ⟨h1, h2⟩ := star_eq R hz
  rw [hw, Bool.toNat_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  have h0 : R.diagram.chart 0 '' sphere 0 1 = sphere 0 1 := by
    rw [R.diagram.chart_zero]
    exact image_id _
  rw [h0] at h1 h2
  rw [h2]
  have h3 := bottom_mem_connectedComponentIn (fun a ha => ⟨?_, not_lt.1 (hcard ha)⟩) h1 him
  · simpa using h3
  · have ha' : a ∈ S ∩ sphere 0 1 := by rwa [← h.outer_marks_eq]
    exact one_half_pos.trans_le ((h.mem_iff_of_mem_sphere ha'.2).1 ha'.1).1

end IsCutOut

end BottomStars

end FurtherNotions.PlanarIsotopy
