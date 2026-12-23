/-
The cuts of the polar coordinates used to continue the height of a planar surface to the strip.
-/
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Basics
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.HoleFilling
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Polar
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The cuts of the strip over a planar surface

For a planar surface with Morse height and a level `T` above all its critical values this file
chooses polar coordinates about the lowest point, a level `t₀` just above it, heights
`u₀ < u₁ < u₂ < u₃ < u₄` of the strip and a filling `G` of the holes, such that the height
increases along the rays below `u₂` and between `u₃` and the unit circle, is below `t₀` below
`u₁`, and is above `T` between `u₃` and the circle and near the holes.

## Main results

* `Kirby.ExoticTrace.StripCuts`: the choices.
* `Kirby.ExoticTrace.IsPlanarMorse.exists_stripCuts`: they exist, with `t₀` as near to the lowest
  value and the part below `u₂` as near to the lowest point as wished.
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ}

/-- The choices which continue the height `h` on a holed disc to a height of the periodic strip:
the base point and the constants of the polar coordinates, two levels, five heights of the strip,
the width of the collars of the holes and the filling of the holes. -/
structure StripCuts (c : Fin m → ℂ) (r : Fin m → ℝ) (h : ℂ → ℝ) (T : ℝ) where
  /-- The base point. -/
  p₀ : ℂ
  /-- The offset of the polar coordinates. -/
  A : ℝ
  /-- The speed of the polar coordinates. -/
  B : ℝ
  /-- The lowest level. -/
  t₀ : ℝ
  /-- Below it the strip height is the second coordinate. -/
  u₀ : ℝ
  /-- Above it, up to `u₃`, the strip height is the height. -/
  u₁ : ℝ
  /-- Below it the height increases along the rays. -/
  u₂ : ℝ
  /-- The lower end of the outer collar. -/
  u₃ : ℝ
  /-- Above it the strip height is the second coordinate again. -/
  u₄ : ℝ
  /-- The width of the collars of the holes. -/
  η : ℝ
  /-- The filling of the holes. -/
  G : ℂ → ℝ
  norm_lt : ‖p₀‖ < 1
  speed_pos : 0 < B
  eta_pos : 0 < η
  level_pos : 0 < t₀
  level_lt : t₀ < T
  level_lt_half : T < 1 / 2
  zero_lt : 0 < u₀
  lt_one : u₀ < u₁
  lt_two : u₁ < u₂
  lt_three : u₂ < u₃
  lt_four : u₃ < u₄
  half_lt : 1 / 2 < u₃
  four_lt : A + B * u₄ < 0
  four_lt_one : u₄ < 1
  bottom : ∀ p : ℝ × ℝ, p.2 < u₂ → discPolar p₀ A B p ∈ roundHoledDisc c r ∧
    (∀ j, r j + η < ‖discPolar p₀ A B p - c j‖) ∧
    0 < fderiv ℝ h (discPolar p₀ A B p) (discPolar p₀ A B p - p₀)
  below : ∀ p : ℝ × ℝ, p.2 ≤ u₁ →
    u₁ < h (discPolar p₀ A B p) ∧ h (discPolar p₀ A B p) < t₀
  above : ∀ p : ℝ × ℝ, u₂ ≤ p.2 → discPolar p₀ A B p ∈ roundHoledDisc c r →
    t₀ < h (discPolar p₀ A B p)
  collar : ∀ p : ℝ × ℝ, u₃ ≤ p.2 → A + B * p.2 ≤ 0 → discPolar p₀ A B p ∈ roundHoledDisc c r ∧
    (∀ j, r j + η < ‖discPolar p₀ A B p - c j‖) ∧ T < h (discPolar p₀ A B p) ∧
    0 < fderiv ℝ h (discPolar p₀ A B p) (discPolar p₀ A B p - p₀)
  collar_mem : ∀ j, ∀ z ∈ closedBall (c j) (r j + η), r j ≤ ‖z - c j‖ →
    z ∈ roundHoledDisc c r ∧ T < h z
  hole_subset : ∀ j, closedBall (c j) (r j + η) ⊆ ball 0 1
  hole_disjoint : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i + η)) (closedBall (c j) (r j + η))
  contDiff_filling : ContDiff ℝ ∞ G
  filling_eq : ∀ z, (∀ j, r j + η < ‖z - c j‖) → G =ᶠ[𝓝 z] h
  filling_mem : ∀ j, ∀ z ∈ closedBall (c j) (r j + η), T < G z ∧ G z < 1
  filling_radial : ∀ j, ∀ z ∈ closedBall (c j) (r j + η), z ≠ c j →
    fderiv ℝ G z (z - c j) < 0
  filling_centre : ∀ j, fderiv ℝ G (c j) = 0 ∧
    ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ G) (c j) v v < 0
  filling_injective : Function.Injective fun j => G (c j)
  critical : ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 → z = p₀ ∨ h z ∈ Ioo t₀ T

/-- Points near a compact set inherit a property which is open. -/
theorem exists_pos_forall_dist_le_mem {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ δ > 0, ∀ z, ∀ w ∈ K, dist z w ≤ δ → z ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨δ, hδ, fun z w hw hd => hsub (mem_cthickening_of_dist_le z w δ K hw hd)⟩

/-- The collars of the boundary circles of a planar surface: the height is above `T₁`, increases
outwards along the rays from `p₀` near the unit circle and increases into the holes. -/
theorem IsPlanarEmbedding.exists_collars (hP : IsPlanarEmbedding c r f h) {p₀ : ℂ}
    (hp₀ : ‖p₀‖ < 1) {T₁ : ℝ} (hT₁ : T₁ < 1 / 2) :
    ∃ η > 0, η < 1 / 2 ∧
      (∀ z, 1 - η ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ p₀ ∧ T₁ < h z ∧ 0 < fderiv ℝ h z (z - p₀) ∧
        (∀ j, r j + η < ‖z - c j‖)) ∧
      (∀ j z, r j ≤ ‖z - c j‖ → ‖z - c j‖ ≤ r j + η → T₁ < h z ∧ fderiv ℝ h z (z - c j) < 0) ∧
      (∀ j, closedBall (c j) (r j + η) ⊆ ball 0 1) ∧
      ∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i + η)) (closedBall (c j) (r j + η)) := by
  have hh := hP.contDiff_height
  have hd : Continuous fun z => fderiv ℝ h z := hh.continuous_fderiv (by simp)
  -- the direction from `p₀` is outward at the unit circle
  have hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ h z (z - p₀) := by
    intro z hz
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have htan : fderiv ℝ h z (Complex.I * z) = 0 := by
      obtain ⟨t, rfl⟩ := exists_holeCircle_zero_eq (c := c) (r := r) hz
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
          (Complex.I * Complex.exp (t * Complex.I)) t := by
        refine (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
        simp [mul_comm]
      have h3 := ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h2).deriv
      have h4 : (h ∘ fun s : ℝ => Complex.exp (s * Complex.I)) = fun _ => 1 / 2 :=
        funext fun s => by simpa [holeCircle] using hP.apply_holeCircle 0 s
      rw [h4, deriv_const] at h3
      simpa [holeCircle] using h3.symm
    have hre : p₀.re * z.re + p₀.im * z.im < 1 := by
      have h5 : (p₀ * (starRingEnd ℂ) z).re ≤ ‖p₀ * (starRingEnd ℂ) z‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.norm_conj, h1, mul_one] at h5
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h5
      linarith
    have h6 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, h1, one_pow]
    have e : z - p₀ = (1 - (p₀.re * z.re + p₀.im * z.im)) • z +
        (p₀.re * z.im - p₀.im * z.re) • (Complex.I * z) := by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, smul_eq_mul]
      · linear_combination p₀.re * h6
      · linear_combination p₀.im * h6
    rw [e, map_add, map_smul, map_smul, htan, smul_zero, add_zero, smul_eq_mul]
    exact mul_pos (by linarith) (hP.outward_zero z hz)
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_forall_dist_le_mem (isCompact_sphere (0 : ℂ) 1)
    ((isOpen_lt continuous_const hh.continuous).inter
      ((isOpen_lt continuous_const (hd.clm_apply (continuous_id.sub continuous_const))).inter
        (isClosed_iUnion_of_finite fun j => isClosed_closedBall (x := c j) (ε := r j)).isOpen_compl))
    (U := {z | T₁ < h z} ∩ ({z | 0 < fderiv ℝ h z (z - p₀)} ∩ (⋃ j, closedBall (c j) (r j))ᶜ))
    fun z hz => ⟨by rw [mem_ofPred_eq, hP.eq_half (Or.inl hz)]; exact hT₁, hout z hz, fun hu => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hu
      exact (mem_sphere_zero_iff_norm.1 hz).not_lt (mem_ball_zero_iff.1 (hP.holed.subset j hj))⟩
  -- the collars of the holes
  have hhole : ∀ j, ∀ z ∈ sphere (c j) (r j), T₁ < h z ∧ fderiv ℝ h z (z - c j) < 0 :=
    fun j z hz => ⟨by rw [hP.eq_half (Or.inr ⟨j, hz⟩)]; exact hT₁, hP.outward_succ j z hz⟩
  choose δ hδ hδ' using fun j => exists_pos_forall_dist_le_mem (isCompact_sphere (c j) (r j))
    ((isOpen_lt continuous_const hh.continuous).inter
      (isOpen_lt (hd.clm_apply (continuous_id.sub continuous_const)) continuous_const))
    (U := {z | T₁ < h z} ∩ {z | fderiv ℝ h z (z - c j) < 0}) (hhole j)
  have hsub' : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, closedBall (c j) (r j + η) ⊆ ball 0 (1 - η) := by
    refine eventually_all.2 fun j => ?_
    have h1 : ‖c j‖ + r j < 1 := by
      by_contra hle
      rcases eq_or_ne (c j) 0 with h0 | h0
      · rw [h0, norm_zero, zero_add] at hle
        have := hP.holed.subset j (show ((r j : ℂ)) ∈ closedBall (c j) (r j) by
          simp [h0, abs_of_pos (hP.holed.pos j)])
        simp [abs_of_pos (hP.holed.pos j)] at this
        linarith
      · have h2 : 0 < ‖c j‖ := norm_pos_iff.2 h0
        have h3 : c j + (r j / ‖c j‖) • c j ∈ closedBall (c j) (r j) := by
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg (hP.holed.pos j).le h2.le), div_mul_cancel₀ _ h2.ne']
        have h4 := mem_ball_zero_iff.1 (hP.holed.subset j h3)
        rw [show c j + (r j / ‖c j‖) • c j = (1 + r j / ‖c j‖) • c j by rw [add_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by positivity [hP.holed.pos j]), add_mul, one_mul,
          div_mul_cancel₀ _ h2.ne'] at h4
        linarith
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < (1 - ‖c j‖ - r j) / 2 by
      linarith))] with η hη z hz
    rw [mem_ball_zero_iff]
    have := norm_le_insert' z (c j)
    rw [mem_closedBall_iff_norm] at hz
    linarith
  have hdisj : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (closedBall (c i) (r i + η)) (closedBall (c j) (r j + η)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_
    have h1 : r i + r j < dist (c i) (c j) := by
      by_contra hle
      obtain ⟨w, hw1, hw2⟩ := exists_dist_le_le (hP.holed.pos i).le (hP.holed.pos j).le
        (x := c i) (z := c j) (by linarith [not_lt.1 hle])
      exact Set.disjoint_left.1 (hP.holed.disjoint hij) (mem_closedBall'.2 hw1)
        (mem_closedBall.2 hw2)
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds
      (show (0 : ℝ) < (dist (c i) (c j) - r i - r j) / 2 by linarith))] with η hη
    exact closedBall_disjoint_closedBall (by linarith)
  have hpj : ∀ᶠ η in 𝓝[>] (0 : ℝ), (η ≤ δ₀ ∧ η < 1 / 2 ∧ η < 1 - ‖p₀‖) ∧ ∀ j, η ≤ δ j := by
    refine Filter.Eventually.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
      (eventually_all.2 fun j => Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_le_nhds (hδ j)))
    exact (eventually_le_nhds hδ₀).and ((gt_mem_nhds one_half_pos).and
      (gt_mem_nhds (sub_pos.2 hp₀)))
  obtain ⟨η, ⟨⟨hη0, hη1, hηp⟩, hηj⟩, hηsub, hηdisj, hηpos⟩ :=
    (hpj.and (hsub'.and (hdisj.and self_mem_nhdsWithin))).exists
  refine ⟨η, hηpos, hη1, fun z hz1 hz2 => ?_, fun j z hz1 hz2 => ?_,
    fun j => (hηsub j).trans (ball_subset_ball (by linarith [show (0 : ℝ) < η from hηpos])),
    hηdisj⟩
  · have hz0 : 0 < ‖z‖ := by linarith
    have hmem := hδ₀' z (‖z‖⁻¹ • z) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne'])
      (by
        rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul,
          inv_mul_cancel₀ hz0.ne', abs_le]
        constructor <;> linarith)
    refine ⟨fun he => ?_, hmem.1, hmem.2.1, fun j => ?_⟩
    · subst he
      linarith
    · by_contra hle
      have := mem_ball_zero_iff.1 (hηsub j (mem_closedBall_iff_norm.2 (not_lt.1 hle)))
      linarith
  · have hn : 0 < ‖z - c j‖ := lt_of_lt_of_le (hP.holed.pos j) hz1
    exact hδ' j z (c j + (r j / ‖z - c j‖) • (z - c j)) (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg (hP.holed.pos j).le hn.le), div_mul_cancel₀ _ hn.ne'])
      (by
        rw [dist_eq_norm, show z - (c j + (r j / ‖z - c j‖) • (z - c j)) =
            (1 - r j / ‖z - c j‖) • (z - c j) by rw [sub_smul, one_smul]; abel,
          norm_smul, Real.norm_eq_abs, ← abs_norm (z - c j), ← abs_mul, abs_norm, sub_mul, one_mul,
          div_mul_cancel₀ _ hn.ne', abs_of_nonneg (by linarith)]
        linarith [hηj j])

/-- A small ball about the lowest point, a level `t₀` just above the lowest value and a still
smaller ball on which the height is below it. -/
theorem IsPlanarMorse.exists_bottom (hM : IsPlanarMorse c r f h) {p₀ : ℂ}
    (hp₀ : p₀ ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j))
    (hmin : ∀ z ∈ roundHoledDisc c r, z ≠ p₀ → h p₀ < h z) {T : ℝ}
    (hcrit : ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 → h z < T) {U : Set ℂ}
    (hU : U ∈ 𝓝 p₀) :
    ∃ ρ ρ₁ t₀ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ 0 < ρ₁ ∧ (h p₀ < t₀ ∧ t₀ < T) ∧
      (∀ z ∈ ball p₀ ρ, z ∈ U ∧ z ∈ roundHoledDisc c r ∧
        (z ≠ p₀ → 0 < fderiv ℝ h z (z - p₀))) ∧
      (∀ z ∈ ball p₀ ρ₁, h z < t₀) ∧
      (∀ z ∈ roundHoledDisc c r, ρ / 4 * (1 - ‖p₀‖) ≤ ‖z - p₀‖ → t₀ < h z) ∧
      ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 → z = p₀ ∨ h z ∈ Ioo t₀ T := by
  have hp₀P := roundHoledDisc_inner_subset hp₀
  have hn₀ : ‖p₀‖ < 1 := mem_ball_zero_iff.1 hp₀.1
  have hloc : IsLocalMin h p₀ := by
    filter_upwards [isOpen_roundHoledDisc_inner.mem_nhds hp₀] with w hw
    rcases eq_or_ne w p₀ with rfl | hne
    · exact le_rfl
    · exact (hmin w (roundHoledDisc_inner_subset hw) hne).le
  obtain ⟨ρ₂, hρ₂, hrad⟩ := exists_pos_forall_radial hM.contDiff_height hloc
    (hM.nondegenerate p₀ hp₀P hloc.fderiv_eq_zero)
  have hpT : h p₀ < T := hcrit p₀ hp₀P hloc.fderiv_eq_zero
  obtain ⟨ρ', hρ', hball'⟩ : ∃ ρ' > 0, ∀ z ∈ ball p₀ ρ', z ∈ U ∧
      z ∈ roundHoledDisc c r ∧ (z ≠ p₀ → 0 < fderiv ℝ h z (z - p₀)) := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    filter_upwards [hU, isOpen_roundHoledDisc_inner.mem_nhds hp₀,
      ball_mem_nhds p₀ hρ₂] with z h1 h2 h4
    exact ⟨h1, roundHoledDisc_inner_subset h2, fun hne => hrad z h4 hne⟩
  set ρ := min ρ' 1 with hρdef
  have hρ : 0 < ρ := lt_min hρ' one_pos
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ, h p₀ < μ ∧
      ∀ z ∈ roundHoledDisc c r, ρ / 4 * (1 - ‖p₀‖) ≤ ‖z - p₀‖ → μ ≤ h z := by
    have hout : ∀ z, ρ / 4 * (1 - ‖p₀‖) ≤ ‖z - p₀‖ → z ∉ ball p₀ (ρ / 4 * (1 - ‖p₀‖)) :=
      fun z hd hb => absurd (mem_ball_iff_norm.1 hb) hd.not_gt
    rcases (roundHoledDisc c r \ ball p₀ (ρ / 4 * (1 - ‖p₀‖))).eq_empty_or_nonempty with h0 | h0
    · exact ⟨T, hpT, fun z hz hd => absurd (h0 ▸ ⟨hz, hout z hd⟩ : z ∈ (∅ : Set ℂ))
        (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hzmin⟩ := ((isCompact_roundHoledDisc c r).diff isOpen_ball).exists_isMinOn h0
        hM.contDiff_height.continuous.continuousOn
      refine ⟨h z₀, hmin z₀ hz₀.1 fun he => hz₀.2 ?_, fun z hz hd => hzmin ⟨hz, hout z hd⟩⟩
      rw [he]
      exact mem_ball_self (mul_pos (by positivity) (sub_pos.2 hn₀))
  obtain ⟨t₀, ht₁, ht₂⟩ := exists_between (lt_min hμ hpT)
  obtain ⟨ht₂μ, ht₂T⟩ := lt_min_iff.1 ht₂
  obtain ⟨ρ₁, hρ₁, hρ₁t⟩ := Metric.eventually_nhds_iff_ball.1
    (hM.contDiff_height.continuous.continuousAt.eventually (gt_mem_nhds ht₁))
  refine ⟨ρ, ρ₁, t₀, ⟨hρ, min_le_right _ _⟩, hρ₁, ⟨ht₁, ht₂T⟩,
    fun z hz => hball' z (ball_subset_ball (min_le_left _ _) hz), hρ₁t,
    fun z hz hd => ht₂μ.trans_le (hμle z hz hd), fun z hz h0 => ?_⟩
  by_cases hzp : z = p₀
  · exact Or.inl hzp
  refine Or.inr ⟨ht₂μ.trans_le (hμle z hz (not_lt.1 fun hlt => ?_)), hcrit z hz h0⟩
  have hzb : z ∈ ball p₀ ρ' := by
    rw [mem_ball_iff_norm]
    nlinarith [norm_nonneg p₀, min_le_left ρ' 1]
  have := (hball' z hzb).2.2 hzp
  simp [h0] at this

/-- **The constants of the polar coordinates.**  For `0 < u₁ < 1 / 2`, `0 < s₁ < s₂ ≤ 1 / 4` and
`0 < η < 1 / 2` there are constants and heights with the part below `u₁`, `u₂` within `2 s₁`,
`2 s₂` of the base point, the part above `u₂` at least `s₂ (1 - ‖p₀‖)` away from it, and the part
between `u₃ > 1 / 2` and the unit circle within `η` of the circle. -/
theorem exists_discPolar_cuts {p₀ : ℂ} (hn₀ : ‖p₀‖ < 1) {u₁ s₁ s₂ η : ℝ} (hu₁ : 0 < u₁)
    (hu₁' : u₁ < 1 / 2) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ ≤ 1 / 4) (hη : 0 < η)
    (hη' : η < 1 / 2) :
    ∃ A B u₂ u₃ u₄ : ℝ, 0 < B ∧ u₁ < u₂ ∧ u₂ < u₃ ∧ u₃ < u₄ ∧ 1 / 2 < u₃ ∧ A + B * u₄ < 0 ∧
      u₄ < 1 ∧
      (∀ p : ℝ × ℝ, p.2 ≤ u₁ → ‖discPolar p₀ A B p - p₀‖ ≤ 2 * s₁) ∧
      (∀ p : ℝ × ℝ, p.2 ≤ u₂ → ‖discPolar p₀ A B p - p₀‖ ≤ 2 * s₂) ∧
      (∀ p : ℝ × ℝ, u₂ ≤ p.2 → s₂ * (1 - ‖p₀‖) ≤ ‖discPolar p₀ A B p - p₀‖) ∧
      ∀ p : ℝ × ℝ, u₃ ≤ p.2 → A + B * p.2 ≤ 0 →
        1 - η ≤ ‖discPolar p₀ A B p‖ ∧ ‖discPolar p₀ A B p‖ ≤ 1 := by
  set L := η / 16 with hL
  set B := (L - Real.log s₁) / (1 - u₁) with hB
  set A := L - B with hA
  have hs₂0 : 0 < s₂ := hs₁.trans hs₁₂
  have hlog : Real.log s₁ ≤ -(1 / 2) := by
    linarith [Real.log_le_sub_one_of_pos hs₁]
  have hB0 : 1 / 2 ≤ B := by
    rw [hB, le_div_iff₀ (by linarith)]
    nlinarith
  have hBpos : 0 < B := by linarith
  have hAu₁ : A + B * u₁ = Real.log s₁ := by
    rw [hA, hB]
    field_simp [show (1 - u₁) ≠ 0 by linarith]
    ring
  have hsolve : ∀ x, A + B * ((x - A) / B) = x := fun x => by
    field_simp
    ring
  have hlt : ∀ {x u : ℝ}, u < (x - A) / B ↔ A + B * u < x := fun {x u} => by
    rw [lt_div_iff₀ hBpos]
    constructor <;> intro h1 <;> linarith
  have hle : ∀ {x u : ℝ}, u ≤ (x - A) / B → A + B * u ≤ x := fun {x u} hu => by
    rw [le_div_iff₀ hBpos] at hu
    linarith
  have hge : ∀ {x u : ℝ}, (x - A) / B ≤ u → x ≤ A + B * u := fun {x u} hu => by
    rw [div_le_iff₀ hBpos] at hu
    linarith
  have hlog2 : Real.log s₂ < -(η / 4) := by
    linarith [Real.log_le_sub_one_of_pos hs₂0]
  have hdist : ∀ p : ℝ × ℝ, ‖discPolar p₀ A B p - p₀‖ ≤ 2 * Real.exp (A + B * p.2) ∧
      Real.exp (A + B * p.2) * (1 - ‖p₀‖) ≤ ‖discPolar p₀ A B p - p₀‖ := fun p => by
    have h1 : ‖Complex.exp (p.1 * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [discPolar, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ⟨?_, ?_⟩
    · have h2 := norm_sub_le (Complex.exp (p.1 * Complex.I)) p₀
      nlinarith [Real.exp_pos (A + B * p.2)]
    · have h2 := norm_sub_norm_le (Complex.exp (p.1 * Complex.I)) p₀
      nlinarith [Real.exp_pos (A + B * p.2)]
  refine ⟨A, B, (Real.log s₂ - A) / B, (-(η / 4) - A) / B, (-(η / 8) - A) / B, hBpos,
    hlt.2 (by rw [hAu₁]; exact Real.log_lt_log hs₁ hs₁₂),
    (div_lt_div_iff_of_pos_right hBpos).2 (by linarith),
    (div_lt_div_iff_of_pos_right hBpos).2 (by linarith), hlt.2 (by rw [hA, hL]; linarith),
    by rw [hsolve]; linarith, by rw [div_lt_iff₀ hBpos, hA]; linarith,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp hp0 => ⟨?_, ?_⟩⟩
  · have h1 : A + B * p.2 ≤ Real.log s₁ := by
      rw [← hAu₁]
      linarith [mul_le_mul_of_nonneg_left hp hBpos.le]
    rw [← Real.exp_log hs₁]
    linarith [(hdist p).1, Real.exp_le_exp.2 h1]
  · rw [← Real.exp_log hs₂0]
    linarith [(hdist p).1, Real.exp_le_exp.2 (hle hp)]
  · refine le_trans ?_ (hdist p).2
    rw [← Real.exp_log hs₂0]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hge hp)) (sub_nonneg.2 hn₀.le)
  · have h2 : -(η / 4) ≤ A + B * p.2 := hge hp
    have hs1 : 1 - η / 4 ≤ Real.exp (A + B * p.2) := by
      linarith [Real.add_one_le_exp (A + B * p.2)]
    have hs0 : Real.exp (A + B * p.2) ≤ 1 := Real.exp_le_one_iff.2 hp0
    have e : discPolar p₀ A B p = Complex.exp (p.1 * Complex.I) -
        (1 - Real.exp (A + B * p.2)) • (Complex.exp (p.1 * Complex.I) - p₀) := by
      simp only [discPolar, sub_smul, one_smul]
      abel
    have h3 := norm_sub_norm_le (Complex.exp (p.1 * Complex.I))
      ((1 - Real.exp (A + B * p.2)) • (Complex.exp (p.1 * Complex.I) - p₀))
    rw [← e, norm_smul, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I] at h3
    have h4 := norm_sub_le (Complex.exp (p.1 * Complex.I)) p₀
    rw [Complex.norm_exp_ofReal_mul_I] at h4
    nlinarith [norm_nonneg (Complex.exp (p.1 * Complex.I) - p₀)]
  · rcases hp0.eq_or_lt with h0 | h0
    · simp [discPolar, h0, Complex.norm_exp_ofReal_mul_I]
    · exact ((norm_discPolar_lt_one_iff hn₀ p).2 h0).le

/-- **The cuts exist.**  For a planar surface with Morse height, a level `T < 1 / 2` above its
critical values and a neighbourhood `U` of its lowest point there are strip cuts based at the
lowest point whose part below `u₂` lies over `U`. -/
theorem IsPlanarMorse.exists_stripCuts (hM : IsPlanarMorse c r f h) {p₀ : ℂ}
    (hp₀ : p₀ ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j))
    (hmin : ∀ z ∈ roundHoledDisc c r, z ≠ p₀ → h p₀ < h z) {T : ℝ} (hT : T < 1 / 2)
    (hcrit : ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 → h z < T) {U : Set ℂ}
    (hU : U ∈ 𝓝 p₀) :
    ∃ D : StripCuts c r h T, D.p₀ = p₀ ∧ ∀ p : ℝ × ℝ, p.2 < D.u₂ →
      discPolar D.p₀ D.A D.B p ∈ U := by
  have hP := hM.toIsPlanarEmbedding
  have hp₀P := roundHoledDisc_inner_subset hp₀
  have hn₀ : ‖p₀‖ < 1 := mem_ball_zero_iff.1 hp₀.1
  have hhp : 0 < h p₀ := hM.height_pos p₀ hp₀P
  have hpT : h p₀ < T := hcrit p₀ hp₀P (IsLocalMin.fderiv_eq_zero (by
    filter_upwards [isOpen_roundHoledDisc_inner.mem_nhds hp₀] with w hw
    rcases eq_or_ne w p₀ with rfl | hne
    · exact le_rfl
    · exact (hmin w (roundHoledDisc_inner_subset hw) hne).le))
  obtain ⟨η, hη, hη1, houter, hholes, hsub, hdisj⟩ := hP.exists_collars hn₀ hT
  have hhole : ∀ j z, r j ≤ ‖z - c j‖ → ‖z - c j‖ ≤ r j + η → z ∈ roundHoledDisc c r := by
    intro j z hz1 hz2
    rw [mem_roundHoledDisc_iff]
    refine ⟨(mem_ball_zero_iff.1 (hsub j (mem_closedBall_iff_norm.2 hz2))).le, fun i => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · exact hz1
    · by_contra hlt
      exact Set.disjoint_left.1 (hdisj i j hij)
        (mem_closedBall_iff_norm.2 (by linarith [not_le.1 hlt])) (mem_closedBall_iff_norm.2 hz2)
  have hfar : ∀ z ∈ roundHoledDisc c r, h z < T → ∀ j, r j + η < ‖z - c j‖ := fun z hz hzT j => by
    by_contra hle
    exact lt_irrefl T
      ((hholes j z ((mem_roundHoledDisc_iff.1 hz).2 j) (not_lt.1 hle)).1.trans hzT)
  have hr1 : ∀ j, r j + η < 1 := fun j => by
    have hpos : 0 < r j + η := by linarith [hM.holed.pos j]
    have hmem : ∀ x : ℝ, |x| = r j + η → c j + (x : ℂ) ∈ closedBall (c j) (r j + η) := fun x hx => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hx]
    have h1 := mem_ball_zero_iff.1 (hsub j (hmem (r j + η) (abs_of_pos hpos)))
    have h2 := mem_ball_zero_iff.1 (hsub j (hmem (-(r j + η)) (by rw [abs_neg, abs_of_pos hpos])))
    have h3 := norm_sub_le (c j + ((r j + η : ℝ) : ℂ)) (c j + ((-(r j + η) : ℝ) : ℂ))
    rw [show c j + ((r j + η : ℝ) : ℂ) - (c j + ((-(r j + η) : ℝ) : ℂ)) =
      ((2 * (r j + η) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h3
    linarith
  obtain ⟨G, hG, hGfar, hGmem, hGrad, hGcen, hGinj⟩ := exists_holeFilling hM.contDiff_height hη
    (fun j => (hM.holed.pos j).le) hr1 hT hdisj fun j z hz1 hz2 =>
      ⟨(hholes j z hz1 hz2).2, (hholes j z hz1 hz2).1, hP.le_half (hhole j z hz1 hz2)⟩
  -- the neighbourhood is shrunk to keep away from the collars
  obtain ⟨ρ, ρ₁, t₀, ⟨hρ, hρ1⟩, hρ₁, ⟨ht₀, ht₀T⟩, hball, hlow, habove, hcrit'⟩ :=
    hM.exists_bottom hp₀ hmin hcrit (inter_mem hU
      (hM.contDiff_height.continuous.continuousAt.eventually (gt_mem_nhds hpT)))
  obtain ⟨A, B, u₂, u₃, u₄, hB, h12, h23, h34, h3, h4, h41, hd₁, hd₂, hd₂', hd₃⟩ :=
    exists_discPolar_cuts hn₀ (u₁ := h p₀ / 2) (s₁ := min (ρ / 8) (ρ₁ / 4)) (s₂ := ρ / 4)
      (half_pos hhp) (by linarith) (lt_min (by linarith) (by linarith))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith) hη hη1
  have hmem : ∀ p : ℝ × ℝ, p.2 ≤ u₂ → discPolar p₀ A B p ∈ ball p₀ ρ := fun p hp =>
    mem_ball_iff_norm.2 (lt_of_le_of_lt (hd₂ p hp) (by linarith))
  refine ⟨{
    p₀ := p₀, A := A, B := B, t₀ := t₀, u₀ := h p₀ / 4, u₁ := h p₀ / 2
    u₂ := u₂, u₃ := u₃, u₄ := u₄, η := η, G := G
    norm_lt := hn₀, speed_pos := hB, eta_pos := hη
    level_pos := hhp.trans ht₀, level_lt := ht₀T, level_lt_half := hT
    zero_lt := div_pos hhp four_pos
    lt_one := by linarith
    lt_two := h12, lt_three := h23, lt_four := h34
    half_lt := h3, four_lt := h4, four_lt_one := h41
    bottom := fun p hp => ?_
    below := fun p hp => ⟨?_, hlow _ ?_⟩
    above := fun p hp hm => habove _ hm (hd₂' p hp)
    collar := fun p hp hp0 => ?_
    collar_mem := fun j z hz hz1 => ⟨hhole j z hz1 (mem_closedBall_iff_norm.1 hz),
      (hholes j z hz1 (mem_closedBall_iff_norm.1 hz)).1⟩
    hole_subset := hsub
    hole_disjoint := hdisj
    contDiff_filling := hG
    filling_eq := hGfar
    filling_mem := hGmem
    filling_radial := hGrad
    filling_centre := fun j => (hGcen j).2
    filling_injective := hGinj
    critical := hcrit' }, rfl, fun p hp => (hball _ (hmem p hp.le)).1.1⟩
  · obtain ⟨⟨-, hzT⟩, hin, hr⟩ := hball _ (hmem p hp.le)
    exact ⟨hin, hfar _ hin hzT, hr (discPolar_ne hn₀ p)⟩
  · linarith [hmin _ (hball _ (hmem p (hp.trans h12.le))).2.1 (discPolar_ne hn₀ p)]
  · exact mem_ball_iff_norm.2 (lt_of_le_of_lt (hd₁ p hp)
      (by linarith [min_le_right (ρ / 8) (ρ₁ / 4)]))
  · obtain ⟨hge, hle⟩ := hd₃ p hp hp0
    obtain ⟨-, hTh, hr, hfar'⟩ := houter _ hge hle
    exact ⟨mem_roundHoledDisc_iff.2 ⟨hle, fun j => by linarith [hfar' j]⟩, hfar', hTh, hr⟩

end Kirby.ExoticTrace
