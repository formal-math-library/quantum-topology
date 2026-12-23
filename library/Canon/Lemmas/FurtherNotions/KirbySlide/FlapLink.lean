/-
How a framed link meets the annulus along a band with a flap.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherNotions.KirbySlide.Flap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A framed link on the annulus with a flap

The framed link consists of a band `k` and of other components `C`, which run straight through the
box at finitely many places.  On the annulus along the thinner band one sees the ring of this band
and one strand of `C`, and the annulus covers the whole piece of that strand in a thin slice of the
box.

## Main results

* `FurtherNotions.KirbySlide.flapMap_mem_thinBand_iff`, `FurtherNotions.KirbySlide.flapMap_mem_iff`: the
  points of the annulus on the link.
* `FurtherNotions.KirbySlide.image_ring`: the ring is the thinner band.
* `FurtherNotions.KirbySlide.exists_flapMap_eq`, `FurtherNotions.KirbySlide.abs_re_le_of_flapMap_eq`: the
  strand in the slice.
-/

open Set Function Real Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-! ### The two parameters -/

/-- Outside the open unit disc the height has absolute value at most `1` exactly in the disc of
radius `2`. -/
theorem abs_height_le_one_iff {z : ℂ} (h1 : 1 ≤ ‖z‖) : |height z| ≤ 1 ↔ ‖z‖ ≤ 2 := by
  have h0 : 0 < ‖z‖ := by linarith
  have key : ∀ r r' : ℝ, 0 < r → r ≤ r' → profile r ≤ profile r' := fun r r' hr h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (profile_lt_profile hr h).le
  constructor
  · intro h
    by_contra h2
    have h3 := profile_lt_profile two_pos (not_le.1 h2)
    rw [profile_two] at h3
    obtain h4 | h4 := le_or_gt (-z.im) (5 / 2)
    · rw [height_of_neg_im_le h4] at h
      exact h3.not_ge ((le_abs_self _).trans h)
    · exact (h3.trans_le (height_mem_Icc h4).1).not_ge ((le_abs_self _).trans h)
  · intro h
    rw [height_of_neg_im_le (by linarith [neg_im_le_norm z]), abs_le, ← profile_two]
    exact ⟨by rw [profile_two, ← profile_one]; exact key _ _ one_pos h1, key _ _ h0 h⟩

/-- The height lies between `7 / 2` and `9 / 2` exactly on the horizontal strip
`|im z + 4| ≤ 1 / 2`. -/
theorem height_mem_Icc_iff {z : ℂ} :
    height z ∈ Icc (7 / 2 : ℝ) (9 / 2) ↔ |z.im + 4| ≤ 1 / 2 := by
  rw [abs_le]
  obtain h1 | h1 := le_or_gt 3 (-z.im)
  · rw [height_of_three_le h1]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  · have h2 : height z < 3 := by
      obtain h3 | h3 := le_or_gt (-z.im) (5 / 2)
      · rw [height_of_neg_im_le h3]
        obtain h4 | h4 := (norm_nonneg z).eq_or_lt
        · norm_num [← h4, profile]
        · linarith [profile_lt h4]
      · exact (height_mem_Icc h3).2.trans_lt h1
    constructor <;> rintro ⟨h3, h4⟩ <;> linarith

variable {δ : ℝ}

/-- Every pair of parameters of the band is taken on the ring. -/
theorem exists_turn_height (δ s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ height z = t ∧ ∃ n : ℤ, turn δ z = s + n := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ : t ∈ profile '' Icc 1 2 := by
    refine intermediate_value_Icc one_le_two (fun r hr => ?_) ?_
    · exact (contDiffAt_profile (by linarith [hr.1] : r ≠ 0)).continuousAt.continuousWithinAt
    · rw [profile_one, profile_two]
      exact ⟨h1, h2⟩
  obtain ⟨x, hx⟩ := SmoothReparam.surjective_of_add_one (Skein.contDiff_lateParam δ).continuous
    (Skein.lateParam_add_one δ) (s - δ / 2)
  set z : ℂ := ρ * Complex.exp ((2 * π * x : ℝ) * Complex.I) with hz
  have hn : ‖z‖ = ρ := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg]
    linarith
  have h3 : (Complex.arg z : Real.Angle) = (2 * π * x : ℝ) := by
    rw [hz, Complex.arg_real_mul _ (by linarith), Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h3
  obtain ⟨n, hn'⟩ := h3
  refine ⟨z, hn.symm ▸ hρ1, hn.symm ▸ hρ2, ?_, n, ?_⟩
  · rw [height_of_neg_im_le (by linarith [neg_im_le_norm z]), hn, hρ]
  · have e : Complex.arg z / (2 * π) = x + n := by
      rw [div_eq_iff (by positivity)]
      linarith
    rw [turn, e, lateParam_add_int, hx]
    ring

/-- Points whose first parameter is small lie in a narrow sector. -/
theorem abs_re_le_of_abs_turn_lt (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {z : ℂ} (hz : |turn δ z| < δ / 16) :
    z.im < 0 ∧ |z.re| ≤ -z.im / 2 := by
  have h2 : z.im < 0 := by
    by_contra h2
    have h3 : 0 ≤ Complex.arg z / (2 * π) :=
      div_nonneg (Complex.arg_nonneg_iff.2 (not_lt.1 h2)) (by positivity)
    have h4 := (Skein.strictMono_lateParam h0 h1).monotone h3
    rw [Skein.lateParam_zero] at h4
    have h5 := (le_abs_self _).trans_lt hz
    rw [turn] at h5
    linarith
  refine ⟨h2, ?_⟩
  rw [turn_of_im_neg δ h2] at hz
  set θ := Complex.arg z + π / 2 with hθ
  have h3 : |θ| < 1 / 4 := by
    have e : δ / 2 + δ * Complex.arg z / π = δ * θ / π := by
      rw [hθ]
      field_simp
      ring
    rw [e, abs_div, abs_mul, abs_of_pos h0, abs_of_pos pi_pos, div_lt_iff₀ pi_pos] at hz
    have h4 : |θ| < π / 16 := by
      by_contra h5
      nlinarith [not_lt.1 h5]
    linarith [pi_le_four]
  have h4 : Complex.arg z = θ - π / 2 := by rw [hθ]; ring
  have h5 : z.re = ‖z‖ * sin θ := by
    rw [← Complex.norm_mul_cos_arg, h4, cos_sub_pi_div_two]
  have h6 : -z.im = ‖z‖ * cos θ := by
    rw [← Complex.norm_mul_sin_arg, h4, sin_sub_pi_div_two]
    ring
  have h7 : |sin θ| ≤ |θ| := by simpa using abs_sin_sub_sin_le θ 0
  have h8 := one_sub_sq_div_two_le_cos (x := θ)
  have h9 : θ ^ 2 < (1 / 4) ^ 2 := sq_lt_sq' (abs_lt.1 h3).1 (abs_lt.1 h3).2
  rw [h6, h5, abs_mul, abs_of_nonneg (norm_nonneg z), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)

/-- Every pair of parameters of the strand is taken when the first one is small. -/
theorem exists_turn_eq_height_eq (h0 : 0 < δ) {s t : ℝ} (hs : |s| < δ / 16)
    (ht : t ∈ Icc (7 / 2 : ℝ) (9 / 2)) :
    ∃ z : ℂ, z.im < 0 ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < 7 ∧ turn δ z = s ∧ height z = t := by
  set θ := π * s / δ with hθ
  have h3 : |θ| < 1 / 4 := by
    rw [hθ, abs_div, abs_mul, abs_of_pos h0, abs_of_pos pi_pos, div_lt_iff₀ h0]
    nlinarith [pi_le_four, pi_pos]
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  have h8 := one_sub_sq_div_two_le_cos (x := θ)
  have h9 : θ ^ 2 < (1 / 4) ^ 2 := sq_lt_sq' h4 h5
  have h10 : 9 / 10 < cos θ := by linarith
  have h11 : 0 < t / cos θ := div_pos (by linarith [ht.1]) (by linarith)
  set z : ℂ := (t / cos θ : ℝ) *
    (Complex.cos (θ - π / 2 : ℝ) + Complex.sin (θ - π / 2 : ℝ) * Complex.I) with hz
  have harg : Complex.arg z = θ - π / 2 :=
    Complex.arg_mul_cos_add_sin_mul_I h11 ⟨by linarith [two_le_pi], by linarith [two_le_pi]⟩
  have him : z.im = -t := by
    rw [hz, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sin_sub_pi_div_two, Complex.im_ofReal_mul,
      Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    field_simp
    ring
  have hn : ‖z‖ = t / cos θ := by
    rw [hz, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
      norm_of_nonneg h11.le]
  have him' : z.im < 0 := by linarith [ht.1]
  refine ⟨z, him', by linarith [neg_im_le_norm z, ht.1], ?_, ?_, ?_⟩
  · rw [hn, div_lt_iff₀ (by linarith)]
    linarith [ht.2]
  · rw [turn_of_im_neg δ him', harg, hθ]
    field_simp
    ring
  · rw [height_of_three_le (by linarith [ht.1]), him, neg_neg]

/-! ### The link on the annulus -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {q : (ℝ × ℝ) × ℝ → M} {J : Set ℝ}
  {r h d w c : ℝ} {k : ℝ × ℝ → M} {γ : ℝ → ℝ × ℝ}

/-- The annulus meets the thinner band in its ring. -/
theorem flapMap_mem_thinBand_iff (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ < 8) :
    flapMap q k γ c (h / c) z ∈ bandSet (thinBand (1 / 4) fun _ : Fin 1 => k) ↔ ‖z‖ ≤ 2 := by
  rw [← abs_height_le_one_iff h1]
  constructor
  · rintro ⟨i, s, t, ht, e⟩
    rw [thinBand_apply] at e
    obtain ⟨n, -, h3⟩ := exists_int_of_eq_flapMap hq hk hγ (by linarith) h2 (t := 1 / 4 * t)
      (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith) e
    rwa [← mul_left_cancel₀ (by norm_num) h3]
  · intro h3
    refine ⟨0, turn (h / c) z, height z, h3, ?_⟩
    rw [thinBand_apply, flapMap, if_pos (by linarith [(abs_le.1 h3).2])]

/-- The ring of the annulus is the thinner band. -/
theorem image_ring (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) : flapMap q k γ c (h / c) '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} =
      bandSet (thinBand (1 / 4) fun _ : Fin 1 => k) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (flapMap_mem_thinBand_iff hq hk hγ hz.1 (by linarith [hz.2])).2 hz.2
  · rintro _ ⟨i, s, t, ht, rfl⟩
    obtain ⟨z, h1, h2, h3, n, h4⟩ := exists_turn_height (h / c) s ht
    refine ⟨z, ⟨h1, h2⟩, ?_⟩
    rw [flapMap, if_pos (by linarith [(abs_le.1 ht).2]), h3, h4, thinBand_apply,
      apply_add_int_of_periodic (hk.isBandFamily.2.1 0)]

variable {C : Set M} {D : Finset ℝ} {ε b : ℝ} {τ : ℝ → ℝ}

/-- The annulus meets the other components in a strand. -/
theorem flapMap_mem_iff (hk : IsThrough q J r h d w c k) (hγ : IsReach J r d w γ)
    (hD : Reaches D ε b τ γ) (hC : ∀ p ∈ box J r h, q p ∈ C ↔ p.1.1 ∈ D ∧ |p.1.2| ≤ ε)
    (hCk : Disjoint C (bandSet fun _ : Fin 1 => k)) {z : ℂ} (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8) :
    flapMap q k γ c (h / c) z ∈ C ↔ |z.im + 4| ≤ 1 / 2 := by
  have h3 := height_mem_Ioo h1 h2
  rw [← height_mem_Icc_iff]
  obtain h4 | h4 := le_or_gt (height z) 2
  · rw [flapMap, if_pos h4]
    exact ⟨fun h5 => (disjoint_left.1 hCk h5 ⟨0, _, _, abs_le.2 ⟨by linarith [h3.1], by linarith⟩,
      rfl⟩).elim, fun h5 => by linarith [h5.1]⟩
  · have h5 := im_neg_of_two_le_height h4.le
    rw [hk.flapMap_of_im_neg hγ h5 h3.1, hC _ (hk.mem_box hγ h5 h3.1), ← hD.mem_Icc_iff]
    exact and_congr_left' ⟨hD.eq_of_mem _ h3.1, fun h => h ▸ hD.mem⟩

/-- Near a point of the annulus the strand lies on the annulus. -/
theorem eventually_mem_image (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) (hD : Reaches D ε b τ γ) (hCcl : IsClosed C)
    (hC : ∀ p ∈ box J r h, q p ∈ C ↔ p.1.1 ∈ D ∧ |p.1.2| ≤ ε)
    (hCk : Disjoint C (bandSet fun _ : Fin 1 => k)) {z : ℂ} (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8)
    {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    ∀ᶠ x in 𝓝 (flapMap q k γ c (h / c) z), x ∈ C → x ∈ flapMap q k γ c (h / c) '' N := by
  by_cases hz : flapMap q k γ c (h / c) z ∈ C
  swap
  · filter_upwards [hCcl.isOpen_compl.mem_nhds hz] with x hx hx'
    exact (hx hx').elim
  rw [flapMap_mem_iff hk hγ hD hC hCk h1 h2] at hz
  have hz' := height_mem_Icc_iff.2 hz
  have h3 : z.im < 0 := by linarith [(abs_le.1 hz).2]
  have h4 := hk.mem_box hγ h3 (show -2 < height z by linarith [hz'.1])
  obtain ⟨h5, h6⟩ := (hD.mem_Icc_iff _).2 hz'
  rw [hk.flapMap_of_im_neg hγ h3 (by linarith [hz'.1]),
    ← (hq.isLocalDiffeomorphAt _ h4).map_nhds_eq', Filter.eventually_map]
  have h7 : τ (γ (height z)).2 = height z :=
    hγ.injective ((hD.eq _ h6).trans (Prod.ext h5.symm rfl))
  have h8 : Filter.Tendsto (fun p : (ℝ × ℝ) × ℝ => (p.2 / c, τ p.1.2))
      (𝓝 (γ (height z), c * turn (h / c) z)) (𝓝 (turn (h / c) z, height z)) := by
    have h9 := hD.continuousAt _ h6
    have h10 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => (p.2 / c, τ p.1.2))
        (γ (height z), c * turn (h / c) z) :=
      (continuousAt_snd.div_const c).prodMk
        (ContinuousAt.comp (f := fun p : (ℝ × ℝ) × ℝ => p.1.2) h9 continuousAt_fst.snd)
    simpa only [ContinuousAt, h7, mul_div_cancel_left₀ _ hk.speed_pos.ne'] using h10
  have h9 : {z : ℂ | z.im < 0 ∧ -2 < height z ∧ z ∈ N} ∈ 𝓝 z := by
    filter_upwards [hN, Complex.continuous_im.continuousAt.eventually_mem (Iio_mem_nhds h3),
      (contDiffAt_height (norm_pos_iff.1 (by linarith))).continuousAt.eventually_mem
        (Ioi_mem_nhds (show -2 < height z by linarith [hz'.1]))] with y hy hy' hy''
    exact ⟨hy', hy'', hy⟩
  have h10 := Filter.image_mem_map (m := fun z => (turn (h / c) z, height z)) h9
  rw [map_nhds_turn_height hk.window_pos hk.window_le h3] at h10
  have h11 : ∀ᶠ p in 𝓝 (γ (height z), c * turn (h / c) z), p.1.1 ∈ D → p.1.1 = b := by
    have h12 : IsClosed ((D.erase b : Finset ℝ) : Set ℝ) := (D.erase b).finite_toSet.isClosed
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually_mem
      (h12.isOpen_compl.mem_nhds (by simp [h5]))] with p hp hp'
    by_contra hne
    exact hp (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hp'⟩))
  filter_upwards [h8 h10, h11, (hq.isOpen_box).mem_nhds h4] with p hp hp' hp'' hpC
  obtain ⟨y, ⟨hy1, hy2, hyN⟩, hy3⟩ := hp
  obtain ⟨h13, h14⟩ := (hC p hp'').1 hpC
  obtain ⟨h15, h16⟩ := Prod.mk.inj hy3
  refine ⟨y, hyN, ?_⟩
  rw [hk.flapMap_of_im_neg hγ hy1 hy2, h15, h16, hD.eq _ h14, ← hp' h13,
    mul_div_cancel₀ _ hk.speed_pos.ne']

/-- The annulus lies in the box and in the band. -/
theorem flapMap_mem_union (hk : IsThrough q J r h d w c k) (hγ : IsReach J r d w γ) {z : ℂ}
    (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8) :
    flapMap q k γ c (h / c) z ∈ q '' box J r h ∪ bandSet fun _ : Fin 1 => k := by
  have h3 := height_mem_Ioo h1 h2
  obtain h4 | h4 := le_or_gt (height z) 2
  · rw [flapMap, if_pos h4]
    exact Or.inr ⟨0, _, _, abs_le.2 ⟨by linarith [h3.1], by linarith⟩, rfl⟩
  · have h5 := im_neg_of_two_le_height h4.le
    rw [hk.flapMap_of_im_neg hγ h5 h3.1]
    exact Or.inl (mem_image_of_mem q (hk.mem_box hγ h5 h3.1))

/-- The annulus covers the strand in the slice `|z| < h / 16` of the box. -/
theorem exists_flapMap_eq (hk : IsThrough q J r h d w c k) (hγ : IsReach J r d w γ) {t u : ℝ}
    (ht : t ∈ Icc (7 / 2 : ℝ) (9 / 2)) (hu : |u| < h / 16) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ < 7 ∧ flapMap q k γ c (h / c) z = q (γ t, u) := by
  have h1 := hk.speed_pos
  obtain ⟨z, h2, h3, h4, h5, h6⟩ := exists_turn_eq_height_eq hk.window_pos (s := u / c) (by
    rw [abs_div, abs_of_pos h1, div_div, mul_comm c, ← div_div]
    exact div_lt_div_of_pos_right hu h1) ht
  exact ⟨z, h3, h4, by rw [hk.flapMap_of_im_neg hγ h2 (by linarith [ht.1]), h5, h6,
    mul_div_cancel₀ _ h1.ne']⟩

/-- The first parameter of a point lies in the period from `-δ / 2` to `1 - δ / 2`. -/
theorem turn_mem_Ioc (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) (z : ℂ) :
    turn δ z ∈ Ioc (-(δ / 2)) (1 - δ / 2) := by
  have h2 := Skein.strictMono_lateParam h0 h1
  have h3 := Skein.lateParam_half δ
  have h4 := Skein.lateParam_add_one δ (-(1 / 2))
  rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, h3] at h4
  have h5 : -(1 / 2) < Complex.arg z / (2 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [Complex.neg_pi_lt_arg z]
  have h6 : Complex.arg z / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Complex.arg_le_pi z]
  have h7 := h2 h5
  have h8 := h2.monotone h6
  rw [turn]
  constructor <;> linarith

/-- The part of the annulus in the slice `|z| < h / 16` of the box lies in a narrow sector. -/
theorem abs_re_le_of_flapMap_eq (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) {z : ℂ} (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ box J r (h / 16)) (e : flapMap q k γ c (h / c) z = q p) : |z.re| ≤ -z.im / 2 := by
  have h3 := height_mem_Ioo h1 h2
  have hc := hk.speed_pos
  have h4 := hk.pos
  have hp' : p ∈ box J r h := ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have key : ∀ x : ℝ, c * x = p.2 → |x| < h / c / 16 := fun x hx => by
    have h5 : |c * x| < h / 16 := hx ▸ abs_lt.2 hp.2
    rw [abs_mul, abs_of_pos hc] at h5
    rw [div_right_comm, lt_div_iff₀ hc]
    linarith
  refine (abs_re_le_of_abs_turn_lt hk.window_pos hk.window_le ?_).2
  obtain h5 | h5 := le_or_gt (height z) 2
  · have ht : |1 / 4 * height z| ≤ 1 := abs_le.2 ⟨by linarith [h3.1], by linarith⟩
    rw [flapMap, if_pos h5] at e
    obtain ⟨n, hn⟩ := hk.exists_int _ _ ht ⟨p, hp', e.symm⟩
    have h6 := apply_add_int_of_periodic (hk.isBandFamily.2.1 0) n (turn (h / c) z - n)
      (1 / 4 * height z)
    rw [sub_add_cancel, e, hk.eq _ _ hn ht] at h6
    have h7 := key _ (congrArg Prod.snd (hq.injOn hp' (hk.band_mem_box hn ht) h6)).symm
    obtain ⟨h8, h9⟩ := turn_mem_Ioc hk.window_pos hk.window_le z
    obtain ⟨h10, h11⟩ := abs_lt.1 h7
    have h12 := hk.window_pos
    have h13 : (-1 : ℝ) < n := by linarith [hk.window_le]
    have h14 : (n : ℝ) < 1 := by linarith
    have h15 : (-1 : ℤ) < n := by exact_mod_cast h13
    have h16 : n < 1 := by exact_mod_cast h14
    rwa [show n = 0 by omega, Int.cast_zero, sub_zero] at h7
  · have h6 := im_neg_of_two_le_height h5.le
    rw [hk.flapMap_of_im_neg hγ h6 h3.1] at e
    exact key _ (congrArg Prod.snd (hq.injOn (hk.mem_box hγ h6 h3.1) hp' e))

end FurtherNotions.KirbySlide

end
