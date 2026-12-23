/-
The boundary map of a coarsely bi-Lipschitz map of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.LineLimit
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The boundary map of a quasi-isometry

A coarsely bi-Lipschitz map `F` of the upper half-space that comes within bounded distance of every
point, composed with a suitable isometry, extends to the boundary hyperplane as a bijective
quasisymmetric map fixing infinity.

* `Hyperbolic.HalfSpaceModel.IsCoarseBilipschitz`: the hypothesis.
* `Hyperbolic.HalfSpaceModel.BoundaryData`: a map with its boundary map and their properties.
* `Hyperbolic.HalfSpaceModel.exists_boundaryData`: the extension theorem.
-/

open Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- `F` changes distances at most by the factor `L` and the constant `C`. -/
structure IsCoarseBilipschitz (L C : ℝ) (F : HalfSpaceModel n → HalfSpaceModel n) : Prop where
  one_le : 1 ≤ L
  nonneg : 0 ≤ C
  upper : ∀ p q, dist (F p) (F q) ≤ L * dist p q + C
  lower : ∀ p q, dist p q / L - C ≤ dist (F p) (F q)

/-- The point over `a` at the height `exp i`. -/
def sample (a : EuclideanSpace ℝ (Fin n)) (i : ℤ) : HalfSpaceModel n :=
  mk' a (exp i) (exp_pos _)

@[simp] theorem height_sample (a : EuclideanSpace ℝ (Fin n)) (i : ℤ) : (sample a i).height = exp i
    := height_mk' _ _ _

theorem cosh_dist_vertical (a : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    cosh (dist (mk' a r hr) (mk' a s hs)) = cosh (log r - log s) := by
  rw [cosh_dist_horiz, cosh_eq, exp_neg, exp_sub, exp_log hr, exp_log hs]
  simp only [horiz_mk', height_mk', sub_self, norm_zero]
  field_simp
  ring

theorem dist_vertical (a : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    dist (mk' a r hr) (mk' a s hs) = |log r - log s| := by
  have h := cosh_dist_vertical a hr hs
  rw [← cosh_abs (log r - log s)] at h
  exact (cosh_strictMonoOn.eq_iff_eq (Set.mem_Ici.2 dist_nonneg)
    (Set.mem_Ici.2 (abs_nonneg _))).1 h

theorem dist_sample (a : EuclideanSpace ℝ (Fin n)) (i j : ℤ) :
    dist (sample a i) (sample a j) = |(i : ℝ) - j| := by
  rw [sample, sample, dist_vertical, log_exp, log_exp]

theorem dist_horizontal_le_one (a b : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (h : ‖a - b‖ ≤ r) :
    dist (mk' a r hr) (mk' b r hr) ≤ 1 := by
  refine (cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 zero_le_one)).1 ?_
  have h1 := sq_div_two_le_cosh_sub_one 1
  have h2 : ‖a - b‖ ^ 2 / (2 * r * r) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (a - b)]
  rw [cosh_dist_horiz]
  simp only [horiz_mk', height_mk', sub_self]
  norm_num at h1 h2 ⊢
  linarith

theorem dist_sample_floor (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    dist (mk' a r hr) (sample a ⌊log r⌋) ≤ 1 := by
  rw [sample, dist_vertical, log_exp, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (log r)]

/-- The Euclidean distance to a boundary point changes at most by the exponential of the
hyperbolic distance. -/
theorem rad_le_exp_dist_mul (u : EuclideanSpace ℝ (Fin n)) (p q : HalfSpaceModel n) :
    rad u p ≤ exp (dist q p) * rad u q := by
  have h1 := norm_sub_le_height_mul_exp_dist q p
  have h2 := abs_rad_sub_rad_le' u q p
  rw [abs_le] at h2
  have h3 : 0 ≤ exp (dist q p) - 1 := by linarith [one_le_exp (dist_nonneg : 0 ≤ dist q p)]
  nlinarith [mul_le_mul_of_nonneg_right (height_le_rad u q) h3]

theorem height_le_exp_dist_mul (p q : HalfSpaceModel n) : q.height ≤ exp (dist q p) * p.height := by
  have h := height_mul_exp_neg_dist_le q p
  rw [exp_neg] at h
  field_simp at h
  linarith

theorem abs_log_height_sub_le (p q : HalfSpaceModel n) :
    |log p.height - log q.height| ≤ dist p q := by
  have key : ∀ p q : HalfSpaceModel n, log p.height - log q.height ≤ dist p q := fun p q => by
    have h := log_le_log (height_pos' p) (height_le_exp_dist_mul q p)
    rw [log_mul (exp_pos _).ne' (height_pos' q).ne', log_exp] at h
    linarith
  rw [abs_le]
  have := key q p
  rw [dist_comm] at this
  exact ⟨by linarith, key p q⟩

theorem IsCoarseBilipschitz.isQuasiLine {L C : ℝ} {F : HalfSpaceModel n → HalfSpaceModel n}
    (hF : IsCoarseBilipschitz L C F) {q : ℤ → HalfSpaceModel n}
    (hq : ∀ i j, dist (q i) (q j) = |(i : ℝ) - j|) :
    IsQuasiLine (L + C) L C fun i => F (q i) := by
  refine ⟨fun i => (hF.upper _ _).trans ?_, fun i j hij => le_trans ?_ (hF.lower _ _)⟩
  · rw [hq]
    norm_num
  · rw [hq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 hij)), Int.cast_sub]

theorem IsCoarseBilipschitz.map {L C : ℝ} {F : HalfSpaceModel n → HalfSpaceModel n}
    (hF : IsCoarseBilipschitz L C F) (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    IsCoarseBilipschitz L C fun p => g (F p) :=
  ⟨hF.one_le, hF.nonneg, fun p q => by rw [IsometryEquiv.dist_eq]; exact hF.upper p q,
    fun p q => by rw [IsometryEquiv.dist_eq]; exact hF.lower p q⟩

/-- A coarse line passes near every value. -/
theorem exists_abs_sub_le_of_coarse {x : ℤ → ℝ} {E : ℝ}
    (hstep : ∀ i, |x i - x (i + 1)| ≤ E) (htop : Tendsto x atTop atTop)
    (hbot : Tendsto x atBot atBot) (c : ℝ) : ∃ j, |x j - c| ≤ E := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hbot.eventually_le_atBot c)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (htop.eventually_gt_atTop c)
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => x i ≤ c)
    ⟨U, fun i hi => (not_le.1 fun hUi => absurd hi (not_le.2 (hU i hUi))).le⟩ ⟨T, hT T le_rfl⟩
  refine ⟨j, ?_⟩
  have h : c < x (j + 1) := not_le.1 fun h => by
    have := hmax (j + 1) h
    omega
  have := hstep j
  rw [abs_le] at this ⊢
  constructor <;> linarith

/-- A map of the upper half-space with a boundary map `f` fixing infinity, and the properties
that follow from coarse bi-Lipschitz continuity. -/
structure BoundaryData (H : ℝ) (F : HalfSpaceModel n → HalfSpaceModel n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  one_le : 1 ≤ H
  bijective : Function.Bijective f
  continuous : Continuous f
  quasisymmetric : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c)
  near_vertical : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ H * (F (mk' a r hr)).height
  height_le : ∀ a b (h : 0 < ‖b - a‖), (F (mk' a ‖b - a‖ h)).height ≤ H * ‖f b - f a‖
  le_height : ∀ a b (h : 0 < ‖b - a‖), ‖f b - f a‖ ≤ H * (F (mk' a ‖b - a‖ h)).height
  tendsto : ∀ a, Tendsto (fun p => (F p).1) (comap (fun p => p.1) (𝓝 (joinCoord a 0)))
    (𝓝 (joinCoord (f a) 0))
  tendsto_infty : Tendsto (fun p => ‖(F p).1‖) (comap (fun p => ‖p.1‖) atTop) atTop

/-- The constants of the monotonicity of the height along vertical lines. -/
def monoConst (L C D : ℝ) : ℝ :=
  2 * (L + C) + (L * (|C + 3 * D| + (L + C)) * (L + C) + (L + C))

/-- The constant of the nearness of the image of a vertical line to a vertical line. -/
def verticalConst (L C D : ℝ) : ℝ :=
  exp (L + C) * D * exp (L + C)

/-- The constant of the nearness of the image of a half-circle to its line. -/
def circleConst (L C D : ℝ) : ℝ :=
  exp (3 * L + C) * exp (3 * L + C) * D * exp (3 * L + C)

/-- The constant of the comparison of the boundary map with the height. -/
def compareConst (L C D : ℝ) : ℝ :=
  verticalConst L C D + exp (L + C) * verticalConst L C D * exp (L + C)

/-- A coarsely bi-Lipschitz map that takes each vertical line near the vertical line over the value
of `f`, running upwards, and each line near a line. -/
structure IsVerticalMap (L C D : ℝ) (F : HalfSpaceModel n → HalfSpaceModel n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop where
  bilipschitz : IsCoarseBilipschitz L C F
  one_le : 1 ≤ D
  line : ∀ q : ℤ → HalfSpaceModel n, IsQuasiLine (L + C) L C q → NearLine D (Set.range q)
  near : ∀ a i, rad (f a) (F (sample a i)) ≤ D * (F (sample a i)).height
  top : ∀ a, Tendsto (fun i => log (F (sample a i)).height) atTop atTop

theorem IsCoarseBilipschitz.dist_le {L C : ℝ} {F : HalfSpaceModel n → HalfSpaceModel n}
    (hF : IsCoarseBilipschitz L C F) {p q : HalfSpaceModel n} (h : dist p q ≤ 1) :
    dist (F p) (F q) ≤ L + C := by
  have := hF.upper p q
  have := hF.one_le
  nlinarith

/-- A coarsely bi-Lipschitz map whose values over the origin run upwards along the axis takes
every vertical line near an upward vertical line. -/
theorem exists_isVerticalMap (L C A : ℝ) :
    ∃ D : ℝ, ∀ F : HalfSpaceModel n → HalfSpaceModel n, IsCoarseBilipschitz L C F →
      (∀ i, axisCosh (F (sample 0 i)) ≤ cosh A) →
      Tendsto (fun i => logNorm (F (sample 0 i))) atTop atTop →
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), IsVerticalMap L C D F f := by
  by_cases hL0 : 0 < L
  swap
  · exact ⟨1, fun F hF => absurd (zero_lt_one.trans_le hF.one_le) hL0⟩
  obtain ⟨D, hD1, hD⟩ := exists_nearLine_range (n := n) (L + C) L C hL0
  refine ⟨D, fun F hF hbase htop0 => ?_⟩
  have hnear1 : ∀ p q, dist p q ≤ 1 → dist (F p) (F q) ≤ L + C := fun p q h => hF.dist_le h
  set S := L + C with hS
  have hline : ∀ a : EuclideanSpace ℝ (Fin n), IsQuasiLine S L C fun i => F (sample a i) := fun a =>
    hF.isQuasiLine (dist_sample a)
  have htopa : ∀ a : EuclideanSpace ℝ (Fin n), Tendsto (fun i => log (F (sample a i)).height) atTop
      atTop := by
    intro a
    obtain ⟨T, hT⟩ : ∃ T : ℤ, ‖a‖ ≤ exp T :=
      ⟨⌈log (‖a‖ + 1)⌉, le_trans (by
        rw [exp_log (by positivity)]
        linarith) (exp_le_exp.2 (Int.le_ceil _))⟩
    have h0 : Tendsto (fun i => logNorm (F (sample 0 i)) + (-(log (cosh A)) - S)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ htop0
    refine tendsto_atTop_mono' _ ?_ h0
    filter_upwards [eventually_ge_atTop T] with i hi
    have hd : dist (sample a i) (sample (0 : EuclideanSpace ℝ (Fin n)) i) ≤ 1 := by
      refine dist_horizontal_le_one a 0 _ ?_
      rw [sub_zero]
      exact hT.trans (exp_le_exp.2 (Int.cast_le.2 hi))
    have h1 := abs_log_height_sub_le (F (sample a i)) (F (sample (0 : EuclideanSpace ℝ (Fin n)) i))
    have h2 := hnear1 _ _ hd
    have h3 : logNorm (F (sample (0 : EuclideanSpace ℝ (Fin n)) i)) ≤
        log (cosh A) + log (F (sample (0 : EuclideanSpace ℝ (Fin n)) i)).height := by
      rw [logNorm, ← log_mul (cosh_pos A).ne' (height_pos' _).ne']
      refine log_le_log (norm_coe_pos _) ?_
      have := hbase i
      rwa [axisCosh, div_le_iff₀ (height_pos' _)] at this
    rw [abs_le] at h1
    linarith
  have hexists : ∀ a : EuclideanSpace ℝ (Fin n), ∃ c : EuclideanSpace ℝ (Fin n), ∀ i, rad c
      (F (sample a i)) ≤ D * (F (sample a i)).height := by
    intro a
    obtain ⟨u, hu⟩ | ⟨u, v, huv, h⟩ := hD _ (hline a)
    · exact ⟨u, fun i => hu _ ⟨i, rfl⟩⟩
    · exfalso
      have huv' : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
      obtain ⟨i, hi⟩ := ((htopa a).eventually_gt_atTop (log (D * ‖u - v‖))).exists
      have h1 := h _ ⟨i, rfl⟩
      have ht := height_pos' (F (sample a i))
      have h2 := mul_le_mul (height_le_rad u (F (sample a i))) (height_le_rad v (F (sample a i)))
        ht.le (rad_pos u _).le
      rw [log_lt_log_iff (by positivity) ht] at hi
      nlinarith
  choose f hf using hexists
  exact ⟨f, hF, hD1, hD, hf, htopa⟩

namespace IsVerticalMap

variable {L C D : ℝ} {F : HalfSpaceModel n → HalfSpaceModel n}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

theorem signs (hV : IsVerticalMap L C D F f) : 0 < L ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ L + C := by
  have := hV.bilipschitz.one_le
  have := hV.bilipschitz.nonneg
  have := hV.one_le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The logarithm of the height along a vertical line is a coarse line. -/
theorem coarse (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) :
    (∀ i, |log (F (sample a i)).height - log (F (sample a (i + 1))).height| ≤ L + C) ∧
      ∀ i j, i ≤ j → ((j - i : ℤ) : ℝ) / L - (C + 3 * D) ≤
        |log (F (sample a i)).height - log (F (sample a j)).height| := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hD1 := hV.one_le
  have hf := hV.near
  have hline := hV.bilipschitz.isQuasiLine (dist_sample a)
  refine ⟨fun i => (abs_log_height_sub_le _ _).trans (hline.step i), fun i j hij => ?_⟩
  have h1 := hline.sep i j hij
  have hax : ∀ k, axisCosh (horizTranslation (-f a) (F (sample a k))) ≤ cosh D := fun k => by
    rw [axisCosh_horizTranslation, div_le_iff₀ (height_pos' _)]
    exact (hf a k).trans (mul_le_mul_of_nonneg_right (le_cosh_self D) (height_pos' _).le)
  have h2 := dist_le_logNorm_add hD0 (hax i) (hax j)
  rw [IsometryEquiv.dist_eq] at h2
  have hlog : ∀ k, log (F (sample a k)).height ≤ logNorm (horizTranslation (-f a) (F (sample a k)))
      ∧ logNorm (horizTranslation (-f a) (F (sample a k))) ≤
        log (F (sample a k)).height + D := fun k => by
    rw [logNorm, ← rad_zero, rad_horizTranslation, zero_sub, neg_neg]
    refine ⟨log_le_log (height_pos' _) (height_le_rad _ _),
      (log_le_log (rad_pos _ _) (hf a k)).trans ?_⟩
    rw [log_mul (by linarith) (height_pos' _).ne']
    linarith [log_le_self hD0]
  obtain ⟨hi1, hi2⟩ := hlog i
  obtain ⟨hj1, hj2⟩ := hlog j
  have h3 : |logNorm (horizTranslation (-f a) (F (sample a i))) -
      logNorm (horizTranslation (-f a) (F (sample a j)))| ≤
        |log (F (sample a i)).height - log (F (sample a j)).height| + D := by
    have := neg_abs_le (log (F (sample a i)).height - log (F (sample a j)).height)
    have := le_abs_self (log (F (sample a i)).height - log (F (sample a j)).height)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem bot (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i => log (F (sample a i)).height) atBot atBot := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  rcases ends_of_coarse_line hL0 (hV.coarse a).1 (hV.coarse a).2 with h | h
  · exact h.2
  · exfalso
    obtain ⟨i, h1, h2⟩ :=
      (((hV.top a).eventually_gt_atTop 0).and (h.1.eventually_lt_atBot 0)).exists
    linarith

theorem log_height_floor (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    |log (F (mk' a r hr)).height - log (F (sample a ⌊log r⌋)).height| ≤ L + C :=
  (abs_log_height_sub_le _ _).trans (hV.bilipschitz.dist_le (dist_sample_floor a hr))

/-- The height increases along vertical lines up to a constant factor. -/
theorem mono (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s)
    (hrs : r ≤ s) :
    (F (mk' a r hr)).height ≤ exp (monoConst L C D) * (F (mk' a s hs)).height := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have h1 := coarse_le_of_le hL0 (hV.coarse a).1 (hV.coarse a).2 (hV.bot a)
    (Int.floor_le_floor (log_le_log hr hrs))
  have h2 := hV.log_height_floor a hr
  have h3 := hV.log_height_floor a hs
  rw [abs_le] at h2 h3
  rw [← log_le_log_iff (height_pos' _) (mul_pos (exp_pos _) (height_pos' _)),
    log_mul (exp_pos _).ne' (height_pos' _).ne', log_exp, monoConst]
  linarith

theorem height_small (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ r (hr : 0 < r), r ≤ δ → (F (mk' a r hr)).height < ε := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((hV.bot a).eventually_lt_atBot (log ε - (L + C)))
  refine ⟨exp T, exp_pos _, fun r hr hrT => ?_⟩
  have h1 := hT ⌊log r⌋ ((Int.floor_le_floor
    ((log_le_iff_le_exp hr).2 hrT)).trans (le_of_eq (Int.floor_intCast T)))
  have h2 := hV.log_height_floor a hr
  rw [abs_le] at h2
  exact (log_lt_log_iff (height_pos' _) hε).1 (by linarith)

theorem height_large (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ T, 0 < T ∧ ∀ r (hr : 0 < r), T ≤ r → R < (F (mk' a r hr)).height := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hV.top a).eventually_gt_atTop (log (|R| + 1) + (L + C)))
  refine ⟨exp T, exp_pos _, fun r hr hrT => ?_⟩
  have h1 := hT ⌊log r⌋ (le_trans (le_of_eq (Int.floor_intCast T).symm)
    (Int.floor_le_floor ((le_log_iff_exp_le hr).2 hrT)))
  have h2 := hV.log_height_floor a hr
  rw [abs_le] at h2
  have h3 := (log_lt_log_iff (by positivity) (height_pos' (F (mk' a r hr)))).1
    (show log (|R| + 1) < log (F (mk' a r hr)).height by linarith)
  linarith [le_abs_self R]

theorem rad_le (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    rad (f a) (F (mk' a r hr)) ≤ verticalConst L C D * (F (mk' a r hr)).height := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hf := hV.near
  set S := L + C with hS
  have hnear1 : ∀ p q, dist p q ≤ 1 → dist (F p) (F q) ≤ S := fun p q h => hV.bilipschitz.dist_le h
  have hd := hnear1 _ _ (dist_sample_floor a hr)
  have h1 := rad_le_exp_dist_mul (f a) (F (mk' a r hr)) (F (sample a ⌊log r⌋))
  have h2 := height_le_exp_dist_mul (F (mk' a r hr)) (F (sample a ⌊log r⌋))
  rw [dist_comm (F (sample a ⌊log r⌋))] at h1 h2
  have he := exp_le_exp.2 hd
  have := height_pos' (F (mk' a r hr))
  calc rad (f a) (F (mk' a r hr))
      ≤ exp S * rad (f a) (F (sample a ⌊log r⌋)) :=
        h1.trans (mul_le_mul_of_nonneg_right he (rad_pos _ _).le)
    _ ≤ exp S * (D * (exp S * (F (mk' a r hr)).height)) := by
        gcongr
        exact (hf a _).trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_right he this.le)) hD0)
    _ = verticalConst L C D * (F (mk' a r hr)).height := by rw [verticalConst, ← hS]; ring

theorem verticalConst_nonneg (hV : IsVerticalMap L C D F f) : 0 ≤ verticalConst L C D := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  rw [verticalConst]
  positivity

theorem one_le_circleConst (hV : IsVerticalMap L C D F f) : 1 ≤ circleConst L C D := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hD1 := hV.one_le
  have h : 1 ≤ exp (3 * L + C) := one_le_exp (by positivity)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h h) hD1) h

theorem compareConst_nonneg (hV : IsVerticalMap L C D F f) : 0 ≤ compareConst L C D := by
  have := hV.verticalConst_nonneg
  rw [compareConst]
  positivity

theorem injective (hV : IsVerticalMap L C D F f) : Function.Injective f := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hD1 := hV.one_le
  have hf := hV.near
  set S := L + C with hS
  intro a b hab
  by_contra hne
  have hab0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set M' := L * (S + 3 * D + C) with hM'
  obtain ⟨i, hi⟩ : ∃ i : ℤ, exp (i : ℝ) * (exp M' - 1) < ‖a - b‖ := by
    obtain ⟨i, hi⟩ := exists_int_lt (log ‖a - b‖ - M')
    refine ⟨i, lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_one_lt _) (exp_pos _)) ?_⟩
    rw [← exp_add, ← le_log_iff_exp_le hab0]
    linarith
  obtain ⟨j, hj⟩ := exists_abs_sub_le_of_coarse (hV.coarse b).1 (hV.top b) (hV.bot b)
    (log (F (sample a i)).height)
  have hax : ∀ (x : EuclideanSpace ℝ (Fin n)) k, f x = f a →
      axisCosh (horizTranslation (-f a) (F (sample x k))) ≤ cosh D := fun x k hx => by
    rw [axisCosh_horizTranslation, div_le_iff₀ (height_pos' _)]
    exact (hx ▸ hf x k).trans (mul_le_mul_of_nonneg_right (le_cosh_self D) (height_pos' _).le)
  have hlog : ∀ (x : EuclideanSpace ℝ (Fin n)) k, f x = f a →
      log (F (sample x k)).height ≤ logNorm (horizTranslation (-f a) (F (sample x k)))
        ∧ logNorm (horizTranslation (-f a) (F (sample x k))) ≤
          log (F (sample x k)).height + D := fun x k hx => by
    rw [logNorm, ← rad_zero, rad_horizTranslation, zero_sub, neg_neg]
    refine ⟨log_le_log (height_pos' _) (height_le_rad _ _),
      (log_le_log (rad_pos _ _) (hx ▸ hf x k)).trans ?_⟩
    rw [log_mul (by linarith) (height_pos' _).ne']
    linarith [log_le_self hD0]
  have h2 := dist_le_logNorm_add hD0 (hax a i rfl) (hax b j hab.symm)
  rw [IsometryEquiv.dist_eq] at h2
  obtain ⟨hi1, hi2⟩ := hlog a i rfl
  obtain ⟨hj1, hj2⟩ := hlog b j hab.symm
  rw [abs_le] at hj
  have h3 : |logNorm (horizTranslation (-f a) (F (sample a i))) -
      logNorm (horizTranslation (-f a) (F (sample b j)))| ≤ S + D :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := hV.bilipschitz.lower (sample a i) (sample b j)
  have h5 : dist (sample a i) (sample b j) ≤ M' := by
    rw [div_sub' hL0.ne', div_le_iff₀ hL0] at h4
    nlinarith
  have h6 := norm_sub_le_height_mul_exp_dist (sample a i) (sample b j)
  have h7 : ‖a - b‖ ≤ ‖(sample a i).1 - (sample b j).1‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_sub_sq_eq]
    simp only [sample, horiz_mk']
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [height_sample] at h6
  have h8 : exp (i : ℝ) * (exp (dist (sample a i) (sample b j)) - 1) ≤
      exp (i : ℝ) * (exp M' - 1) := by gcongr
  linarith

/-- Upper comparison of the boundary map with the height. -/
theorem le_height (hV : IsVerticalMap L C D F f) (a b : EuclideanSpace ℝ (Fin n)) (h : 0 < ‖b - a‖)
    :
    ‖f b - f a‖ ≤ compareConst L C D * (F (mk' a ‖b - a‖ h)).height := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  set S := L + C with hS
  set D₁ := verticalConst L C D with hD₁
  have hD₁0 : 0 ≤ D₁ := hV.verticalConst_nonneg
  have hnv : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ D₁ * (F (mk' a r hr)).height :=
    fun a r hr => hV.rad_le a hr
  have hnear1 : ∀ p q, dist p q ≤ 1 → dist (F p) (F q) ≤ S := fun p q h => hV.bilipschitz.dist_le h
  set p := F (mk' a ‖b - a‖ h) with hp
  set p' := F (mk' b ‖b - a‖ h) with hp'
  have hd : dist p p' ≤ S :=
    hnear1 _ _ (dist_horizontal_le_one _ _ _ (by rw [norm_sub_rev]))
  have h1 := rad_le_exp_dist_mul (f b) p p'
  have h2 := height_le_exp_dist_mul p p'
  rw [dist_comm p'] at h1 h2
  have he := exp_le_exp.2 hd
  have ht := height_pos' p
  have h4 : rad (f b) p ≤ exp S * D₁ * exp S * p.height := by
    calc rad (f b) p ≤ exp S * rad (f b) p' :=
          h1.trans (mul_le_mul_of_nonneg_right he (rad_pos _ _).le)
      _ ≤ exp S * (D₁ * (exp S * p.height)) := by
          gcongr
          exact (hnv b _ h).trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_right he ht.le)) hD₁0)
      _ = exp S * D₁ * exp S * p.height := by ring
  have h5 := norm_sub_le_rad_add (f b) (f a) p
  have h6 := hnv a _ h
  rw [← hp] at h6
  calc ‖f b - f a‖ ≤ rad (f b) p + rad (f a) p := h5
    _ ≤ exp S * D₁ * exp S * p.height + D₁ * p.height := add_le_add h4 h6
    _ = compareConst L C D * p.height := by rw [compareConst, ← hS, ← hD₁]; ring

/-- The image of the two vertical segments below the half-circle over `a`, `b` is near one line. -/
theorem exists_line_segments (hV : IsVerticalMap L C D F f) {a b : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hne : a ≠ b) (hr : r = ‖b - a‖) :
    (∃ u, ∀ x ρ (hρ : 0 < ρ), ρ ≤ r → x = a ∨ x = b →
        rad u (F (mk' x ρ hρ)) ≤ circleConst L C D * (F (mk' x ρ hρ)).height) ∨
      ∃ u v, u ≠ v ∧ ∀ x ρ (hρ : 0 < ρ), ρ ≤ r → x = a ∨ x = b →
        rad u (F (mk' x ρ hρ)) * rad v (F (mk' x ρ hρ)) ≤
          circleConst L C D * ((F (mk' x ρ hρ)).height * ‖u - v‖) := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hF := hV.bilipschitz
  have hD := hV.line
  have hD1 := hV.one_le
  have hL1 := hF.one_le
  set S₃ := 3 * L + C with hS₃
  set D₂ := circleConst L C D with hD₂
  replace hD₂ : D₂ = exp S₃ * exp S₃ * D * exp S₃ := by rw [hD₂, hS₃, circleConst]
  set τ := halfCircleToAxis a b with hτ
  set w : ℤ → HalfSpaceModel n := fun k => τ.symm (axisExp n k) with hw
  have hwd : ∀ i j, dist (w i) (w j) = |(i : ℝ) - j| := fun i j => by
    rw [hw]
    simp only [IsometryEquiv.dist_eq, dist_axisExp]
  have hline' := hD _ (hF.isQuasiLine hwd)
  have hnearw : ∀ x ρ (hρ : 0 < ρ), ρ ≤ r → x = a ∨ x = b →
      ∃ k, dist (F (mk' x ρ hρ)) (F (w k)) ≤ S₃ := by
    intro x ρ hρ hρr hx
    set p := mk' x ρ hρ with hp
    have hax : axisCosh (τ p) ≤ cosh 2 := by
      have h2 : (2 : ℝ) ≤ cosh 2 := le_cosh_self 2
      refine le_trans ?_ h2
      rw [hτ, axisCosh_halfCircleToAxis hne, div_le_iff₀ (mul_pos (height_pos' _)
        (norm_pos_iff.2 (sub_ne_zero.2 hne))), hp, height_mk', norm_sub_rev a b, ← hr]
      have hsame : ∀ x : EuclideanSpace ℝ (Fin n), rad x (mk' x ρ hρ) ≤ ρ := fun x => by
        refine le_of_pow_le_pow_left₀ two_ne_zero hρ.le ?_
        rw [rad_sq]
        simp
      have hr0 : 0 < r := hr ▸ norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
      obtain hx | hx := hx <;> rw [hx]
      · have h1 : rad b (mk' a ρ hρ) ≤ 2 * r := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [rad_sq, horiz_mk', height_mk', norm_sub_rev, ← hr]
          nlinarith
        calc rad a (mk' a ρ hρ) * rad b (mk' a ρ hρ) ≤ ρ * (2 * r) :=
              mul_le_mul (hsame a) h1 (rad_pos _ _).le hρ.le
          _ = 2 * (ρ * r) := by ring
      · have h1 : rad a (mk' b ρ hρ) ≤ 2 * r := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [rad_sq, horiz_mk', height_mk', ← hr]
          nlinarith
        calc rad a (mk' b ρ hρ) * rad b (mk' b ρ hρ) ≤ 2 * r * ρ :=
              mul_le_mul h1 (hsame b) (rad_pos _ _).le (by positivity)
          _ = 2 * (ρ * r) := by ring
    refine ⟨⌊logNorm (τ p)⌋, (hF.upper _ _).trans ?_⟩
    have hd : dist p (w ⌊logNorm (τ p)⌋) ≤ 3 := by
      rw [← τ.dist_eq, hw, IsometryEquiv.apply_symm_apply]
      refine (dist_triangle _ (axisExp n (logNorm (τ p))) _).trans ?_
      have h1 := dist_foot_le zero_le_two hax
      rw [dist_axisExp, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (logNorm (τ p))]
    nlinarith
  have he3 : ∀ {p q : HalfSpaceModel n}, dist p q ≤ S₃ → exp (dist q p) ≤ exp S₃ :=
    fun h => exp_le_exp.2 (by rwa [dist_comm])
  -- passing from a point of the image line to a nearby point
  rcases hline' with ⟨u, hu⟩ | ⟨u, v, huv, hu⟩
  · refine Or.inl ⟨u, fun x ρ hρ hρr hx => ?_⟩
    obtain ⟨k, hk⟩ := hnearw x ρ hρ hρr hx
    set p := F (mk' x ρ hρ) with hp
    set q := F (w k) with hq
    have h1 := rad_le_exp_dist_mul u p q
    have h2 := height_le_exp_dist_mul p q
    have h3 := hu q ⟨k, rfl⟩
    have h4 : q.height ≤ exp S₃ * p.height :=
      h2.trans (mul_le_mul_of_nonneg_right (he3 hk) (height_pos' p).le)
    have := height_pos' p
    calc rad u p ≤ exp S₃ * rad u q :=
          h1.trans (mul_le_mul_of_nonneg_right (he3 hk) (rad_pos _ _).le)
      _ ≤ exp S₃ * (D * (exp S₃ * p.height)) := by
          gcongr
          exact h3.trans (mul_le_mul_of_nonneg_left h4 hD0)
      _ ≤ D₂ * p.height := by
          rw [hD₂]
          have : (1 : ℝ) ≤ exp S₃ := one_le_exp (by positivity)
          have h5 : 0 ≤ exp S₃ * D * exp S₃ * p.height := by positivity
          nlinarith
  · refine Or.inr ⟨u, v, huv, fun x ρ hρ hρr hx => ?_⟩
    obtain ⟨k, hk⟩ := hnearw x ρ hρ hρr hx
    set p := F (mk' x ρ hρ) with hp
    set q := F (w k) with hq
    have h1u := (rad_le_exp_dist_mul u p q).trans
      (mul_le_mul_of_nonneg_right (he3 hk) (rad_pos _ _).le)
    have h1v := (rad_le_exp_dist_mul v p q).trans
      (mul_le_mul_of_nonneg_right (he3 hk) (rad_pos _ _).le)
    have h2 := (height_le_exp_dist_mul p q).trans
      (mul_le_mul_of_nonneg_right (he3 hk) (height_pos' p).le)
    have h3 := hu q ⟨k, rfl⟩
    calc rad u p * rad v p ≤ exp S₃ * rad u q * (exp S₃ * rad v q) :=
          mul_le_mul h1u h1v (rad_pos _ _).le (mul_pos (exp_pos _) (rad_pos _ _)).le
      _ = exp S₃ * exp S₃ * (rad u q * rad v q) := by ring
      _ ≤ exp S₃ * exp S₃ * (D * ((exp S₃ * p.height) * ‖u - v‖)) := by
          exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hD0)) (by positivity)
      _ = D₂ * (p.height * ‖u - v‖) := by rw [hD₂]; ring

/-- Lower comparison of the boundary map with the height, from the third side of the ideal
triangle. -/
theorem height_le (hV : IsVerticalMap L C D F f) (a b : EuclideanSpace ℝ (Fin n)) (h : 0 < ‖b - a‖)
    :
    (F (mk' a ‖b - a‖ h)).height ≤ circleConst L C D * ‖f b - f a‖ := by
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hne : a ≠ b := fun he => by simp [he] at h
  set r := ‖b - a‖ with hr
  set D₁ := verticalConst L C D with hD₁
  set D₂ := circleConst L C D with hD₂
  have hD₁0 : 0 ≤ D₁ := hV.verticalConst_nonneg
  have hD₂0 : 1 ≤ D₂ := hV.one_le_circleConst
  have hinj := hV.injective
  have hnv : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ D₁ * (F (mk' a r hr)).height :=
    fun a r hr => hV.rad_le a hr
  have hline'' := hV.exists_line_segments hne hr
  -- the ends of that line are `f a` and `f b`
  have hlim : ∀ x (u : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (hρ : 0 < ρ),
      |rad u (F (mk' x ρ hρ)) - ‖f x - u‖| ≤ D₁ * (F (mk' x ρ hρ)).height := by
    intro x u ρ hρ
    refine le_trans ?_ (hnv x ρ hρ)
    rw [rad, rad, show ‖f x - u‖ = ‖joinCoord (f x) (0 : ℝ) - joinCoord u 0‖ by
      rw [joinCoord_sub, sub_zero, norm_joinCoord_zero]]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_right]
  rcases hline'' with ⟨u, hu⟩ | ⟨u, v, huv, hu⟩
  · exfalso
    have key : ∀ x, x = a ∨ x = b → f x = u := by
      intro x hx
      by_contra hne'
      have hpos : 0 < ‖f x - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
      obtain ⟨δ, hδ, hsmall⟩ := hV.height_small x (ε := ‖f x - u‖ / (D₁ + D₂)) (by positivity)
      have h1 := hsmall (min δ r) (lt_min hδ h) (min_le_left _ _)
      have h2 := hlim x u (min δ r) (lt_min hδ h)
      have h3 := hu x (min δ r) (lt_min hδ h) (min_le_right _ _) hx
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [abs_le] at h2
      nlinarith
    exact hne (hinj ((key a (Or.inl rfl)).trans (key b (Or.inr rfl)).symm))
  · have key : ∀ x, x = a ∨ x = b → f x = u ∨ f x = v := by
      intro x hx
      by_contra hc
      push Not at hc
      have hu0 : 0 < ‖f x - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hc.1)
      have hv0 : 0 < ‖f x - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hc.2)
      have huv0 : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
      set ε := min (min (‖f x - u‖ / (2 * (D₁ + 1))) (‖f x - v‖ / (2 * (D₁ + 1))))
        (‖f x - u‖ * ‖f x - v‖ / (4 * D₂ * ‖u - v‖)) with hε
      have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      obtain ⟨δ, hδ, hsmall⟩ := hV.height_small x hε0
      have h1 := hsmall (min δ r) (lt_min hδ h) (min_le_left _ _)
      have h2 := hlim x u (min δ r) (lt_min hδ h)
      have h2' := hlim x v (min δ r) (lt_min hδ h)
      have h3 := hu x (min δ r) (lt_min hδ h) (min_le_right _ _) hx
      set p := F (mk' x (min δ r) (lt_min hδ h)) with hp
      have ht := height_pos' p
      have ha := h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hb := h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hc' := h1.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at ha hb hc'
      rw [abs_le] at h2 h2'
      have hru : ‖f x - u‖ / 2 ≤ rad u p := by nlinarith
      have hrv : ‖f x - v‖ / 2 ≤ rad v p := by nlinarith
      have h4 := mul_le_mul hru hrv (by positivity) (rad_pos u p).le
      nlinarith
    have hfab : f a ≠ f b := fun he => hne (hinj he)
    have huv2 : ‖u - v‖ = ‖f b - f a‖ := by
      rcases key a (Or.inl rfl) with ha | ha <;> rcases key b (Or.inr rfl) with hb | hb
      · exact absurd (ha.trans hb.symm) hfab
      · rw [ha, hb, norm_sub_rev]
      · rw [ha, hb]
      · exact absurd (ha.trans hb.symm) hfab
    have h1 := hu a r h le_rfl (Or.inl rfl)
    rw [huv2] at h1
    set p := F (mk' a r h) with hp
    have h2 := mul_le_mul (height_le_rad u p) (height_le_rad v p) (height_pos' p).le
      (rad_pos u p).le
    nlinarith [height_pos' p]

theorem quasisymmetric (hV : IsVerticalMap L C D F f) (a b c : EuclideanSpace ℝ (Fin n))
    (habc : dist a b ≤ dist a c) :
    dist (f a) (f b) ≤
      compareConst L C D * exp (monoConst L C D) * circleConst L C D * dist (f a) (f c) := by
  set D₁ := verticalConst L C D with hD₁
  set D₂ := circleConst L C D with hD₂
  set Bu := compareConst L C D with hBu
  set M := monoConst L C D with hM
  set S := L + C with hS
  have hD₁0 : 0 ≤ D₁ := hV.verticalConst_nonneg
  have hD₂0 : 1 ≤ D₂ := hV.one_le_circleConst
  have hBu0 : 0 ≤ Bu := hV.compareConst_nonneg
  have hnv : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ D₁ * (F (mk' a r hr)).height :=
    fun a r hr => hV.rad_le a hr
  rcases eq_or_ne b a with rfl | hba
  · rw [dist_self]
    positivity
  have hb : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hba)
  rw [dist_comm a b, dist_comm a c, dist_eq_norm, dist_eq_norm] at habc
  have hc : 0 < ‖c - a‖ := hb.trans_le habc
  rw [dist_comm (f a), dist_comm (f a), dist_eq_norm, dist_eq_norm]
  calc ‖f b - f a‖ ≤ Bu * (F (mk' a ‖b - a‖ hb)).height := hV.le_height a b hb
    _ ≤ Bu * (exp M * (D₂ * ‖f c - f a‖)) := by
        gcongr
        exact (hV.mono a hb hc habc).trans
          (mul_le_mul_of_nonneg_left (hV.height_le a c hc) (exp_pos M).le)
    _ = Bu * exp M * D₂ * ‖f c - f a‖ := by ring

theorem continuous (hV : IsVerticalMap L C D F f) : Continuous f := by
  set D₁ := verticalConst L C D with hD₁
  set D₂ := circleConst L C D with hD₂
  set Bu := compareConst L C D with hBu
  set M := monoConst L C D with hM
  set S := L + C with hS
  have hD₁0 : 0 ≤ D₁ := hV.verticalConst_nonneg
  have hD₂0 : 1 ≤ D₂ := hV.one_le_circleConst
  have hBu0 : 0 ≤ Bu := hV.compareConst_nonneg
  have hnv : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ D₁ * (F (mk' a r hr)).height :=
    fun a r hr => hV.rad_le a hr
  rw [Metric.continuous_iff]
  intro a ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hV.height_small a (ε := ε / (Bu + 1)) (by positivity)
  refine ⟨δ, hδ, fun b hb => ?_⟩
  rcases eq_or_ne b a with rfl | hba
  · simpa using hε
  have hb0 : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hba)
  rw [dist_eq_norm] at hb
  have h1 := hsmall _ hb0 hb.le
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [dist_eq_norm]
  refine (hV.le_height a b hb0).trans_lt (lt_of_le_of_lt ?_ h1)
  nlinarith [height_pos' (F (mk' a ‖b - a‖ hb0))]

/-- The map extends continuously to each boundary point, with value `f`. -/
theorem tendsto_boundary (hV : IsVerticalMap L C D F f) (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun p => (F p).1) (comap (fun p => p.1) (𝓝 (joinCoord a 0)))
      (𝓝 (joinCoord (f a) 0)) := by
  set D₁ := verticalConst L C D with hD₁
  set D₂ := circleConst L C D with hD₂
  set Bu := compareConst L C D with hBu
  set M := monoConst L C D with hM
  set S := L + C with hS
  have hD₁0 : 0 ≤ D₁ := hV.verticalConst_nonneg
  have hD₂0 : 1 ≤ D₂ := hV.one_le_circleConst
  have hBu0 : 0 ≤ Bu := hV.compareConst_nonneg
  have hnv : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ D₁ * (F (mk' a r hr)).height :=
    fun a r hr => hV.rad_le a hr
  have hcont := hV.continuous
  have hnear1 : ∀ p q, dist p q ≤ 1 → dist (F p) (F q) ≤ S := fun p q h => hV.bilipschitz.dist_le h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hsmall⟩ := hV.height_small a (ε := ε / (2 * (D₁ * exp M * exp S + 1)))
      (by positivity)
  obtain ⟨δ₂, hδ₂, hfc⟩ := Metric.continuous_iff.1 hcont a (ε / 2) (by positivity)
  refine eventually_comap.2 ?_
  filter_upwards [Metric.ball_mem_nhds (joinCoord a 0) (lt_min hδ₁ hδ₂)] with x hx p hpx
  rw [← hpx, mem_ball_iff_norm] at hx
  set b := horiz p with hb
  have hs : p = mk' b p.height (height_pos' p) := ext_horiz (by simp [hb]) (by simp)
  set ρ := max p.height ‖b - a‖ with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_left (height_pos' p)
  have hrad : max p.height ‖b - a‖ ≤ ‖p.1 - joinCoord a 0‖ :=
    max_le (height_le_rad a p) (norm_horiz_sub_le_rad a p)
  have hρδ : ρ ≤ δ₁ := hrad.trans (hx.le.trans (min_le_left _ _))
  have hbδ : dist b a < δ₂ := by
    rw [dist_eq_norm]
    exact ((le_max_right _ _).trans hrad).trans_lt (hx.trans_le (min_le_right _ _))
  have h1 : (F p).height ≤ exp M * (F (mk' b ρ hρ0)).height := by
    conv_lhs => rw [hs]
    exact hV.mono b _ _ (le_max_left _ _)
  have h2 : (F (mk' b ρ hρ0)).height ≤ exp S * (F (mk' a ρ hρ0)).height :=
    (height_le_exp_dist_mul _ _).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.2 (hnear1 _ _ (dist_horizontal_le_one b a hρ0 (le_max_right _ _))))
      (height_pos' _).le)
  have h3 := hsmall ρ hρ0 hρδ
  rw [lt_div_iff₀ (by positivity)] at h3
  have h4 : rad (f b) (F p) ≤ D₁ * (F p).height := by
    conv_lhs => rw [hs]
    conv_rhs => rw [hs]
    exact hnv b _ _
  have h5 := hfc b hbδ
  rw [dist_eq_norm] at h5
  rw [dist_eq_norm]
  have h6 : ‖(F p).1 - joinCoord (f a) 0‖ ≤ rad (f b) (F p) + ‖f b - f a‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (F p).1 (joinCoord (f b) (0 : ℝ))
      (joinCoord (f a) 0)
    rwa [joinCoord_sub, sub_zero, norm_joinCoord_zero] at this
  have h7 : D₁ * (F p).height ≤ D₁ * exp M * exp S * (F (mk' a ρ hρ0)).height := by
    calc D₁ * (F p).height ≤ D₁ * (exp M * (exp S * (F (mk' a ρ hρ0)).height)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos M).le)) hD₁0
      _ = _ := by ring
  nlinarith [height_pos' (F (mk' a ρ hρ0))]

/-- The map extends continuously to infinity. -/
theorem tendsto_infty (hV : IsVerticalMap L C D F f) :
    Tendsto (fun p => ‖(F p).1‖) (comap (fun p => ‖p.1‖) atTop) atTop := by
  set D₁ := verticalConst L C D with hD₁
  set D₂ := circleConst L C D with hD₂
  set Bu := compareConst L C D with hBu
  set M := monoConst L C D with hM
  set S := L + C with hS
  have hD₁0 : 0 ≤ D₁ := hV.verticalConst_nonneg
  have hD₂0 : 1 ≤ D₂ := hV.one_le_circleConst
  have hBu0 : 0 ≤ Bu := hV.compareConst_nonneg
  have hnv : ∀ a r (hr : 0 < r), rad (f a) (F (mk' a r hr)) ≤ D₁ * (F (mk' a r hr)).height :=
    fun a r hr => hV.rad_le a hr
  obtain ⟨hL0, hC, hD0, hS0⟩ := hV.signs
  have hnear1 : ∀ p q, dist p q ≤ 1 → dist (F p) (F q) ≤ S := fun p q h => hV.bilipschitz.dist_le h
  refine tendsto_atTop.2 fun R => eventually_comap.2 ?_
  obtain ⟨T, hT0, hT⟩ := hV.height_large 0 (exp M * exp S * |R|)
  obtain ⟨T', hT0', hT'⟩ := hV.height_large 0 (D₂ * (2 * (D₁ + 1) * |R| + ‖f 0‖))
  filter_upwards [eventually_ge_atTop (2 * max T T')] with x hx p hpx
  rw [← hpx] at hx
  set b := horiz p with hb
  have hs : p = mk' b p.height (height_pos' p) := ext_horiz (by simp [hb]) (by simp)
  have hnorm : ‖p.1‖ ^ 2 = ‖b‖ ^ 2 + p.height ^ 2 := by
    rw [coe_eq_joinCoord, norm_joinCoord_sq, hb]
  have hmax : max T T' ≤ max p.height ‖b‖ := by
    by_contra hc
    push Not at hc
    have h1 := (le_max_left p.height ‖b‖).trans_lt hc
    have h2 := (le_max_right p.height ‖b‖).trans_lt hc
    nlinarith [norm_nonneg b, height_pos' p, norm_nonneg p.1]
  rcases le_total ‖b‖ p.height with hle | hle
  · -- high points
    rw [max_eq_left hle] at hmax
    have h1 : (F (mk' (0 : EuclideanSpace ℝ (Fin n)) p.height (height_pos' p))).height ≤ exp S *
        (F p).height := by
      refine (height_le_exp_dist_mul _ _).trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.2 ?_) (height_pos' _).le)
      conv_lhs => arg 2; rw [hs]
      exact hnear1 _ _ (dist_horizontal_le_one 0 b _ (by simpa using hle))
    have h2 := hT _ (height_pos' p) ((le_max_left _ _).trans hmax)
    have h3 : (1 : ℝ) ≤ exp M := one_le_exp (by rw [hM, monoConst]; positivity)
    refine le_trans ?_ (rad_zero (F p) ▸ height_le_rad 0 (F p))
    by_contra hc
    push Not at hc
    have : exp S * (F p).height < exp S * |R| :=
      mul_lt_mul_of_pos_left (hc.trans_le (le_abs_self R)) (exp_pos S)
    nlinarith [mul_nonneg (exp_pos S).le (abs_nonneg R)]
  · -- points near the boundary
    rw [max_eq_right hle] at hmax
    have hb0 : 0 < ‖b - 0‖ := by simpa using hT0'.trans_le ((le_max_right _ _).trans hmax)
    have h1 := hV.height_le 0 b hb0
    have h2 := hT' _ hb0 (by simpa using (le_max_right T T').trans hmax)
    have h4 : rad (f b) (F p) ≤ D₁ * (F p).height := by
      conv_lhs => rw [hs]
      conv_rhs => rw [hs]
      exact hnv b _ _
    have h5 : ‖f b‖ ≤ ‖(F p).1‖ + rad (f b) (F p) := by
      rw [← rad_zero]
      have := norm_sub_le_rad_add (f b) 0 (F p)
      rw [sub_zero] at this
      linarith
    have h6 := height_le_rad 0 (F p)
    rw [rad_zero] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 hD₁0
    have h8 := norm_sub_le (f b) (f 0)
    rw [← hD₂] at h1
    have h9 : 2 * (D₁ + 1) * |R| + ‖f 0‖ < ‖f b - f 0‖ :=
      lt_of_mul_lt_mul_left (h2.trans_le h1) (zero_le_one.trans hD₂0)
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left (hc.le.trans (le_abs_self R))
        (add_nonneg hD₁0 zero_le_one),
      mul_nonneg (add_nonneg hD₁0 zero_le_one) (abs_nonneg R)]

/-- If the map comes within bounded distance of every point, the boundary map is onto. -/
theorem surjective (hV : IsVerticalMap L C D F f) {R : ℝ}
    (hR : ∀ z, ∃ p, dist (F p) z ≤ R) : Function.Surjective f := by
  intro c
  have hs : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose p hp using fun k : ℕ => hR (mk' c (1 / ((k : ℝ) + 1)) (hs k))
  have hlim : Tendsto (fun k => (F (p k)).1) atTop (𝓝 (joinCoord c 0)) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using h0.mul_const (exp R)))
    set z := mk' c (1 / ((k : ℝ) + 1)) (hs k) with hz
    have h1 := norm_sub_le_height_mul_exp_dist z (F (p k))
    have h2 : exp (dist z (F (p k))) - 1 ≤ exp R - 1 := by
      linarith [exp_le_exp.2 ((dist_comm _ _).trans_le (hp k))]
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (height_pos' z).le)
    have h4 : ‖z.1 - joinCoord c 0‖ = z.height := by
      rw [← abs_of_pos (height_pos' z), ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
      change rad c z ^ 2 = _
      rw [rad_sq]
      simp [hz]
    have h5 := norm_sub_le_norm_sub_add_norm_sub (F (p k)).1 z.1 (joinCoord c (0 : ℝ))
    rw [norm_sub_rev _ z.1] at h5
    rw [hz, height_mk'] at h3 h4
    rw [← one_div] at *
    rw [hz] at h5
    linarith [mul_sub (1 / ((k : ℝ) + 1)) (exp R) 1]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_comap.1
    (tendsto_atTop.1 hV.tendsto_infty (‖joinCoord c (0 : ℝ)‖ + 1)))
  have hbdd : ∀ᶠ k in atTop, (p k).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) T := by
    filter_upwards [hlim.norm.eventually_lt_const (lt_add_one _)] with k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hc
    push Not at hc
    linarith [hT _ hc.le (p k) rfl]
  obtain ⟨v, -, ψ, hψ, hv⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hbdd.frequently
  have hFv := hlim.comp hψ.tendsto_atTop
  have hlast : Tendsto (fun k => (p (ψ k)).height) atTop (𝓝 (v (Fin.last n))) :=
    ((EuclideanSpace.proj (Fin.last n)).continuous.tendsto v).comp hv
  rcases (ge_of_tendsto' hlast fun k => (height_pos' _).le).eq_or_lt with h0 | h0
  · have hv' : v = joinCoord (WithLp.toLp 2 fun i => v i.castSucc) 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [← h0]
    refine ⟨WithLp.toLp 2 fun i => v i.castSucc, ?_⟩
    rw [hv'] at hv
    have h2 := (hV.tendsto_boundary _).comp (tendsto_comap_iff.2 hv)
    have h3 := tendsto_nhds_unique h2 hFv
    ext i
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w i.castSucc) h3
  · exfalso
    set P : HalfSpaceModel n := ⟨v, h0⟩ with hP
    have hpP : Tendsto (fun k => p (ψ k)) atTop (𝓝 P) :=
      isOpenEmbedding_val.isInducing.tendsto_nhds_iff.2 hv
    have hpos := mul_pos (exp_pos (-(L + C))) (height_pos' (F P))
    have h2 : Tendsto (fun k => (F (p (ψ k))).height) atTop (𝓝 0) := by
      have h := ((EuclideanSpace.proj (Fin.last n)).continuous.tendsto _).comp hFv
      rw [show (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
        (joinCoord c 0) = 0 from joinCoord_last c 0] at h
      exact h
    obtain ⟨k, hk, hk'⟩ := ((hpP.eventually (Metric.closedBall_mem_nhds P one_pos)).and
      (h2.eventually_lt_const hpos)).exists
    have h3 := height_mul_exp_neg_dist_le (F P) (F (p (ψ k)))
    have h4 := hV.bilipschitz.dist_le (Metric.mem_closedBall.1 hk)
    rw [dist_comm] at h4
    have h5 := mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg h4)) (height_pos' (F P)).le
    linarith [mul_comm (exp (-(L + C))) (F P).height]

end IsVerticalMap

/-- A coarsely bi-Lipschitz map whose values over the origin run upwards along the axis has a
boundary map. -/
theorem exists_boundaryData_of_axis (L C A : ℝ) :
    ∃ H : ℝ, ∀ F : HalfSpaceModel n → HalfSpaceModel n, IsCoarseBilipschitz L C F →
      (∀ i, axisCosh (F (sample 0 i)) ≤ cosh A) →
      Tendsto (fun i => logNorm (F (sample 0 i))) atTop atTop →
      (∃ R, ∀ z, ∃ p, dist (F p) z ≤ R) →
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), BoundaryData H F f := by
  obtain ⟨D, hD⟩ := exists_isVerticalMap (n := n) L C A
  set Bu := compareConst L C D with hBu
  set Q := Bu * exp (monoConst L C D) * circleConst L C D with hQ
  refine ⟨1 + verticalConst L C D + circleConst L C D + Bu + Q, fun F hF hbase htop ⟨R, hR⟩ => ?_⟩
  obtain ⟨f, hV⟩ := hD F hF hbase htop
  have h1 := hV.verticalConst_nonneg
  have h2 := hV.one_le_circleConst
  have h3 : 0 ≤ Bu := hV.compareConst_nonneg
  have h4 : 0 ≤ Q := by positivity
  exact ⟨f, by linarith, ⟨hV.injective, hV.surjective hR⟩, hV.continuous,
    fun a b c h => (hV.quasisymmetric a b c h).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg),
    fun a r hr => (hV.rad_le a hr).trans
      (mul_le_mul_of_nonneg_right (by linarith) (height_pos' _).le),
    fun a b h => (hV.height_le a b h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun a b h => (hV.le_height a b h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (height_pos' _).le),
    hV.tendsto_boundary, hV.tendsto_infty⟩

/-- Every coarsely bi-Lipschitz map of the upper half-space that comes within bounded distance of
every point, followed by a suitable isometry, has a quasisymmetric boundary map fixing infinity. -/
theorem exists_boundaryData (L C : ℝ) (hL : 0 < L) :
    ∃ H : ℝ, ∀ F : HalfSpaceModel n → HalfSpaceModel n, IsCoarseBilipschitz L C F →
      (∃ R, ∀ z, ∃ p, dist (F p) z ≤ R) →
      ∃ (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
          (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        BoundaryData H (fun p => g (F p)) f := by
  obtain ⟨A, hA0, hA⟩ := exists_isometry_upwards (n := n) (L + C) L C hL
  obtain ⟨H, hH⟩ := exists_boundaryData_of_axis (n := n) L C A
  refine ⟨H, fun F hF ⟨R, hR⟩ => ?_⟩
  obtain ⟨g, h1, h2, -⟩ := hA _ (hF.isQuasiLine (dist_sample (0 : EuclideanSpace ℝ (Fin n))))
  refine ⟨g, hH _ (hF.map g) h1 h2 ⟨R, fun z => ?_⟩⟩
  obtain ⟨p, hp⟩ := hR (g.symm z)
  exact ⟨p, by rwa [← g.symm.dist_eq, g.symm_apply_apply]⟩

end Hyperbolic.HalfSpaceModel

end
