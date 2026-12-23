/-
The order of the legs of a star.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Separation.Lemmas

/-!
# The order of the legs of a star

A homeomorphism of the plane that fixes the upper half plane is carried to the identity by shifting
it up, so it turns once round the origin along small circles about a point.  Let it carry a star
with upward legs at this point onto such a star.  Along the circle the legs of the second star are
met one after the other, and the legs of the first one are met as often, so that their order is kept
up to a rotation.

## Main result

* `Jordan.exists_rotation`
-/

open Complex Filter Metric Set Topology ContinuousLog
open scoped Real

namespace Jordan

/-! ### Legs -/

/-- A point near the foot of an upward leg is on the leg when it lies in its direction. -/
private theorem mem_segment_iff {p w : ℂ} {x : ℝ} (h : ‖w - p‖ < 1) :
    w ∈ segment ℝ p (p + x + I) ↔ w = p ∨ 0 < (w - p).im ∧ (w - p).re = x * (w - p).im := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl (by simp)
    · exact Or.inr (by simp [h0, mul_comm])
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨0, by simp⟩
    · refine ⟨(w - p).im, ⟨h1.le, (le_abs_self _).trans ((abs_im_le_norm _).trans h.le)⟩, ?_⟩
      refine Complex.ext ?_ ?_
      · simp only [sub_re, sub_im] at h2
        simp
        linarith
      · simp

/-- The numbers of the unit vector in the direction of a leg. -/
private theorem cos_pos_and_sin_eq_iff {x s : ℝ} :
    0 < Real.cos s ∧ Real.sin s = x * Real.cos s ↔
      ∃ l : ℤ, s = Real.arctan x + l * (2 * π) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : Real.cos s = Real.cos (Real.arctan x) := by
      have h4 := Real.sin_sq_add_cos_sq s
      rw [Real.cos_arctan, eq_div_iff (by positivity)]
      have h5 : (Real.cos s * √(1 + x ^ 2)) ^ 2 = 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [h2] at h4
        linarith
      exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h5
    have h4 : Real.sin s = Real.sin (Real.arctan x) := by
      rw [h2, h3, Real.cos_arctan, Real.sin_arctan, mul_one_div]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h3 h4)
    exact ⟨k, by linarith⟩
  · rintro ⟨l, rfl⟩
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨Real.cos_arctan_pos x, by rw [Real.sin_arctan, Real.cos_arctan, mul_one_div]⟩

/-- The numbers of the directions of the legs with the slopes `x 0 < … < x (m - 1)`, turn after
turn. -/
private noncomputable def angle (m : ℕ) (x : ℕ → ℝ) (k : ℤ) : ℝ :=
  Real.arctan (x (k % m).toNat) + (k / m : ℤ) * (2 * π)

/-- The number of the direction of the leg `i` in the turn `l`. -/
private theorem angle_apply {m i : ℕ} {x : ℕ → ℝ} (hi : i < m) (l : ℤ) :
    angle m x (i + m * l) = Real.arctan (x i) + l * (2 * π) := by
  have h1 : ((i : ℤ) + m * l) % m = i := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)]
  have h2 : ((i : ℤ) + m * l) / m = l := by
    rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by positivity)
      (by exact_mod_cast hi), zero_add]
  rw [angle, h1, h2, Int.toNat_natCast]

/-- Every number is that of a leg in some turn. -/
private theorem exists_eq_add_mul {m : ℕ} (hm : 0 < m) (k : ℤ) :
    ∃ i < m, ∃ l : ℤ, k = i + m * l := by
  have h1 := Int.emod_nonneg k (b := m) (by omega)
  have h2 := Int.emod_lt_of_pos k (b := m) (by omega)
  refine ⟨(k % m).toNat, by omega, k / m, ?_⟩
  rw [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]

/-- After `m` legs a turn is complete. -/
private theorem angle_add {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) (k : ℤ) :
    angle m x (k + m) = angle m x k + 2 * π := by
  obtain ⟨i, hi, l, rfl⟩ := exists_eq_add_mul hm k
  rw [show (i : ℤ) + m * l + m = i + m * (l + 1) by ring, angle_apply hi, angle_apply hi]
  push_cast
  ring

/-- The legs are in order. -/
private theorem strictMono_angle {m : ℕ} (hm : 0 < m) {x : ℕ → ℝ} (hx : StrictMono x) :
    StrictMono (angle m x) := by
  refine strictMono_int_of_lt_succ fun k => ?_
  obtain ⟨i, hi, l, rfl⟩ := exists_eq_add_mul hm k
  rw [angle_apply hi]
  rcases Nat.lt_or_ge (i + 1) m with h | h
  · rw [show (i : ℤ) + m * l + 1 = ((i + 1 : ℕ) : ℤ) + m * l by push_cast; ring, angle_apply h]
    linarith [Real.arctan_strictMono (hx i.lt_succ_self)]
  · obtain rfl : i + 1 = m := by omega
    rw [show (i : ℤ) + (i + 1 : ℕ) * l + 1 = ((0 : ℕ) : ℤ) + (i + 1 : ℕ) * (l + 1) by
      push_cast; ring, angle_apply hm]
    push_cast
    linarith [Real.arctan_lt_pi_div_two (x i), Real.neg_pi_div_two_lt_arctan (x 0), Real.pi_pos]

/-- The directions of the legs. -/
private theorem mem_range_angle_iff {m : ℕ} (hm : 0 < m) {x : ℕ → ℝ} {s : ℝ} :
    s ∈ range (angle m x) ↔ ∃ i < m, 0 < Real.cos s ∧ Real.sin s = x i * Real.cos s := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨i, hi, l, rfl⟩ := exists_eq_add_mul hm k
    exact ⟨i, hi, cos_pos_and_sin_eq_iff.2 ⟨l, angle_apply hi l⟩⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨l, hl⟩ := cos_pos_and_sin_eq_iff.1 h
    exact ⟨_, (angle_apply hi l).trans hl.symm⟩

/-- A function that turns once passes the legs one after the other. -/
private theorem exists_index {a b : ℤ → ℝ} {m n : ℤ} {c : ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (ham : ∀ k, a (k + m) = a k + c) (hbn : ∀ k, b (k + n) = b k + c) {G : ℝ → ℝ}
    (hG : Continuous G) (hGc : ∀ s, G (s + c) = G s + c)
    (h : ∀ s, G s ∈ range b ↔ s ∈ range a) :
    ∃ J : ℤ → ℤ, (∀ k, G (a k) = b (J k)) ∧ (∀ k, J (k + 1) ≤ J k + 1) ∧
      ∀ k, J (k + m) = J k + n := by
  choose J hJ using fun k => (h (a k)).2 ⟨k, rfl⟩
  refine ⟨J, fun k => (hJ k).symm, fun k => ?_, fun k => hb.injective ?_⟩
  · by_contra hk
    rw [not_le] at hk
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (ha k.lt_succ).le hG.continuousOn
      (show b (J k + 1) ∈ Icc (G (a k)) (G (a (k + 1))) from
        ⟨by rw [← hJ]; exact (hb (Int.lt_succ _)).le, by rw [← hJ]; exact (hb hk).le⟩)
    obtain ⟨l, rfl⟩ := (h s).1 ⟨_, hs'.symm⟩
    have h1 : k ≤ l := ha.le_iff_le.1 hs.1
    have h2 : l ≤ k + 1 := ha.le_iff_le.1 hs.2
    rw [← hJ, hb.injective.eq_iff] at hs'
    obtain rfl | rfl : l = k ∨ l = k + 1 := by omega
    · omega
    · omega
  · rw [hJ, ham, hGc, hbn, hJ]

/-! ### Turning -/

/-- The unit vectors, numbered from the upward one to the right. -/
private noncomputable def dir (s : ℝ) : ℂ :=
  ⟨Real.sin s, Real.cos s⟩

/-- The unit vectors depend continuously on the number. -/
private theorem continuous_dir : Continuous dir := by
  have h : dir = fun s => (Real.sin s : ℂ) + Real.cos s * I := funext fun s => mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

/-- They have length one. -/
private theorem norm_dir (s : ℝ) : ‖dir s‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq, normSq_apply,
    ← sq, ← sq]
  exact Real.sin_sq_add_cos_sq s

/-- An exponential factor turns the unit vectors. -/
private theorem dir_mul_exp (s : ℝ) (z : ℂ) : dir s * exp z = Real.exp z.re * dir (s - z.im) := by
  refine Complex.ext ?_ ?_
  · simp only [dir, mul_re, exp_re, exp_im, Real.sin_sub, ofReal_re, ofReal_im]
    ring
  · simp only [dir, mul_im, exp_re, exp_im, Real.cos_sub, ofReal_re, ofReal_im]
    ring

/-- **The homeomorphism turns once** along small circles: it is carried to the identity by shifting
it up. -/
private theorem exists_turn {θ : ℂ ≃ₜ ℂ} (hθ : ∀ z, 0 ≤ z.im → θ z = z) (p : ℂ) {r : ℝ}
    (hr : 0 < r) : ∃ G : ℝ → ℝ, Continuous G ∧ (∀ s, G (s + 2 * π) = G s + 2 * π) ∧
      ∀ s, ∃ c : ℝ, 0 < c ∧ θ (p + r * dir s) - θ p = c * dir (G s) := by
  let H (z : ℂ × ℝ) : ℂ := θ (z.1 + ((1 - z.2) * (|p.im| + r) : ℝ) * I) -
    θ (p + ((1 - z.2) * (|p.im| + r) : ℝ) * I)
  obtain ⟨ψ, hψ, h⟩ := exists_log_of_homotopy (isCompact_sphere p r) H (by fun_prop)
    fun z hz hz0 => by
      have h1 := hz.1
      rw [add_right_cancel (θ.injective (sub_eq_zero.1 hz0)), mem_sphere, dist_self] at h1
      exact hr.ne h1
  have h' (z) (hz : z ∈ sphere p r) : θ z - θ p = (z - p) * exp (ψ z) := by
    have h1 : |z.im - p.im| ≤ r := by
      rw [← sub_im]
      exact (abs_im_le_norm _).trans (dist_eq_norm z p ▸ (mem_sphere.1 hz).le)
    have h2 : H (z, 0) = z - p := by
      simp only [H]
      rw [hθ, hθ, add_sub_add_right_eq_sub]
      · simp
        linarith [neg_abs_le p.im]
      · simp
        linarith [neg_abs_le p.im, neg_abs_le (z.im - p.im)]
    rw [← h2, ← h z hz]
    simp [H]
  have hw (s : ℝ) : p + r * dir s ∈ sphere p r := by simp [norm_dir, hr.le]
  refine ⟨fun s => s - (ψ (p + r * dir s)).im, continuous_id.sub (continuous_im.comp
    (hψ.comp_continuous (continuous_const.add (continuous_const.mul continuous_dir)) hw)),
    fun s => ?_, fun s => ⟨r * Real.exp (ψ (p + r * dir s)).re, by positivity, ?_⟩⟩
  · have h1 : dir (s + 2 * π) = dir s := by simp [dir]
    simp only [h1]
    ring
  · rw [h' _ (hw s), add_sub_cancel_left, mul_assoc, dir_mul_exp]
    push_cast
    ring

/-- **The legs are met one after the other.** -/
private theorem exists_order {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {θ : ℂ ≃ₜ ℂ} (hθ : ∀ z, 0 ≤ z.im → θ z = z) {p q : ℂ} (hpq : θ p = q)
    (h : ∀ᶠ w in 𝓝 p, (w = p ∨ ∃ i < m, w ∈ segment ℝ p (p + x i + I)) ↔
      (θ w = q ∨ ∃ i < n, θ w ∈ segment ℝ q (q + y i + I))) :
    ∃ J : ℤ → ℤ, (∀ k, J (k + 1) ≤ J k + 1) ∧ (∀ k, J (k + m) = J k + n) ∧
      ∀ i < m, ∀ᶠ w in 𝓝[segment ℝ p (p + x i + I)] p,
        θ w ∈ segment ℝ q (q + y (J i % n).toNat + I) := by
  have h1 : ∀ᶠ w in 𝓝 p, ‖θ w - q‖ < 1 := by
    have : Tendsto (fun w => ‖θ w - q‖) (𝓝 p) (𝓝 ‖θ p - q‖) :=
      (θ.continuous.sub continuous_const).norm.tendsto p
    rw [hpq, sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨r, hr0, hr⟩ := nhds_basis_closedBall.eventually_iff.1
    ((h.and h1).and (ball_mem_nhds p one_pos))
  have hstar : ∀ w ∈ closedBall p r, w ≠ p →
      ((∃ i < m, 0 < (w - p).im ∧ (w - p).re = x i * (w - p).im) ↔
        ∃ i < n, 0 < (θ w - q).im ∧ (θ w - q).re = y i * (θ w - q).im) := fun w hw hwp => by
    have hq : θ w ≠ q := fun h => hwp (θ.injective (h.trans hpq.symm))
    have h2 : ‖w - p‖ < 1 := dist_eq_norm w p ▸ (hr hw).2
    simpa only [mem_segment_iff h2, mem_segment_iff (hr hw).1.2, hwp, hq, false_or]
      using (hr hw).1.1
  obtain ⟨G, hG, hG2, hθG⟩ := exists_turn hθ p hr0
  have hleg (c : ℝ) (hc : 0 < c) (s a : ℝ) : 0 < ((c : ℂ) * dir s).im ∧
      ((c : ℂ) * dir s).re = a * ((c : ℂ) * dir s).im ↔
        0 < Real.cos s ∧ Real.sin s = a * Real.cos s := by
    simp [dir, hc, mul_left_comm a c, hc.ne']
  have hball (s : ℝ) : p + r * dir s ∈ closedBall p r := by simp [norm_dir, abs_of_pos hr0]
  have hGr (s : ℝ) : G s ∈ range (angle n y) ↔ s ∈ range (angle m x) := by
    have h2 : p + r * dir s ∈ closedBall p r := hball s
    have h3 := hstar _ h2 (by simp [← norm_ne_zero_iff, norm_dir, hr0.ne'])
    obtain ⟨c, hc, h4⟩ := hθG s
    rw [← hpq, h4, add_sub_cancel_left] at h3
    simp only [hleg _ hr0, hleg _ hc] at h3
    rw [mem_range_angle_iff hm, mem_range_angle_iff hn, h3]
  obtain ⟨J, hJ, hJ1, hJm⟩ := exists_index (strictMono_angle hm hx) (strictMono_angle hn hy)
    (angle_add hm x) (angle_add hn y) hG hG2 hGr
  refine ⟨J, hJ1, hJm, fun i hi => ?_⟩
  -- a leg goes into one leg
  set j := (J i % n).toNat
  let S : Set ℂ := closedBall p r ∩ {w | 0 < (w - p).im ∧ (w - p).re = x i * (w - p).im}
  have hS : Convex ℝ S := (convex_closedBall p r).inter fun a ha b hb s t hs ht hst => by
    have h2 : s • a + t • b - p = s • (a - p) + t • (b - p) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    have h3 : (s • a + t • b - p).im = s * (a - p).im + t * (b - p).im := by
      rw [h2]
      simp
    have h4 : (s • a + t • b - p).re = s * (a - p).re + t * (b - p).re := by
      rw [h2]
      simp
    refine ⟨?_, by rw [h3, h4, ha.2, hb.2]; ring⟩
    rw [h3]
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa using hb.1
    · exact add_pos_of_pos_of_nonneg (mul_pos hs ha.1) (mul_nonneg ht hb.1.le)
  have hSn (w) (hw : w ∈ S) : ∃ k < n, 0 < (θ w - q).im ∧ (θ w - q).re = y k * (θ w - q).im :=
    (hstar w hw.1 fun h => by simpa [h] using hw.2.1).1 ⟨i, hi, hw.2⟩
  have hg : ((fun w => (θ w - q).re / (θ w - q).im) '' S).Subsingleton := by
    refine ((finite_lt_nat n).image y).countable.isTotallyDisconnected _ ?_
      (hS.isPreconnected.image _ ?_)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨k, hk, h2, h3⟩ := hSn w hw
      exact ⟨k, hk, (eq_div_of_mul_eq h2.ne' h3.symm)⟩
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => by
        obtain ⟨k, hk, h2, h3⟩ := hSn w hw
        exact h2.ne'
  have hi0 : angle m x i = Real.arctan (x i) := by simpa using angle_apply (x := x) hi 0
  have hmem : p + r * dir (angle m x i) ∈ S := by
    refine ⟨hball _, ?_⟩
    rw [mem_ofPred_eq, add_sub_cancel_left, hleg _ hr0]
    exact cos_pos_and_sin_eq_iff.2 ⟨0, by simp [hi0]⟩
  have hj : (θ (p + r * dir (angle m x i)) - q).re / (θ (p + r * dir (angle m x i)) - q).im =
      y j := by
    obtain ⟨c, hc, h2⟩ := hθG (angle m x i)
    have h3 := (hleg c hc (G (angle m x i)) (y j)).2 (cos_pos_and_sin_eq_iff.2 ⟨J i / n, hJ i⟩)
    rw [← h2, hpq] at h3
    exact (div_eq_iff h3.1.ne').2 h3.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p hr0)]
    with w hw hwr
  rcases (mem_segment_iff (dist_eq_norm w p ▸ (hr hwr).2)).1 hw with rfl | hwS
  · rw [hpq]
    exact left_mem_segment _ _ _
  · obtain ⟨k, hk, h2, h3⟩ := hSn w ⟨hwr, hwS⟩
    exact (mem_segment_iff (hr hwr).1.2).2 (Or.inr ⟨h2, (div_eq_iff h2.ne').1
      ((hg ⟨w, ⟨hwr, hwS⟩, rfl⟩ ⟨_, hmem, rfl⟩).trans hj)⟩)

/-- A star with a leg is not carried to a single point. -/
private theorem pos_of_pos {m n : ℕ} {x y : ℕ → ℝ} {θ : ℂ ≃ₜ ℂ} {p q : ℂ} (hpq : θ p = q)
    (h : ∀ᶠ w in 𝓝 p, (w = p ∨ ∃ i < m, w ∈ segment ℝ p (p + x i + I)) ↔
      (θ w = q ∨ ∃ i < n, θ w ∈ segment ℝ q (q + y i + I))) (hn : 0 < n) : 0 < m := by
  have h1 : Tendsto (fun t : ℝ => θ.symm (q + t * (y 0 + I))) (𝓝[>] 0) (𝓝 p) := by
    have h2 : Continuous fun t : ℝ => θ.symm (q + t * (y 0 + I)) := by fun_prop
    simpa [θ.symm_apply_eq.2 hpq.symm] using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h2, h3, h4⟩ := ((h1.eventually h).and (Ioc_mem_nhdsGT one_pos)).exists
  rw [θ.apply_symm_apply] at h2
  have h5 : q + t * (y 0 + I) ∈ segment ℝ q (q + y 0 + I) := by
    rw [segment_eq_image']
    refine ⟨t, ⟨h3.le, h4⟩, ?_⟩
    simp only [real_smul]
    ring
  rcases h2.2 (Or.inr ⟨0, hn, h5⟩) with h5 | ⟨i, hi, -⟩
  · rw [θ.symm_apply_eq, hpq, add_eq_left, mul_eq_zero] at h5
    rcases h5 with h5 | h5
    · exact absurd (ofReal_eq_zero.1 h5) h3.ne'
    · simpa using congrArg im h5
  · omega

/-- **The order of the legs.** A homeomorphism of the plane that fixes the upper half plane and
carries a star with upward legs, near its centre, onto such a star keeps the order of the legs up to
a rotation. -/
theorem exists_rotation {m n : ℕ} {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y) {θ : ℂ ≃ₜ ℂ}
    (hθ : ∀ z, 0 ≤ z.im → θ z = z) {p q : ℂ} (hpq : θ p = q)
    (h : ∀ᶠ w in 𝓝 p, (w = p ∨ ∃ i < m, w ∈ segment ℝ p (p + x i + I)) ↔
      (θ w = q ∨ ∃ i < n, θ w ∈ segment ℝ q (q + y i + I))) :
    m = n ∧ ∃ k, ∀ i < n, ∀ᶠ w in 𝓝[segment ℝ p (p + x i + I)] p,
      θ w ∈ segment ℝ q (q + y ((i + k) % n) + I) := by
  have h' : ∀ᶠ w in 𝓝 q, (w = q ∨ ∃ i < n, w ∈ segment ℝ q (q + y i + I)) ↔
      (θ.symm w = p ∨ ∃ i < m, θ.symm w ∈ segment ℝ p (p + x i + I)) := by
    have h1 : Tendsto θ.symm (𝓝 q) (𝓝 p) := by
      simpa [θ.symm_apply_eq.2 hpq.symm] using θ.symm.continuous.tendsto q
    filter_upwards [h1.eventually h] with w hw
    rw [θ.apply_symm_apply] at hw
    exact hw.symm
  have hp : θ.symm q = p := θ.symm_apply_eq.2 hpq.symm
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨?_, 0, fun i hi => absurd hi i.not_lt_zero⟩
    by_contra hm
    exact lt_irrefl 0 (pos_of_pos hp h' (Nat.pos_of_ne_zero hm))
  have hm := pos_of_pos hpq h hn
  have key {J : ℤ → ℤ} (h1 : ∀ k, J (k + 1) ≤ J k + 1) (k : ℤ) (i : ℕ) :
      J (k + i) ≤ J k + i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h2 := h1 (k + i)
      push_cast
      rw [← add_assoc, ← add_assoc]
      linarith
  obtain ⟨J, h1, h2, h3⟩ := exists_order hm hn hx hy hθ hpq h
  obtain ⟨J', h1', h2', -⟩ := exists_order hn hm hy hx (θ := θ.symm)
    (fun z hz => θ.symm_apply_eq.2 (hθ z hz).symm) hp h'
  obtain rfl : m = n := by
    have h4 := key h1 0 m
    have h5 := key h1' 0 n
    rw [h2] at h4
    rw [h2'] at h5
    omega
  refine ⟨rfl, (J 0 % m).toNat, fun i hi => ?_⟩
  have h4 : J i = J 0 + i := by
    have h5 := key h1 0 i
    have h6 := key h1 i (m - i)
    rw [Nat.cast_sub hi.le, add_sub_cancel, ← zero_add (m : ℤ), h2] at h6
    rw [zero_add] at h5
    omega
  have h5 : (J i % m).toNat = (i + (J 0 % m).toNat) % m := by
    have h6 := Int.emod_nonneg (J 0) (b := m) (by omega)
    rw [h4, ← Int.emod_add_emod, ← Int.toNat_of_nonneg h6, ← Nat.cast_add, ← Int.natCast_mod,
      Int.toNat_natCast, Int.toNat_natCast, add_comm]
  rw [← h5]
  exact h3 i hi

end Jordan
