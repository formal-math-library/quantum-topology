/-
Linking numbers of Schubert's two-bridge links.
-/
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# Linking numbers of Schubert's two-bridge links

For even `p` the link `b(p, q)` has two components.  One of them passes `p / 2` times beneath the
bridge of the other, and the linking number is the sum of the signs `(-1) ^ ⌊k q / p⌋` of these
passages.

## Main results

* `Knot.PillowLink.linkingIntegral_track`: the sum as a Gauss linking integral.
* `Knot.PillowLink.exists_inPosition_sphereLinkingNumber`: a link with this linking number.
-/

open Real Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot.PillowLink

variable {p : ℕ} {q : ℤ}

/-! ### Curves of rays in three-space -/

/-- The ray of three-space over the point `(x, y)` of the pillowcase. -/
def ray (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (π * y), -(sin (π * x) * sin (π * y)), cos (π * x)]

/-- The rays over the curve that begins at the bridge `c`. -/
def track (p : ℕ) (q c : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := ray (across q t) (along p c t)

/-- Points over the pillowcase on the equator in place of rays of three-space. -/
theorem lift_eq_smul_of_ray {x y x' y' μ : ℝ} (h : ray x y = μ • ray x' y') :
    lift x y 0 = μ • lift x' y' 0 := by
  have e : ∀ i, ray x y i = μ * ray x' y' i := fun i => by rw [h]; rfl
  have h1 : -(sin (π * x) * sin (π * y)) = μ * -(sin (π * x') * sin (π * y')) := e 1
  ext i
  fin_cases i
  · exact e 2
  · exact e 0
  · exact (mul_zero μ).symm
  · show sin (π * x) * sin (π * y) = μ * (sin (π * x') * sin (π * y'))
    linarith

/-- The rays are not zero. -/
theorem ray_ne_zero (x y : ℝ) : ray x y ≠ 0 := fun h =>
  lift_ne_zero x y 0 (by
    rw [lift_eq_smul_of_ray (μ := 0) (x' := x) (y' := y) (by rw [h, zero_smul]), zero_smul])

/-- For even `p` the curves close after one period. -/
theorem lift_add_int_mul_two_pi (hq : Odd q) (hp : Even p) (c k : ℤ) (t h : ℝ) :
    lift (across q (t + k * (2 * π))) (along p c (t + k * (2 * π))) h =
      lift (across q t) (along p c t) h := by
  obtain ⟨m, rfl⟩ := hq
  obtain ⟨r, rfl⟩ := hp
  refine lift_eq_iff.2 ⟨rfl, k * m, k * r, .inl ⟨?_, ?_⟩⟩
  · rw [across_add_int_mul_two_pi]
    push_cast
    ring
  · rw [along_add_int_mul_two_pi]
    push_cast
    ring

/-- Where one component runs over or beneath the other, one of them is above the equator and the
other one below it. -/
theorem sin_of_track_eq_smul (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p) {s t μ : ℝ}
    (hμ : 0 < μ) (h : track p q 0 s = μ • track p q 1 t) :
    μ = 1 ∧ (0 < sin s ∧ sin t < 0 ∨ sin s < 0 ∧ 0 < sin t) := by
  have e := lift_eq_smul_of_ray h
  obtain rfl := eq_one_of_lift_eq_smul hμ e
  rw [one_smul] at e
  refine ⟨rfl, ?_⟩
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi s
  obtain ⟨m, t, ht, rfl⟩ := exists_add_int_mul_two_pi t
  rw [lift_add_int_mul_two_pi hq hp, lift_add_int_mul_two_pi hq hp] at e
  rw [sin_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have key : ∀ {s t : ℝ}, (s ∈ Icc 0 π ∧ t ∈ Icc 0 π ∨ s ∈ Icc π (2 * π) ∧ t ∈ Icc π (2 * π)) →
      lift (across q s) (along p (0 : ℤ) s) 0 ≠ lift (across q t) (along p (1 : ℤ) t) 0 :=
    fun hst e => by
      have := (eq_of_lift_eq hc hq hst e).2
      omega
  have hpi := pi_pos
  have h0 : ∀ c : ℤ, lift (across q 0) (along p c 0) 0 =
      lift (across q (2 * π)) (along p c (2 * π)) 0 := fun c => by
    simpa using (lift_add_int_mul_two_pi hq hp c 1 0 0).symm
  have hneg : ∀ {s : ℝ}, π < s → s < 2 * π → sin s < 0 := fun {s} h1 h2 => by
    have := sin_pos_of_pos_of_lt_pi (x := s - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this
    linarith
  rcases le_or_gt s π with h1 | h1
  · have h2 : π < t := by
      by_contra! h2
      exact key (.inl ⟨⟨hs.1, h1⟩, ht.1, h2⟩) e
    refine .inl ⟨sin_pos_of_pos_of_lt_pi (hs.1.lt_of_ne ?_) (h1.lt_of_ne ?_), hneg h2 ht.2⟩
    · rintro rfl
      exact key (.inr ⟨⟨by linarith, le_rfl⟩, h2.le, ht.2.le⟩) ((h0 0).symm.trans e)
    · rintro rfl
      exact key (.inr ⟨⟨le_rfl, by linarith⟩, h2.le, ht.2.le⟩) e
  · have h2 : t < π := by
      by_contra! h2
      exact key (.inr ⟨⟨h1.le, hs.2.le⟩, h2, ht.2.le⟩) e
    refine .inr ⟨hneg h1 hs.2, sin_pos_of_pos_of_lt_pi (ht.1.lt_of_ne ?_) h2⟩
    rintro rfl
    exact key (.inr ⟨⟨h1.le, hs.2.le⟩, by linarith, le_rfl⟩) (e.trans (h0 1))

/-- For even `p` the curves of rays close after one period. -/
theorem track_add_int_mul_two_pi (hq : Odd q) (hp : Even p) (c k : ℤ) (t : ℝ) :
    track p q c (t + k * (2 * π)) = track p q c t := by
  have e : ∀ i, lift (across q (t + k * (2 * π))) (along p c (t + k * (2 * π))) 0 i =
      lift (across q t) (along p c t) 0 i := fun i => by
    rw [lift_add_int_mul_two_pi hq hp]
  ext i
  fin_cases i
  · exact e 1
  · exact congrArg Neg.neg (e 3)
  · exact e 0

/-! ### The passages -/

/-- The inner points of the arcs beneath the equator are not corners. -/
theorem sin_passage_ne_zero (hc : IsCoprime (p : ℤ) q) {k : ℤ} (hk : 0 < k) (hkp : k < p) :
    sin (π * (1 - q * (k / p))) ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := exists_intCast_eq h
  have hp : (p : ℝ) ≠ 0 := by
    have : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
    exact this.ne'
  have h1 : (q * k : ℝ) = p * (1 - n) := by
    field_simp at hn
    linarith
  have h2 : q * k = p * (1 - n) := by exact_mod_cast h1
  have h3 := Int.le_of_dvd hk (hc.dvd_of_dvd_mul_left (Dvd.intro _ h2.symm))
  omega

/-- The cosine and the sine over the bridge `1`. -/
theorem cos_sin_odd (j : ℤ) :
    cos (π * -((2 * j + 1 : ℤ) : ℝ)) = -1 ∧ sin (π * -((2 * j + 1 : ℤ) : ℝ)) = 0 := by
  rw [show π * -((2 * j + 1 : ℤ) : ℝ) = π + (-(j + 1) : ℤ) * (2 * π) by push_cast; ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_pi, sin_pi]
  exact ⟨rfl, rfl⟩

/-- The curve that begins at the bridge `0` passes beneath the bridge `1` at the points `k / p` of
its lower arc, `k` odd, and nowhere else. -/
theorem exists_passages (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p) :
    ∃ σ τ : ℕ → ℝ, (∀ j < p / 2, σ j ∈ Ioo 0 π ∧ τ j ∈ Ioo 0 π ∧
        clock (σ j) = ((2 * j + 1 : ℤ) : ℝ) / p ∧ track p q 0 (σ j + π) = track p q 1 (τ j)) ∧
      ∀ s t, sin s < 0 → 0 < sin t → track p q 0 s = track p q 1 t →
        ∃ j < p / 2, (∃ m : ℤ, s = σ j + π + m * (2 * π)) ∧ ∃ n : ℤ, t = τ j + n * (2 * π) := by
  obtain ⟨θ, hθ⟩ := exists_orderIso_clock
  have hpi := pi_pos
  have hθ' : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → θ y ∈ Ioo 0 π ∧ clock (θ y) = y := fun {y} hy => by
    obtain ⟨h1, h2⟩ := hθ y (Ioo_subset_Icc_self hy)
    refine ⟨⟨h1.1.lt_of_ne fun e => ?_, h1.2.lt_of_ne fun e => ?_⟩, h2⟩
    · rw [← e, clock_zero] at h2
      exact hy.1.ne h2
    · rw [e, clock_pi] at h2
      exact hy.2.ne' h2
  have hup : ∀ {t : ℝ}, t ∈ Ioo 0 π → track p q 1 t = ray (clock t) 1 := fun {t} ht => by
    rw [track, across_of_mem (Ioo_subset_Icc_self ht), along_of_mem (Ioo_subset_Icc_self ht),
      Int.cast_one]
  have hlo : ∀ {t : ℝ}, t ∈ Ioo 0 π →
      track p q 0 (t + π) = ray (1 - q * clock t) (-(p * clock t)) := fun {t} ht => by
    rw [track, across_add_pi (Ioo_subset_Icc_self ht), along_add_pi, Int.cast_zero, zero_sub]
  refine ⟨fun j => θ (((2 * j + 1 : ℤ) : ℝ) / p),
    fun j => θ (arccos (cos (π * (1 - q * (((2 * j + 1 : ℤ) : ℝ) / p)))) / π), fun j hj => ?_,
    fun s t hs ht h => ?_⟩
  · have hk : (0 : ℤ) < 2 * j + 1 := by omega
    have hkp : (2 * j + 1 : ℤ) < p := by
      obtain ⟨r, rfl⟩ := hp
      omega
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
    obtain ⟨h1, h2⟩ := hθ' (y := ((2 * j + 1 : ℤ) : ℝ) / p)
      ⟨div_pos (Int.cast_pos.2 hk) hp0, (div_lt_one hp0).2 (by exact_mod_cast hkp)⟩
    have hs := sin_passage_ne_zero hc hk hkp
    have hs2 := sin_sq_add_cos_sq (π * (1 - q * (((2 * j + 1 : ℤ) : ℝ) / p)))
    have hs3 : 0 < sin (π * (1 - q * (((2 * j + 1 : ℤ) : ℝ) / p))) ^ 2 := by positivity
    have hc1 : cos (π * (1 - q * (((2 * j + 1 : ℤ) : ℝ) / p))) < 1 := by nlinarith
    have hc2 : -1 < cos (π * (1 - q * (((2 * j + 1 : ℤ) : ℝ) / p))) := by nlinarith
    obtain ⟨h3, h4⟩ := hθ' (y := arccos (cos (π * (1 - q * (((2 * j + 1 : ℤ) : ℝ) / p)))) / π)
      ⟨div_pos (arccos_pos.2 hc1) hpi, (div_lt_one hpi).2 (arccos_lt_pi.2 hc2)⟩
    have hodd := cos_sin_odd j
    refine ⟨h1, h3, h2, ?_⟩
    rw [hup h3, hlo h1, h2, h4, ray, ray, mul_div_cancel₀ _ hpi.ne', mul_div_cancel₀ _ hp0.ne',
      cos_arccos hc2.le hc1.le, mul_one, sin_pi, cos_pi, hodd.1, hodd.2, mul_zero, mul_zero]
  · obtain ⟨m, s, hs', rfl⟩ := exists_add_int_mul_two_pi s
    obtain ⟨n, t, ht', rfl⟩ := exists_add_int_mul_two_pi t
    rw [track_add_int_mul_two_pi hq hp, track_add_int_mul_two_pi hq hp] at h
    rw [sin_add_int_mul_two_pi] at hs ht
    have ht1 : t ∈ Ioo 0 π := by
      refine ⟨ht'.1.lt_of_ne (by rintro rfl; simp at ht), ?_⟩
      by_contra! h1
      have := sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith) (by linarith [ht'.2])
      rw [sin_sub_pi] at this
      linarith
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo 0 π, r + π = s := by
      refine ⟨s - π, ⟨?_, by linarith [hs'.2]⟩, by ring⟩
      by_contra! h1
      exact hs.not_ge (sin_nonneg_of_nonneg_of_le_pi hs'.1 (by linarith))
    rw [hup ht1, hlo hr] at h
    have e : ∀ i, ray (1 - q * clock r) (-(p * clock r)) i = ray (clock t) 1 i := fun i => by rw [h]
    have e0 : cos (π * -(p * clock r)) = cos (π * 1) := e 0
    have e2 : cos (π * (1 - q * clock r)) = cos (π * clock t) := e 2
    have hr1 := clock_mem_Ioo hr
    have ht2 := clock_mem_Ioo ht1
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (p : ℝ) * clock r = 2 * a + 1 := by
      obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 e0
      · refine ⟨k - 1, mul_left_cancel₀ hpi.ne' ?_⟩
        push_cast
        linarith
      · refine ⟨-k, mul_left_cancel₀ hpi.ne' ?_⟩
        push_cast
        linarith
    have hp0 : (0 : ℝ) < p := by
      rcases p.eq_zero_or_pos with rfl | h0
      · rw [Nat.cast_zero, zero_mul] at ha
        have : 0 = 2 * a + 1 := by exact_mod_cast ha
        omega
      · exact_mod_cast h0
    have ha0 : 0 < 2 * a + 1 := by
      have : (0 : ℝ) < 2 * a + 1 := ha ▸ mul_pos hp0 hr1.1
      exact_mod_cast this
    have hap : 2 * a + 1 < p := by
      have : (2 * a + 1 : ℝ) < p := ha ▸ (mul_lt_iff_lt_one_right hp0).2 hr1.2
      exact_mod_cast this
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    have hj : clock r = ((2 * j + 1 : ℤ) : ℝ) / p := by
      rw [eq_div_iff hp0.ne', mul_comm, ha]
      push_cast
      rfl
    have hinj : ∀ {t y : ℝ}, t ∈ Ioo 0 π → clock t = y → t = θ y := fun {t y} ht hy => by
      obtain ⟨h1, h2⟩ := hθ' (y := y) (hy ▸ clock_mem_Ioo ht)
      exact strictMonoOn_clock.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self h1)
        (hy.trans h2.symm)
    refine ⟨j, by omega, ⟨m, congrArg (· + π + m * (2 * π)) (hinj hr hj)⟩, n,
      congrArg (· + n * (2 * π)) (hinj ht1 ?_)⟩
    rw [← hj, e2, arccos_cos (mul_nonneg hpi.le ht2.1.le) (mul_le_of_le_one_right hpi.le ht2.2.le),
      mul_div_cancel_left₀ _ hpi.ne']

/-- The sign of a passage. -/
theorem neg_one_zpow_mul_sin_pos (hc : IsCoprime (p : ℤ) q) {k : ℤ} (hk : 0 < k) (hkp : k < p) :
    0 < (-1 : ℝ) ^ (k * q / p) * sin (π * (1 - q * (k / p))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
  have hs := sin_passage_ne_zero hc hk hkp
  set n := k * q / p with hn
  have h1 : k * q % p + p * n = k * q := Int.emod_add_mul_ediv _ _
  have h2 : ((k * q % p : ℤ) : ℝ) + p * n = k * q := by exact_mod_cast h1
  have h3 : π * (1 - q * (k / p)) = π - (π * (((k * q % p : ℤ) : ℝ) / p) + n * π) := by
    field_simp
    linarith
  have h4 : sin (π * (1 - q * (k / p))) =
      (-1) ^ n * sin (π * (((k * q % p : ℤ) : ℝ) / p)) := by
    rw [h3, sin_pi_sub, sin_add_int_mul_pi]
  have h5 : 0 ≤ sin (π * (((k * q % p : ℤ) : ℝ) / p)) := by
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (div_nonneg ?_ hp.le))
      (mul_le_of_le_one_right pi_pos.le ((div_le_one hp).2 ?_))
    · exact_mod_cast Int.emod_nonneg _ (by omega)
    · exact_mod_cast (Int.emod_lt_of_pos _ (by omega)).le
  have h6 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_zpow]
    simp
  rw [h4, ← mul_assoc, h6, one_mul]
  refine h5.lt_of_ne fun h => hs ?_
  rw [h4, ← h, mul_zero]

/-! ### The linking integral -/

/-- The curves of rays are smooth. -/
theorem contDiff_track (p : ℕ) (q c : ℤ) : ContDiff ℝ ∞ (track p q c) := by
  have hx : ContDiff ℝ ∞ fun t => π * across q t := contDiff_const.mul (contDiff_across q)
  have hy : ContDiff ℝ ∞ fun t => π * along p c t := contDiff_const.mul (contDiff_along p c)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_cos.comp hy
  · exact ((contDiff_sin.comp hx).mul (contDiff_sin.comp hy)).neg
  · exact contDiff_cos.comp hx

/-- The velocity of a curve of rays, by coordinates. -/
theorem deriv_track (p : ℕ) (q c : ℤ) (t : ℝ) {x' y' : ℝ}
    (hx : total⁻¹ * speed t - q * (total⁻¹ * speed (t - π)) = x')
    (hy : -(p * (total⁻¹ * speed (t - π))) = y') (i : Fin 3) :
    deriv (track p q c) t i = ![-sin (π * along p c t) * (π * y'),
      -(cos (π * across q t) * (π * x') * sin (π * along p c t) +
        sin (π * across q t) * (cos (π * along p c t) * (π * y'))),
      -sin (π * across q t) * (π * x')] i := by
  have hd : HasDerivAt (fun s => clock (s - π)) (total⁻¹ * speed (t - π)) t := by
    simpa using (hasDerivAt_clock (t - π)).comp_sub_const t π
  have dx : HasDerivAt (fun s => π * across q s) (π * x') t :=
    hx ▸ ((hasDerivAt_clock t).sub (hd.const_mul _)).const_mul π
  have dy : HasDerivAt (fun s => π * along p c s) (π * y') t :=
    hy ▸ ((hd.const_mul _).const_sub _).const_mul π
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_track p q c).differentiable (by simp) t).hasDerivAt
  refine h.unique ?_
  fin_cases i
  · exact dy.cos
  · exact (dx.sin.mul dy.sin).neg
  · exact dx.cos

/-- The triple product of the velocities and the ray at a passage. -/
theorem tripleProduct_track {σ τ : ℝ} (hσ : σ ∈ Ioo 0 π) (hτ : τ ∈ Ioo 0 π)
    (hs : sin (π * -(p * clock σ)) = 0) (hcos : cos (π * -(p * clock σ)) = -1) :
    tripleProduct (deriv (track p q 0) (σ + π)) (deriv (track p q 1) τ) (track p q 1 τ) =
      -(π ^ 2 * p * (total⁻¹ * speed σ) * (total⁻¹ * speed τ) * sin (π * clock τ) *
        sin (π * (1 - q * clock σ))) := by
  have h0 : speed (σ + π) = 0 := expNegInvGlue.zero_of_nonpos (by
    rw [sin_add_pi]
    linarith [sin_pos_of_pos_of_lt_pi hσ.1 hσ.2])
  have h1 : speed (τ - π) = 0 := speed_eq_zero ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have d0 := deriv_track p q 0 (σ + π) (x' := -(q * (total⁻¹ * speed σ)))
    (y' := -(p * (total⁻¹ * speed σ))) (by rw [add_sub_cancel_right, h0]; ring)
    (by rw [add_sub_cancel_right])
  have d1 := deriv_track p q 1 τ (x' := total⁻¹ * speed τ) (y' := 0) (by rw [h1]; ring)
    (by rw [h1]; ring)
  rw [across_add_pi (Ioo_subset_Icc_self hσ), along_add_pi, Int.cast_zero, zero_sub, hs, hcos] at d0
  rw [across_of_mem (Ioo_subset_Icc_self hτ), along_of_mem (Ioo_subset_Icc_self hτ), Int.cast_one,
    mul_one, sin_pi, cos_pi] at d1
  have e1 : ∀ i, track p q 1 τ i = ![-1, 0, cos (π * clock τ)] i := fun i => by
    rw [track, across_of_mem (Ioo_subset_Icc_self hτ), along_of_mem (Ioo_subset_Icc_self hτ),
      Int.cast_one]
    fin_cases i <;> simp [ray]
  simp only [tripleProduct, d0, d1, e1, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Where positive multiples of the two curves of rays meet, the factors agree. -/
theorem eq_of_smul_track_eq (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p) {s t a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a • track p q 0 s = b • track p q 1 t) :
    a = b ∧ track p q 0 s = track p q 1 t ∧ (0 < sin s ∧ sin t < 0 ∨ sin s < 0 ∧ 0 < sin t) := by
  have e : track p q 0 s = (a⁻¹ * b) • track p q 1 t := by
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  obtain ⟨h1, h2⟩ := sin_of_track_eq_smul hc hq hp (mul_pos (inv_pos.2 ha) hb) e
  refine ⟨?_, by rw [e, h1, one_smul], h2⟩
  field_simp at h1
  exact h1.symm

/-- At heights that are constant near the passages the linking integral is the sum of their
signs. -/
theorem exists_linkingIntegral_eq (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ t, 0 < R t) ∧ (∀ t, R (t + 2 * π) = R t) ∧
      (∀ s t, 0 < sin s → sin t < 0 → R t < R s) ∧
      linkingIntegral (fun s => R s • track p q 0 s) (fun t => R t • track p q 1 t) =
        4 * π * ∑ j ∈ Finset.range (p / 2), (-1 : ℝ) ^ ((2 * j + 1) * q / p) := by
  obtain ⟨σ, τ, hστ, honly⟩ := exists_passages hc hq hp
  have hpi := pi_pos
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ j ∈ Finset.range (p / 2), ε < sin (τ j)) ∧ 0 < ε := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (p / 2), ε < sin (τ j) :=
      (Finset.eventually_all _).2 fun j hj => by
        obtain ⟨-, h, -⟩ := hστ j (Finset.mem_range.1 hj)
        exact (eventually_lt_nhds (sin_pos_of_pos_of_lt_pi h.1 h.2)).filter_mono nhdsWithin_le_nhds
    exact (h.and self_mem_nhdsWithin).exists
  set R : ℝ → ℝ := fun t => 1 + smoothTransition (sin t / ε) with hR
  have hlo : ∀ {t}, sin t ≤ 0 → R t = 1 := fun {t} h => by
    rw [hR]
    simp [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hε0.le)]
  have hup : ∀ {t}, ε ≤ sin t → R t = 2 := fun {t} h => by
    rw [hR]
    simp only [smoothTransition.one_of_one_le ((one_le_div hε0).2 h)]
    norm_num
  have hpos : ∀ {t}, 0 < sin t → 1 < R t := fun {t} h =>
    lt_add_of_pos_right _ (smoothTransition.pos_of_pos (div_pos h hε0))
  have h1 : ∀ t, 1 ≤ R t := fun t => le_add_of_nonneg_right (smoothTransition.nonneg _)
  have hRs : ContDiff ℝ ∞ R :=
    contDiff_const.add (smoothTransition.contDiff.comp (contDiff_sin.div_const ε))
  have hper : ∀ t, R (t + 2 * π) = R t := fun t => by simp only [hR, sin_add_two_pi]
  refine ⟨R, hRs, fun t => zero_lt_one.trans_le (h1 t), hper,
    fun s t hs ht => (hlo ht.le).trans_lt (hpos hs), ?_⟩
  have htr : ∀ c : ℤ, ContDiff ℝ 2 fun x : ℝ × ℝ => track p q c x.2 := fun c =>
    ((contDiff_track p q c).of_le ENat.LEInfty.out).comp contDiff_snd
  have hR2 : ContDiff ℝ 2 fun x : ℝ × ℝ => R x.2 := (hRs.of_le ENat.LEInfty.out).comp contDiff_snd
  have htp : ∀ (c : ℤ) t, track p q c (t + 2 * π) = track p q c t := fun c t => by
    simpa using track_add_int_mul_two_pi hq hp c 1 t
  -- the passages
  have hcr : ∀ j < p / 2, ∃ c > 0, tripleProduct
      (deriv (fun s => R s • track p q 0 s) (σ j + π))
      (deriv (fun t => ((1 / 2 - 0) * R t) • track p q 1 t) (τ j))
      (deriv (fun _ : ℝ => R (σ j + π) • track p q 0 (σ j + π)) 0 -
        deriv (fun u : ℝ => ((1 / 2 - u) * R (τ j)) • track p q 1 (τ j)) 0) =
        -(c * (-1 : ℝ) ^ ((2 * j + 1) * q / p)) := fun j hj => by
    obtain ⟨h2, h3, h4, -⟩ := hστ j hj
    have hj' := hε j (Finset.mem_range.2 hj)
    have hk : (0 : ℤ) < 2 * j + 1 := by omega
    have hkp : (2 * j + 1 : ℤ) < p := by
      obtain ⟨r, rfl⟩ := hp
      omega
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
    have d0 : deriv (fun s => R s • track p q 0 s) (σ j + π) = deriv (track p q 0) (σ j + π) := by
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [continuous_sin.continuousAt.eventually_lt continuousAt_const
        (show sin (σ j + π) < 0 by
          rw [sin_add_pi]
          linarith [sin_pos_of_pos_of_lt_pi h2.1 h2.2])] with s hs
      rw [hlo hs.le, one_smul]
    have d1 : deriv (fun t => ((1 / 2 - 0) * R t) • track p q 1 t) (τ j) =
        deriv (track p q 1) (τ j) := by
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_sin.continuousAt hj'] with t ht
      rw [hup ht.le]
      norm_num
    have d2 : deriv (fun u : ℝ => ((1 / 2 - u) * R (τ j)) • track p q 1 (τ j)) 0 =
        -((2 : ℝ) • track p q 1 (τ j)) := by
      rw [hup hj'.le]
      refine ((((hasDerivAt_id 0).const_sub (1 / 2)).mul_const 2).smul_const _).deriv.trans ?_
      rw [neg_one_mul, neg_smul]
    have h5 : ∀ x y z : EuclideanSpace ℝ (Fin 3),
        tripleProduct x y ((2 : ℝ) • z) = 2 * tripleProduct x y z := fun x y z => by
      simp [tripleProduct, Matrix.det_fin_three]
      ring
    have h6 := neg_one_zpow_mul_sin_pos hc hk hkp
    have h7 : (-1 : ℝ) ^ ((2 * j + 1) * q / p) * (-1) ^ ((2 * j + 1) * q / p) = 1 := by
      rw [← mul_zpow]
      simp
    have h8 : p * clock (σ j) = ((2 * j + 1 : ℤ) : ℝ) := by rw [h4, mul_div_cancel₀ _ hp0.ne']
    rw [← h4] at h6
    rw [d0, d1, d2, deriv_const, zero_sub, neg_neg, h5, tripleProduct_track h2 h3
      (by rw [h8, (cos_sin_odd j).2]) (by rw [h8, (cos_sin_odd j).1])]
    have h9 := clock_mem_Ioo h3
    have h10 : 0 < sin (π * clock (τ j)) := sin_pos_of_pos_of_lt_pi (mul_pos hpi h9.1)
      (mul_lt_of_lt_one_right hpi h9.2)
    have h11 := mul_pos (inv_pos.2 total_pos) (speed_pos h2)
    have h12 := mul_pos (inv_pos.2 total_pos) (speed_pos h3)
    refine ⟨2 * (π ^ 2 * p * (total⁻¹ * speed (σ j)) * (total⁻¹ * speed (τ j)) *
      sin (π * clock (τ j))) * ((-1) ^ ((2 * j + 1) * q / p) * sin (π * (1 - q * clock (σ j)))),
      by positivity, ?_⟩
    linear_combination 2 * (π ^ 2 * p * (total⁻¹ * speed (σ j)) * (total⁻¹ * speed (τ j)) *
      sin (π * clock (τ j))) * sin (π * (1 - q * clock (σ j))) * h7
  have hsum : ∀ j < p / 2, Real.sign (tripleProduct
      (deriv (fun s => R s • track p q 0 s) (σ j + π))
      (deriv (fun t => ((1 / 2 - 0) * R t) • track p q 1 t) (τ j))
      (deriv (fun _ : ℝ => R (σ j + π) • track p q 0 (σ j + π)) 0 -
        deriv (fun u : ℝ => ((1 / 2 - u) * R (τ j)) • track p q 1 (τ j)) 0)) =
        -(-1 : ℝ) ^ ((2 * j + 1) * q / p) := fun j hj => by
    obtain ⟨c, hc0, h⟩ := hcr j hj
    rw [h]
    rcases Int.even_or_odd ((2 * j + 1) * q / p) with h | h
    · rw [h.neg_one_zpow, mul_one, Real.sign_of_neg (neg_neg_of_pos hc0)]
    · rw [h.neg_one_zpow, mul_neg_one, neg_neg, neg_neg, Real.sign_of_pos hc0]
  have hmem : ∀ x ∈ (Finset.range (p / 2)).image fun j => (σ j + π, τ j),
      ∃ j < p / 2, x = (σ j + π, τ j) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨j, Finset.mem_range.1 hj, rfl⟩
  have key := linkingIntegral_sub_eq_of_crossings (g₁ := fun _ s => R s • track p q 0 s)
    (g₂ := fun u t => ((1 / 2 - u) * R t) • track p q 1 t) (a := -(1 / 2)) (b := 1 / 2) (x₀ := 0)
    (y₀ := 0) (by norm_num) (by norm_num) (hR2.smul (htr 0))
    (((contDiff_const.sub contDiff_fst).mul hR2).smul (htr 1))
    (fun _ s => by simp only [hper, htp]) (fun _ t => by simp only [hper, htp])
    ((Finset.range (p / 2)).image fun j => (σ j + π, τ j))
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := hmem x hx
      obtain ⟨h2, h3, -⟩ := hστ j hj
      exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h3.1, by linarith [h3.2]⟩)
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := hmem x hx
      obtain ⟨h2, h3, -, h4⟩ := hστ j hj
      have h5 : sin (σ j + π) ≤ 0 := by
        rw [sin_add_pi]
        linarith [sin_pos_of_pos_of_lt_pi h2.1 h2.2]
      simp only [hlo h5, hup (hε j (Finset.mem_range.2 hj)).le, h4]
      norm_num)
    (fun u hu s t h => by
      rcases hu.2.eq_or_lt with rfl | hu2
      · rw [sub_self, zero_mul, zero_smul] at h
        exact absurd h (smul_ne_zero (zero_lt_one.trans_le (h1 s)).ne' (ray_ne_zero _ _))
      have hb : 0 < (1 / 2 - u) * R t :=
        mul_pos (by linarith) (zero_lt_one.trans_le (h1 t))
      obtain ⟨e, htr, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ :=
        eq_of_smul_track_eq hc hq hp (zero_lt_one.trans_le (h1 s)) hb h
      · rw [hlo ht.le, mul_one] at e
        linarith [hpos hs, hu.1]
      · obtain ⟨j, hj, hm, n, rfl⟩ := honly s t hs ht htr
        rw [hlo hs.le, hup (by
          rw [sin_add_int_mul_two_pi]
          exact (hε j (Finset.mem_range.2 hj)).le)] at e
        exact ⟨by linarith, _, Finset.mem_image_of_mem _ (Finset.mem_range.2 hj), hm, n, rfl⟩)
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := hmem x hx
      obtain ⟨c, hc0, h⟩ := hcr j hj
      rw [h]
      exact neg_ne_zero.2 (mul_ne_zero hc0.ne' (zpow_ne_zero _ (by norm_num))))
  have hzero : linkingIntegral (fun s => R s • track p q 0 s)
      (fun t => ((1 / 2 - 1 / 2 : ℝ) * R t) • track p q 1 t) = 0 := by
    simp only [sub_self, zero_mul, zero_smul]
    exact GaussLinking.gaussLinking_const_right _ _ _
  have hinj : Set.InjOn (fun j => (σ j + π, τ j)) (Finset.range (p / 2)) := fun i hi j hj e => by
    obtain ⟨h2, -, h3, -⟩ := hστ i (Finset.mem_range.1 hi)
    obtain ⟨-, -, h4, -⟩ := hστ j (Finset.mem_range.1 hj)
    have h5 : σ i = σ j := add_right_cancel (congrArg Prod.fst e)
    have hp0 : (p : ℝ) ≠ 0 := by
      rintro h0
      rw [h0, div_zero] at h3
      exact (clock_mem_Ioo h2).1.ne' h3
    rw [h5, h4, div_left_inj' hp0] at h3
    have h6 := Int.cast_injective h3
    omega
  rw [Finset.sum_image hinj, Finset.sum_congr rfl fun j hj => hsum j (Finset.mem_range.1 hj),
    Finset.sum_neg_distrib, hzero] at key
  have hone : (fun t => ((1 / 2 - -(1 / 2) : ℝ) * R t) • track p q 1 t) =
      fun t => R t • track p q 1 t := funext fun t => by norm_num
  rw [hone] at key
  linarith

/-- The linking integral of the curves of rays at any heights, the passing component being beneath
the other one. -/
theorem linkingIntegral_track (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p)
    {r : ℤ → ℝ → ℝ} (hr : ∀ c, ContDiff ℝ 2 (r c)) (hr0 : ∀ c t, 0 < r c t)
    (hper : ∀ c t, r c (t + 2 * π) = r c t)
    (hlt : ∀ s t, track p q 0 s = track p q 1 t →
      (0 < sin s → sin t < 0 → r 1 t < r 0 s) ∧ (sin s < 0 → 0 < sin t → r 0 s < r 1 t)) :
    linkingIntegral (fun s => r 0 s • track p q 0 s) (fun t => r 1 t • track p q 1 t) =
      4 * π * ∑ j ∈ Finset.range (p / 2), (-1 : ℝ) ^ ((2 * j + 1) * q / p) := by
  obtain ⟨R, hR, hR0, hRper, hRlt, h⟩ := exists_linkingIntegral_eq hc hq hp
  rw [← h]
  have hg : ∀ c : ℤ, ContDiff ℝ 2 fun x : ℝ × ℝ =>
      ((1 - x.1) * r c x.2 + x.1 * R x.2) • track p q c x.2 := fun c =>
    (((contDiff_const.sub contDiff_fst).mul ((hr c).comp contDiff_snd)).add
      (contDiff_fst.mul ((hR.of_le ENat.LEInfty.out).comp contDiff_snd))).smul
        (((contDiff_track p q c).of_le ENat.LEInfty.out).comp contDiff_snd)
  have hgp : ∀ (c : ℤ) (u t : ℝ), ((1 - u) * r c (t + 2 * π) + u * R (t + 2 * π)) •
      track p q c (t + 2 * π) = ((1 - u) * r c t + u * R t) • track p q c t := fun c u t => by
    have : track p q c (t + 2 * π) = track p q c t := by
      simpa using track_add_int_mul_two_pi hq hp c 1 t
    rw [this, hper, hRper]
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (hg 0) (hg 1) (hgp 0) (hgp 1) (u := 0)
    (u' := 1) fun v hv s t e => by
      rw [uIcc_of_le zero_le_one] at hv
      have hpos : ∀ (c : ℤ) (t : ℝ), 0 < (1 - v) * r c t + v * R t := fun c t => by
        rcases hv.2.eq_or_lt with rfl | h1
        · simpa using hR0 t
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (hr0 c t))
            (mul_nonneg hv.1 (hR0 t).le)
      have hlt' : ∀ {a b a' b' : ℝ}, a < a' → b < b' →
          (1 - v) * a + v * b < (1 - v) * a' + v * b' := fun {a b a' b'} h1 h2 => by
        rcases hv.2.eq_or_lt with rfl | h3
        · simpa using h2
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (sub_pos.2 h3))
            (mul_le_mul_of_nonneg_left h2.le hv.1)
      obtain ⟨e1, e2, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ :=
        eq_of_smul_track_eq hc hq hp (hpos 0 s) (hpos 1 t) e
      · exact (hlt' ((hlt s t e2).1 hs ht) (hRlt s t hs ht)).ne' e1
      · exact (hlt' ((hlt s t e2).2 hs ht) (hRlt t s ht hs)).ne e1
  simpa using key

/-! ### The link -/

/-- The height of a point of four-space over the pillowcase, seen from the pole. -/
def stereoHeight (p : ℕ) (q c : ℤ) (t : ℝ) : ℝ := (‖curve p q c t‖ - sin t)⁻¹

/-- The norm of a point over the pillowcase exceeds its height. -/
theorem sin_lt_norm_curve (c : ℤ) (t : ℝ) : sin t < ‖curve p q c t‖ := by
  have h := norm_lift_sq (across q t) (along p c t) (sin t)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [curve, h]
  nlinarith [sq_nonneg (cos (π * across q t) * cos (π * along p c t))]

/-- Of two points over one point of the pillowcase, the one above the equator is seen higher. -/
theorem stereoHeight_lt {c c' : ℤ} {s t : ℝ} (h : track p q c s = track p q c' t) (hs : 0 < sin s)
    (ht : sin t < 0) : stereoHeight p q c' t < stereoHeight p q c s := by
  have e : ∀ i, track p q c s i = track p q c' t i := fun i => by rw [h]
  have e0 : cos (π * along p c s) = cos (π * along p c' t) := e 0
  have e2 : cos (π * across q s) = cos (π * across q t) := e 2
  have h1 := norm_lift_sq (across q s) (along p c s) (sin s)
  have h2 := norm_lift_sq (across q t) (along p c' t) (sin t)
  rw [e0, e2] at h1
  refine inv_strictAnti₀ (sub_pos.2 (sin_lt_norm_curve c s)) ?_
  rw [curve, curve]
  have h3 := norm_nonneg (lift (across q s) (along p c s) (sin s))
  have h4 := norm_nonneg (lift (across q t) (along p c' t) (sin t))
  by_contra! h5
  nlinarith [mul_pos hs (neg_pos.2 ht), mul_nonneg h4 hs.le, mul_nonneg h4 (neg_pos.2 ht).le,
    mul_self_le_mul_self (add_nonneg (add_nonneg h4 (neg_pos.2 ht).le) hs.le)
      (show ‖lift (across q t) (along p c' t) (sin t)‖ + -sin t + sin s ≤
        ‖lift (across q s) (along p c s) (sin s)‖ by linarith)]

/-- The heights are smooth. -/
theorem contDiff_stereoHeight (c : ℤ) : ContDiff ℝ ∞ (stereoHeight p q c) :=
  (((contDiff_curve p q c).norm ℝ fun _ => lift_ne_zero _ _ _).sub contDiff_sin).inv fun t =>
    (sub_pos.2 (sin_lt_norm_curve c t)).ne'

/-- For coprime `p` and `q` with `p` even there is a link in the position of Schubert's normal form
whose two components have the sum of the signs of the passages as their linking number. -/
theorem exists_inPosition_sphereLinkingNumber (hc : IsCoprime (p : ℤ) q) (hq : Odd q)
    (hp : Even p) : ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K ∧
        K.sphereLinkingNumber 0 1 =
          ∑ j ∈ Finset.range (p / 2), (((2 * j + 1) * q / p).negOnePow : ℤ) := by
  have hp2 : (2 : ℤ) ∣ p := by exact_mod_cast hp.two_dvd
  obtain ⟨K, hK⟩ := exists_link hc hq one_pos (fun i : Fin 2 => ((i : ℕ) : ℤ)) (by simpa using hp2)
    fun i j k h => ⟨by
      have := (Int.dvd_add_left (hp2.mul_left (-k))).1 (by simpa [sub_eq_add_neg] using h)
      have hi := i.isLt
      have hj := j.isLt
      exact Fin.ext (by omega), by simp⟩
  obtain ⟨g, hg, hgA, hgβ, -⟩ := exists_homeomorph_arcs hc hq one_pos (fun b =>
    ⟨⟨(b % 2).toNat, by omega⟩, 0, by simp only [zero_mul, sub_zero]; omega⟩) hK
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  refine ⟨K.rotate axisTurn.symm, InPosition.of_equivalent
    ⟨(Manifold.sphereDiffeomorph (n := 3) axisTurn).toHomeomorph, Equiv.refl _,
      fun _ => OrderIso.refl ℝ, Sphere.isOrientationPreserving_of_det_eq_one axisTurn det_axisTurn
        fun _ => rfl, fun _ _ => rfl, fun i t => Subtype.ext (axisTurn.apply_symm_apply (K i t).1)⟩
    ⟨g, hg, hgA, hgβ⟩, ?_⟩
  have hpos : ∀ (c : ℤ) t, 0 < ‖curve p q c t‖ := fun c t => norm_pos_iff.2 (lift_ne_zero _ _ _)
  have hcoe : ∀ i t, (K.rotate axisTurn.symm i t : EuclideanSpace ℝ (Fin 4)) =
      ‖curve p q (i : ℕ) t‖⁻¹ • !₂[track p q (i : ℕ) t 0, track p q (i : ℕ) t 1,
        track p q (i : ℕ) t 2, sin t] := fun i t => by
    rw [Link.coe_rotate_apply, hK, map_smul, Nat.cast_one, one_mul]
    congr 1
  have hne : ∀ i t, K.rotate axisTurn.symm i t ≠ spherePole := fun i t h => by
    have h3 : (K.rotate axisTurn.symm i t : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
      rw [h]
      simp [spherePole]
    rw [hcoe] at h3
    have h4 : ‖curve p q (i : ℕ) t‖⁻¹ * sin t = 1 := h3
    rw [inv_mul_eq_one₀ (hpos _ t).ne'] at h4
    exact (sin_lt_norm_curve _ t).ne' h4
  have hproj : ∀ i t, stereoProj (K.rotate axisTurn.symm i t : EuclideanSpace ℝ (Fin 4)) =
      stereoHeight p q (i : ℕ) t • track p q (i : ℕ) t := fun i t => by
    have h1 : (1 - ‖curve p q (i : ℕ) t‖⁻¹ * sin t)⁻¹ * ‖curve p q (i : ℕ) t‖⁻¹ =
        stereoHeight p q (i : ℕ) t := by
      rw [stereoHeight, ← mul_inv, sub_mul, one_mul, mul_right_comm,
        inv_mul_cancel₀ (hpos _ t).ne', one_mul]
    rw [stereoProj, hcoe, ← h1, mul_smul]
    ext j
    fin_cases j <;> rfl
  have key := linkingIntegral_track hc hq hp (r := stereoHeight p q)
    (fun c => (contDiff_stereoHeight c).of_le ENat.LEInfty.out)
    (fun c t => inv_pos.2 (sub_pos.2 (sin_lt_norm_curve c t))) (fun c t => by
      have h := lift_add_int_mul_two_pi hq hp c 1 t (sin t)
      rw [Int.cast_one, one_mul] at h
      rw [stereoHeight, stereoHeight, curve, curve, sin_add_two_pi, h])
    fun s t h => ⟨stereoHeight_lt h, fun hs ht => stereoHeight_lt h.symm ht hs⟩
  rw [Link.sphereLinkingNumber_of_forall_ne_spherePole _ hne (by decide)]
  simp only [hproj]
  refine (congrArg (fun x => round (x / (4 * π))) key).trans ?_
  rw [mul_div_cancel_left₀ _ (mul_pos four_pos pi_pos).ne']
  simp only [← Int.cast_negOnePow]
  exact_mod_cast round_intCast _

end Knot.PillowLink
