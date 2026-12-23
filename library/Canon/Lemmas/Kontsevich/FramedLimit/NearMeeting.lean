/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.PowerSingularity
import Canon.Lemmas.Analysis.TiedVariables
import Canon.Lemmas.Kontsevich.FramedLimit.Separated
import Canon.Lemmas.Kontsevich.FramedLimit.WordLimit
import Canon.Lemmas.Kontsevich.Milnor.EndWeight

/-!
# The heights at which feet nearly meet are negligible

In the iterated integral of the chords between a framed Morse knot and its push-off, the chord
diagram of a word does not depend on the heights, unless a foot on the knot and a foot on the
push-off of different chords nearly meet on one edge.  The integral over the heights at which this
happens tends to zero as the push-off approaches the knot: the integral of one form over the
heights that nearly meet a given one is of the order of the square root of the push-off, and the
integrals of the other forms grow more slowly than any power of its inverse.

## Main results

* `Kontsevich.FramedLimit.IsPushFamily.exists_integral_norm_form_le`: the integrals of the forms.
* `Kontsevich.FramedLimit.IsPushFamily.exists_setIntegral_norm_form_le`: the integral over the
  heights that nearly meet a given one.
* `Kontsevich.FramedLimit.IsPushFamily.tendsto_setIntegral_not_isSeparated`: the heights at which
  feet nearly meet are negligible.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
    {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The term at a common critical point is bounded by a small power of the push-off times an
integrable power of the distance to the critical level. -/
theorem tipPole_le_rpow {p u x : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 < u) (hx : 0 ≤ x) :
    tipPole u x ≤ u ^ (-p) * x ^ (p / 2 - 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [tipPole, Real.sqrt_zero, zero_mul, inv_zero]
    positivity
  · have h1 : √x ^ (1 - p) * u ^ p ≤ √x + u := by
      refine (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hp1) hp (Real.sqrt_nonneg x)
        hu.le (by ring)).trans ?_
      nlinarith [Real.sqrt_nonneg x, mul_nonneg hp (Real.sqrt_nonneg x),
        mul_nonneg (sub_nonneg.2 hp1) hu.le]
    have h2 : u ^ (-p) * x ^ (p / 2 - 1) = (√x * (√x ^ (1 - p) * u ^ p))⁻¹ := by
      have h3 : √x * √x ^ (1 - p) = x ^ (1 - p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
        congr 1
        ring
      rw [← mul_assoc, h3, mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_neg hx.le, mul_comm, neg_sub]
    rw [h2]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x))

namespace IsPushFamily

/-- The integrals of the forms grow more slowly than any power of the inverse of the push-off. -/
theorem exists_integral_norm_form_le (h : IsPushFamily K G s up ξ δ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ u in 𝓝[>] 0, ∀ q,
      Integrable ((pushChords G s up ξ u).form q) ∧
        ∫ t, ‖(pushChords G s up ξ u).form q t‖ ≤ u ^ (-p) * B := by
  obtain ⟨C, δ', hC, hδ', hδ'δ, hle⟩ := h.exists_form_bound
  set M := pushPicture G s up ξ 0
  let Ψ : Fin c × Fin c → ℝ → ℝ := fun q t =>
    C * (|t - M.lo q.1| ^ (-(1 / 2) : ℝ) + |t - M.hi q.1| ^ (-(1 / 2) : ℝ) +
      (|t - M.lo q.2| ^ (-(1 / 2) : ℝ) + |t - M.hi q.2| ^ (-(1 / 2) : ℝ))) +
      C * |t - M.tipLevel q.1| ^ (p / 2 - 1) + C * |t - M.tipLevel q.2| ^ (p / 2 - 1)
  let J : Fin c × Fin c → Set ℝ := fun q => Ioo (M.lo q.1) (M.hi q.1)
  have hpow : ∀ (r : ℝ), -1 < r → ∀ a b b', IntegrableOn (fun t : ℝ => |t - a| ^ r) (Ioo b b') :=
    fun r hr a b b' => PowerSingularity.integrableOn_abs_sub_rpow hr a b b'
  have hΨint : ∀ q, Integrable ((J q).indicator (Ψ q)) := fun q => by
    have h1 := fun a => hpow (-(1 / 2)) (by norm_num) a (M.lo q.1) (M.hi q.1)
    have h2 := fun a => hpow (p / 2 - 1) (by linarith) a (M.lo q.1) (M.hi q.1)
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((((h1 _).add (h1 _)).add ((h1 _).add (h1 _))).const_mul C).add ((h2 _).const_mul C)
      |>.add ((h2 _).const_mul C)
  have hΨ0 : ∀ q t, 0 ≤ (J q).indicator (Ψ q) t := fun q t =>
    indicator_nonneg (fun t _ => by positivity) t
  refine ⟨1 + ∑ q, ∫ t, (J q).indicator (Ψ q) t, le_add_of_nonneg_right
    (Finset.sum_nonneg fun q _ => integral_nonneg (hΨ0 q)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ' one_pos)] with u hu q
  have hu' : u ∈ Ioo 0 δ' := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu'.2.trans_le hδ'δ⟩
  have hup : 1 ≤ u ^ (-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1
    (hu.2.le.trans (min_le_right _ _)) (neg_nonpos.2 hp.le)
  have hbound : ∀ t, ‖(pushChords G s up ξ u).form q t‖ ≤
      u ^ (-p) * (J q).indicator (Ψ q) t := fun t => by
    by_cases hal : M.Alive q.1 t ∧ M.Alive q.2 t
    · have hpole : ∀ (P : Prop) [Decidable P] (e : Fin c),
          (if P then C * tipPole u |t - M.tipLevel e| else 0) ≤
            u ^ (-p) * (C * |t - M.tipLevel e| ^ (p / 2 - 1)) := fun P _ e => by
        split_ifs
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (tipPole_le_rpow hp.le hp1 hu.1 (abs_nonneg _)) hC.le
        · positivity
      have hW : ∀ e, M.Alive e t → (pushPicture G s up ξ 0).edgeWeight e t =
          |t - M.lo e| ^ (-(1 / 2) : ℝ) + |t - M.hi e| ^ (-(1 / 2) : ℝ) := fun e he =>
        Picture.edgeWeight_eq_rpow he
      have h1 := hle u hu' q.1 q.2 t hal.1 hal.2
      rw [hW _ hal.1, hW _ hal.2] at h1
      rw [indicator_of_mem (show t ∈ J q from hal.1)]
      have hX : 0 ≤ C * (|t - M.lo q.1| ^ (-(1 / 2) : ℝ) + |t - M.hi q.1| ^ (-(1 / 2) : ℝ) +
          (|t - M.lo q.2| ^ (-(1 / 2) : ℝ) + |t - M.hi q.2| ^ (-(1 / 2) : ℝ))) := by positivity
      refine h1.trans ((add_le_add (add_le_add (le_mul_of_one_le_left hX hup)
        (hpole (q.2 = finRotate c q.1) q.1)) (hpole (q.1 = finRotate c q.2) q.2)).trans_eq ?_)
      rw [← mul_add, ← mul_add]
    · rw [h.form_eq_zero huδ hal, norm_zero]
      exact mul_nonneg (by positivity) (hΨ0 q t)
  refine ⟨((hΨint q).const_mul _).mono' (h.measurable_form huδ q).aestronglyMeasurable
    (ae_of_all _ hbound), (integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
      ((hΨint q).const_mul _) (ae_of_all _ hbound)).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.single_le_sum (f := fun q => ∫ t, (J q).indicator (Ψ q) t)
    (fun q _ => integral_nonneg (hΨ0 q)) (Finset.mem_univ q)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The distance to the nearer end of an edge is at most the distance to the level of a critical
point at an end of the edge. -/
theorem endDist_le_abs_sub_tipLevel (h : IsPushFamily K G s up ξ δ) {e p : Fin c}
    (he : e = p ∨ e = finRotate c p) (t : ℝ) :
    endDist (pushPicture G s up ξ 0) e t ≤ |t - (pushPicture G s up ξ 0).tipLevel p| := by
  have h1 : (pushPicture G s up ξ 0).tipLevel p = if up p then (pushPicture G s up ξ 0).hi e
    else (pushPicture G s up ξ 0).lo e := h.isMorseLikeOn.tipLevel_eq he h.zero_mem
  rw [h1]
  split_ifs
  · exact (min_le_right _ _).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (min_le_left _ _).trans (le_abs_self _)

/-- The integral of a form over the heights that are near to a height `t` compared with the distance
of `t` to the ends of the first edge is at most of the order of the square root of the push-off. -/
theorem exists_setIntegral_norm_form_le (h : IsPushFamily K G s up ξ δ) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ u in 𝓝[>] 0, ∀ (q : Fin c × Fin c) (t : ℝ),
      (pushPicture G s up ξ 0).Alive q.1 t →
        ∫ t' in {t' | |t' - t| ≤ C * u * endDist (pushPicture G s up ξ 0) q.1 t},
          ‖(pushChords G s up ξ u).form q t'‖ ≤ A * √u := by
  obtain ⟨C₀, δ', hC₀, hδ', hδ'δ, hle⟩ := h.exists_form_bound
  set M := pushPicture G s up ξ 0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ e : Fin c, M.hi e - M.lo e ≤ D :=
    ⟨∑ e : Fin c, |M.hi e - M.lo e|, fun e => (le_abs_self _).trans (Finset.single_le_sum
      (f := fun e : Fin c => |M.hi e - M.lo e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))⟩
  refine ⟨16 * C₀ * √(2 * C * D) + 8 * C₀ * C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ' (lt_min one_pos (inv_pos.2 (mul_pos two_pos hC))))]
    with u hu q t ht
  have hu0 : 0 < u := hu.1
  have hu' : u ∈ Ioo 0 δ' := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu'.2.trans_le hδ'δ⟩
  have hu1 : u ≤ 1 := hu.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCu : C * u ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left
      (hu.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hC.le
    refine this.trans_eq ?_
    field_simp
  set d := endDist M q.1 t with hd
  have hd0 : 0 < d := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
  have hdD : d ≤ D :=
    (min_le_left _ _).trans ((sub_le_sub_right ht.2.le (M.lo q.1)).trans (hD q.1))
  set r := C * u * d with hr
  have hr0 : 0 ≤ r := by positivity
  let W : ℝ → ℝ := fun t' => (√|t' - M.lo q.1|)⁻¹ + (√|t' - M.hi q.1|)⁻¹ +
    ((√|t' - M.lo q.2|)⁻¹ + (√|t' - M.hi q.2|)⁻¹)
  have hbound : ∀ t' ∈ Icc (t - r) (t + r), ‖(pushChords G s up ξ u).form q t'‖ ≤
      C₀ * W t' + 4 * C₀ / d := by
    intro t' ht'
    by_cases hal : M.Alive q.1 t' ∧ M.Alive q.2 t'
    · have hW : ∀ e, M.Alive e t' → (pushPicture G s up ξ 0).edgeWeight e t' =
          (√|t' - M.lo e|)⁻¹ + (√|t' - M.hi e|)⁻¹ := fun e he => by
        rw [abs_of_pos (sub_pos.2 he.1), abs_sub_comm, abs_of_pos (sub_pos.2 he.2)]
        rfl
      have hpole : ∀ (P : Prop) [Decidable P] (p : Fin c), (P → q.1 = p ∨ q.1 = finRotate c p) →
          (if P then C₀ * tipPole u |t' - M.tipLevel p| else 0) ≤ 2 * C₀ / d := fun P _ p hP => by
        split_ifs with hp
        · have h1 : d ≤ |t - M.tipLevel p| := h.endDist_le_abs_sub_tipLevel (hP hp) t
          have h2 : |t - M.tipLevel p| ≤ |t' - M.tipLevel p| + r := by
            have h3 := abs_sub_abs_le_abs_sub (t - M.tipLevel p) (t' - M.tipLevel p)
            have h4 : |t - M.tipLevel p - (t' - M.tipLevel p)| ≤ r := by
              rw [abs_le]
              constructor <;> linarith [ht'.1, ht'.2]
            linarith
          have h3 : d / 2 ≤ |t' - M.tipLevel p| := by nlinarith
          calc C₀ * tipPole u |t' - M.tipLevel p| ≤ C₀ * |t' - M.tipLevel p|⁻¹ :=
                mul_le_mul_of_nonneg_left (tipPole_le_inv hu0.le (abs_nonneg _)) hC₀.le
            _ ≤ C₀ * (d / 2)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h3) hC₀.le
            _ = 2 * C₀ / d := by field_simp
        · positivity
      have h1 := hle u hu' q.1 q.2 t' hal.1 hal.2
      rw [hW _ hal.1, hW _ hal.2] at h1
      have h2 := hpole (q.2 = finRotate c q.1) q.1 fun _ => Or.inl rfl
      have h3 := hpole (q.1 = finRotate c q.2) q.2 fun h => Or.inr h
      have h4 : 4 * C₀ / d = 2 * C₀ / d + 2 * C₀ / d := by ring
      rw [h4, ← add_assoc]
      exact h1.trans (add_le_add (add_le_add le_rfl h2) h3)
    · rw [h.form_eq_zero huδ hal, norm_zero]
      positivity
  have hwin : {t' | |t' - t| ≤ r} = Icc (t - r) (t + r) := by
    ext t'
    rw [mem_ofPred_eq, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hI := fun a => Milnor.intervalIntegrable_inv_sqrt_abs_sub a (t - r) (t + r)
  have hle4 := fun a => (le_abs_self _).trans
    (Milnor.abs_integral_inv_sqrt_abs_sub_le a (t - r) (t + r))
  have hWI : IntervalIntegrable W volume (t - r) (t + r) :=
    ((hI _).add (hI _)).add ((hI _).add (hI _))
  have hRI : IntervalIntegrable (fun t' => C₀ * W t' + 4 * C₀ / d) volume (t - r) (t + r) :=
    (hWI.const_mul C₀).add intervalIntegrable_const
  rw [hwin, integral_Icc_eq_integral_Ioc]
  calc ∫ t' in Ioc (t - r) (t + r), ‖(pushChords G s up ξ u).form q t'‖
      ≤ ∫ t' in Ioc (t - r) (t + r), (C₀ * W t' + 4 * C₀ / d) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hRI) ?_
        exact (ae_restrict_iff' measurableSet_Ioc).2
          (ae_of_all _ fun t' ht' => hbound t' (Ioc_subset_Icc_self ht'))
    _ = C₀ * (∫ t' in (t - r)..(t + r), W t') + 2 * r * (4 * C₀ / d) := by
        rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_add
          (hWI.const_mul C₀) intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ (16 * C₀ * √(2 * C * D) + 8 * C₀ * C) * √u := by
        have h1 : ∫ t' in (t - r)..(t + r), W t' ≤ 16 * √(2 * r) := by
          rw [intervalIntegral.integral_add ((hI _).add (hI _)) ((hI _).add (hI _)),
            intervalIntegral.integral_add (hI _) (hI _),
            intervalIntegral.integral_add (hI _) (hI _)]
          have h2 : |t + r - (t - r)| = 2 * r := by
            rw [abs_of_nonneg (by linarith)]
            ring
          rw [h2] at hle4
          linarith [hle4 (M.lo q.1), hle4 (M.hi q.1), hle4 (M.lo q.2), hle4 (M.hi q.2)]
        have hD0 : 0 ≤ D := hd0.le.trans hdD
        have h2 : √(2 * r) ≤ √(2 * C * D) * √u := by
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          nlinarith [mul_le_mul_of_nonneg_left hdD (by positivity : 0 ≤ 2 * C * u)]
        have h3 : 2 * r * (4 * C₀ / d) = 8 * C₀ * C * u := by
          rw [hr]
          field_simp
          ring
        have h4 : u ≤ √u := Real.le_sqrt_of_sq_le (by nlinarith)
        rw [h3, add_mul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
        calc C₀ * ∫ t' in (t - r)..(t + r), W t' ≤ C₀ * (16 * (√(2 * C * D) * √u)) :=
              mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hC₀.le
          _ = 16 * C₀ * √(2 * C * D) * √u := by ring

/-- **The heights at which feet nearly meet are negligible.**  As the push-off approaches the knot,
the integral of the norm of the product of the forms of a word over the heights at which a foot on
the knot and a foot on the push-off of different chords nearly meet on one edge tends to zero. -/
theorem tendsto_setIntegral_not_isSeparated (h : IsPushFamily K G s up ξ δ) {m : ℕ}
    (w : Fin m → Fin c × Fin c) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun u => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧
        ¬ IsSeparated (pushPicture G s up ξ 0) (C * u) w τ},
      ∏ j, ‖(pushChords G s up ξ u).form (w j) (τ j)‖) (𝓝[>] 0) (𝓝 0) := by
  set p : ℝ := 1 / (4 * (m + 1)) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hpm : 0 < 1 / 2 - p * m := by
    have : p * m ≤ 1 / 4 := by
      rw [hp, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  obtain ⟨B, hB, hmass⟩ := h.exists_integral_norm_form_le hp0 hp1
  obtain ⟨A, hA, hnear⟩ := h.exists_setIntegral_norm_form_le hC
  let T := {x : Fin m × Fin m // x.2 ≠ x.1 ∧ (w x.1).1 = (w x.2).2}
  have hlim : Tendsto (fun u : ℝ => Fintype.card T * (A * B ^ m) * u ^ (1 / 2 - p * m))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuousAt_rpow_const 0 _ (Or.inr hpm.le)).tendsto.const_mul
      (Fintype.card T * (A * B ^ m) : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hpm.ne', mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun u => integral_nonneg fun τ =>
    Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_ hlim
  filter_upwards [hmass, hnear, Ioo_mem_nhdsGT (lt_min one_pos h.pos)] with u hu hu' hu1
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu1.1, hu1.2.trans_le (min_le_right _ _)⟩
  have hone : 1 ≤ u ^ (-p) * B := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu1.1 (hu1.2.le.trans (min_le_left _ _))
      (neg_nonpos.2 hp0.le)) hB
  let S : T → Set (ℝ × ℝ) := fun x =>
    {z | |z.1 - z.2| ≤ C * u * endDist (pushPicture G s up ξ 0) (w x.1.1).1 z.2}
  have hint : Integrable fun τ : Fin m → ℝ => ∏ j, ‖(pushChords G s up ξ u).form (w j) (τ j)‖ :=
    Integrable.fintype_prod (f := fun j t => ‖(pushChords G s up ξ u).form (w j) t‖)
      fun j => (hu (w j)).1.norm
  refine (TiedVariables.setIntegral_le_sum hint (fun τ => Finset.prod_nonneg fun _ _ =>
    norm_nonneg _) (T := fun x : T => {τ | (τ x.1.1, τ x.1.2) ∈ S x}) ?_).trans ?_
  · rintro τ ⟨-, hτ⟩
    simp only [IsSeparated, not_forall, not_lt] at hτ
    obtain ⟨i, j, hij, hw, hle⟩ := hτ
    refine mem_iUnion.2 ⟨⟨(i, j), hij.symm, hw⟩, ?_⟩
    rw [← hw] at hle
    exact hle
  · have hx : ∀ x : T, ∫ τ in {τ : Fin m → ℝ | (τ x.1.1, τ x.1.2) ∈ S x},
        ∏ j, ‖(pushChords G s up ξ u).form (w j) (τ j)‖ ≤ A * √u * (u ^ (-p) * B) ^ m := by
      intro x
      have hS : MeasurableSet (S x) := by
        refine (isClosed_le (by fun_prop) ?_).measurableSet
        unfold endDist
        fun_prop
      refine (TiedVariables.setIntegral_prod_le
        (f := fun j t => ‖(pushChords G s up ξ u).form (w j) t‖) (fun j => (hu (w j)).1.norm)
        (fun _ _ => norm_nonneg _) x.2.1 hS (A := A * √u) fun t ht => ?_).trans ?_
      · refine hu' (w x.1.1) t ?_
        by_contra hal
        refine ht (norm_eq_zero.2 (h.form_eq_zero huδ fun h' => hal ?_))
        rw [x.2.2]
        exact h'.2
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.prod_le_prod (fun k _ => integral_nonneg fun _ => norm_nonneg _)
          fun k _ => (hu (w k)).2).trans ?_
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hone ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
    refine (Finset.sum_le_sum fun x _ => hx x).trans_eq ?_
    have h1 : √u * (u ^ (-p)) ^ m = u ^ (1 / 2 - p * m) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu1.1.le, ← Real.rpow_add hu1.1]
      congr 1
      ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h1]
    ring

end IsPushFamily

end Kontsevich.FramedLimit

end
