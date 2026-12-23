/-
Staircases along the spine.
-/
import Canon.Lemmas.Knot.RectSurface.Rail
import Canon.Lemmas.Knot.RectSurface.StairChoice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rectilinear data from normal data

Normal spine data have their vertex crossings along the first two axes and curves that are nowhere
vertical.  Such data are replaced by nearby staircases: where the curve runs in the direction of
one of the first two axes that coordinate moves weakly monotonically, so that the segment between
the old and the new curves never meets itself (`Knot.SpineModel.exists_rectilinear`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology RealInnerProductSpace

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- Strictly closer than `w` in cosine is strictly closer in angle. -/
theorem exists_abs_sub_lt_of_cos_lt {w θ : ℝ} (h0 : 0 ≤ w) (hw : w ≤ π)
    (h : Real.cos w < Real.cos θ) : ∃ j : ℤ, |θ - j * (2 * π)| < w := by
  obtain ⟨j, hj⟩ := (cos_le_cos_iff_exists h0 hw).1 h.le
  refine ⟨j, hj.lt_of_ne fun e => h.ne ?_⟩
  rw [← Real.cos_sub_int_mul_two_pi θ j, ← Real.cos_abs (θ - _), e]

/-- Over its segment a circle has a real multiple of a power of `i` as second coordinate. -/
theorem exists_snd_loop_eq (hr : IsRoots g a) {k : ℕ} (hk : k < 2 * g) (θ : ℝ) :
    ∃ s : ℝ, (loop g a k θ).2 = Complex.I ^ k * (s : ℂ) ∧ (Real.sin θ = 0 → s = 0) := by
  set x : ℝ := mid a k - rad a k * Real.cos θ with hx
  have hxI : x ∈ Icc (a k) (a (k + 1)) := by
    have := re_loopX_mem hr hk θ
    rwa [loopX_ofReal, Complex.ofReal_re] at this
  set P : ℝ := ∏ j ∈ others g k, Real.sqrt (if j < k then x - a j else a j - x) with hP
  have hsh : sheet g a k x = Complex.I ^ k * (P : ℂ) := by
    rw [sheet, hP, Complex.ofReal_prod]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    have hpos : 0 < (if j < k then x - a j else a j - x) := by
      obtain ⟨h1, h2⟩ := mem_others.1 hj
      split_ifs with h <;> rw [sub_pos]
      · exact lt_of_lt_of_le (hr.lt h (by omega)) hxI.1
      · exact lt_of_le_of_lt hxI.2 (hr.lt (by omega) h1)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, sqrtC, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_log hpos.le]
    congr 1
    split_ifs <;> push_cast <;> ring
  refine ⟨rad a k * Real.sin θ * P, ?_, fun h => by rw [h, mul_zero, zero_mul]⟩
  show (rad a k : ℂ) * Complex.sin θ * sheet g a k (loopX a k θ) = _
  rw [loopX_ofReal, hsh, ← Complex.ofReal_sin]
  push_cast
  ring

/-- The vertices of normal data lie on straight windows along the first two axes. -/
theorem eventually_straight (hr : IsRoots g a) (hδ : IsWindow g a δ) {d : SpineData}
    (hd : IsData g a δ d)
    (hv : ∀ k, k + 1 < 2 * g → d.A k 0 ≠ 0 ∧ d.A k 1 = 0 ∧ d.A k 2 = 0 ∧ d.B k 0 = 0 ∧
      d.B k 1 ≠ 0 ∧ d.B k 2 = 0 ∧ d.D k = 0)
    (hreg : ∀ k < 2 * g, ∀ θ, deriv (d.c k) θ 0 ≠ 0 ∨ deriv (d.c k) θ 1 ≠ 0) :
    ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k < 2 * g, ∀ n : ℤ, marks g k n →
      (Even n → d.c k (n * π) = d.p (k - 1)) ∧ (Odd n → d.c k (n * π) = d.p k) ∧
      ∀ θ : ℝ, |θ - n * π| ≤ W →
        (Even n → d.c k θ 0 = d.c k (n * π) 0 ∧ deriv (d.c k) θ 1 ≠ 0) ∧
        (Odd n → d.c k θ 1 = d.c k (n * π) 1 ∧ deriv (d.c k) θ 0 ≠ 0) ∧
        deriv (d.c k) θ 2 = 0 ∧ d.c k θ 2 = d.c k (n * π) 2 := by
  have e : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (2 * g), rad a k * (2 * (W * W)) < δ :=
    (Finset.range (2 * g)).eventually_all.2 fun k _ => nhdsWithin_le_nhds
      ((continuous_const.mul (continuous_const.mul (continuous_id.mul continuous_id))).continuousAt
        |>.tendsto.eventually (eventually_lt_nhds (by simpa using hδ.1)))
  filter_upwards [e, self_mem_nhdsWithin] with W hW (hW0 : (0 : ℝ) < W) k hk n hn
  have hrad := rad_pos hr hk
  have hclose : ∀ θ : ℝ, |θ - n * π| ≤ 2 * W →
      rad a k * (1 - Real.cos (θ - n * π)) ≤ δ := fun θ hθ => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - n * π)
    have h2 : (θ - n * π) ^ 2 ≤ (2 * W) ^ 2 := sq_le_sq' (abs_le.1 hθ).1 (abs_le.1 hθ).2
    nlinarith [hW k (Finset.mem_range.2 hk)]
  -- the values of the curve near the vertex
  obtain ⟨i₀, p, hfix, hother, hp⟩ : ∃ (i₀ : Fin 3) (p : EuclideanSpace ℝ (Fin 3)),
      (Even n → i₀ = 0 ∧ p = d.p (k - 1)) ∧ (Odd n → i₀ = 1 ∧ p = d.p k) ∧
      ∀ θ : ℝ, |θ - n * π| ≤ 2 * W → d.c k θ i₀ = p i₀ ∧ d.c k θ 2 = p 2 ∧
        (Real.sin θ = 0 → d.c k θ = p) := by
    rcases hn with ⟨hev, hk0⟩ | ⟨hodd, hk1⟩
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      refine ⟨0, d.p l, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h (Int.not_odd_iff_even.2 hev), fun θ hθ => ?_⟩
      obtain ⟨i, hi⟩ := hev
      have hcos : Real.cos (θ - n * π) = Real.cos θ := by
        rw [show θ - n * π = θ - i * (2 * π) by rw [hi]; push_cast; ring,
          Real.cos_sub_int_mul_two_pi]
      have hwin : |(loopX a (l + 1) θ).re - a (l + 1)| ≤ δ := by
        rw [loopX_ofReal, Complex.ofReal_re, show mid a (l + 1) - rad a (l + 1) * Real.cos θ -
          a (l + 1) = rad a (l + 1) * (1 - Real.cos (θ - n * π)) by
            rw [hcos]; simp only [mid, rad]; ring,
          abs_of_nonneg (mul_nonneg hrad.le (sub_nonneg.2 (Real.cos_le_one _)))]
        exact hclose θ hθ
      obtain ⟨-, -, hA2, hB0, -, hB2, hD⟩ := hv l hk
      obtain ⟨s, hs, hs0⟩ := exists_snd_loop_eq hr hk θ
      have hco : vertexCoord l (loop g a (l + 1) θ) = (s : ℂ) * Complex.I := by
        rw [vertexCoord, hs, pow_succ', neg_pow, mul_comm ((-1 : ℂ) ^ l)]
        have : Complex.I ^ l * Complex.I ^ l * (-1) ^ l = 1 := by
          rw [← mul_pow, ← mul_pow, Complex.I_mul_I]
          simp
        linear_combination (Complex.I * (s : ℂ)) * this
      have hc := (hd.compat_snd l hk θ hwin).1
      rw [vertexMap, hco, hD] at hc
      simp only [Complex.mul_I_re, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        neg_zero, zero_smul, add_zero, smul_zero] at hc
      rw [← hc]
      refine ⟨?_, ?_, fun h => by rw [hs0 h, zero_smul, add_zero]⟩ <;> simp [hB0, hB2]
    · refine ⟨1, d.p k, fun h => absurd h (Int.not_even_iff_odd.2 hodd),
        fun _ => ⟨rfl, rfl⟩, fun θ hθ => ?_⟩
      obtain ⟨i, hi⟩ := hodd
      have hcos : Real.cos (θ - n * π) = -Real.cos θ := by
        rw [show θ - n * π = θ - π - i * (2 * π) by rw [hi]; push_cast; ring,
          Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]
      have hwin : |(loopX a k θ).re - a (k + 1)| ≤ δ := by
        rw [loopX_ofReal, Complex.ofReal_re, show mid a k - rad a k * Real.cos θ - a (k + 1) =
          -(rad a k * (1 - Real.cos (θ - n * π))) by rw [hcos]; simp only [mid, rad]; ring,
          abs_neg, abs_of_nonneg (mul_nonneg hrad.le (sub_nonneg.2 (Real.cos_le_one _)))]
        exact hclose θ hθ
      obtain ⟨-, hA1, hA2, -, -, -, hD⟩ := hv k hk1
      obtain ⟨s, hs, hs0⟩ := exists_snd_loop_eq hr hk θ
      have hco : vertexCoord k (loop g a k θ) = (s : ℂ) := by
        rw [vertexCoord, hs, mul_right_comm, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg,
          one_pow, one_mul]
      have hc := (hd.compat_fst k hk1 θ hwin).1
      rw [vertexMap, hco, hD] at hc
      simp only [Complex.ofReal_im, Complex.ofReal_re, zero_smul, add_zero, smul_zero] at hc
      rw [← hc]
      refine ⟨?_, ?_, fun h => by rw [hs0 h, zero_smul, add_zero]⟩ <;> simp [hA1, hA2]
  have hcentre : d.c k (n * π) = p :=
    (hp (n * π) (by simp [hW0.le])).2.2 (Real.sin_int_mul_pi n)
  refine ⟨fun h => hcentre.trans (hfix h).2, fun h => hcentre.trans (hother h).2, fun θ hθ => ?_⟩
  have hzero : ∀ i : Fin 3, (∀ t : ℝ, |t - n * π| ≤ 2 * W → d.c k t i = p i) →
      deriv (d.c k) θ i = 0 := fun i hi => by
    refine (Rail.hasDerivAt_coord ((hd.smooth_c k).differentiable (by simp) θ) i).unique ?_
    refine (hasDerivAt_const θ (p i)).congr_of_eventuallyEq ?_
    rw [abs_le] at hθ
    filter_upwards [Ioo_mem_nhds (a := n * π - 2 * W) (b := n * π + 2 * W) (x := θ)
      (by linarith) (by linarith)] with t ht
    exact hi t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hθ2 : |θ - n * π| ≤ 2 * W := hθ.trans (by linarith)
  refine ⟨fun h => ?_, fun h => ?_, hzero 2 fun t ht => (hp t ht).2.1,
    by rw [hcentre]; exact (hp θ hθ2).2.1⟩
  · obtain ⟨rfl, -⟩ := hfix h
    exact ⟨by rw [hcentre]; exact (hp θ hθ2).1,
      (hreg k hk θ).resolve_left (not_not.2 (hzero 0 fun t ht => (hp t ht).1))⟩
  · obtain ⟨rfl, -⟩ := hother h
    exact ⟨by rw [hcentre]; exact (hp θ hθ2).1,
      (hreg k hk θ).resolve_right (not_not.2 (hzero 1 fun t ht => (hp t ht).1))⟩

/-- Points of embedded data are apart unless they are nearly the same or lie on windows. -/
theorem exists_gap (hr : IsRoots g a) {d : SpineData} (hd : IsData g a δ d)
    (he : IsEmbedded g a d) {r w : ℝ} (hr0 : 0 < r) (hw : 0 < w) :
    ∃ η > 0, ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, η ≤ ‖d.c k θ - d.c j φ‖ ∨
      (k = j ∧ ∃ n : ℤ, |θ - φ - n * (2 * π)| < r) ∨
      ∃ n n' : ℤ, marks g k n ∧ marks g j n' ∧ |θ - n * π| < w ∧ |φ - n' * π| < w := by
  have key : ∀ k < 2 * g, ∀ j < 2 * g, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ θ φ : ℝ,
      η ≤ ‖d.c k θ - d.c j φ‖ ∨ (k = j ∧ ∃ n : ℤ, |θ - φ - n * (2 * π)| < r) ∨
      ∃ n n' : ℤ, marks g k n ∧ marks g j n' ∧ |θ - n * π| < w ∧ |φ - n' * π| < w := by
    intro k hk j hj
    set U : Set (ℝ × ℝ) := {z | (k = j ∧ ∃ n : ℤ, |z.1 - z.2 - n * (2 * π)| < r) ∨
      ∃ n n' : ℤ, marks g k n ∧ marks g j n' ∧ |z.1 - n * π| < w ∧ |z.2 - n' * π| < w} with hU
    have hUo : IsOpen U := by
      simp only [hU, ofPred_or, ofPred_and, ofPred_exists]
      refine (isOpen_const.inter (isOpen_iUnion fun n =>
        isOpen_lt (by fun_prop) continuous_const)).union
        (isOpen_iUnion fun n => isOpen_iUnion fun n' => isOpen_const.inter (isOpen_const.inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            (isOpen_lt (by fun_prop) continuous_const))))
    set T : Set (ℝ × ℝ) := (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) \ U with hT
    have hTc : IsCompact T := (isCompact_Icc.prod isCompact_Icc).diff hUo
    have hG : Continuous fun z : ℝ × ℝ => ‖d.c k z.1 - d.c j z.2‖ :=
      (((hd.smooth_c k).continuous.comp continuous_fst).sub
        ((hd.smooth_c j).continuous.comp continuous_snd)).norm
    obtain ⟨η₀, hη0, hmin⟩ : ∃ η₀ > 0, ∀ z ∈ T, η₀ ≤ ‖d.c k z.1 - d.c j z.2‖ := by
      rcases T.eq_empty_or_nonempty with he' | hne
      · exact ⟨1, one_pos, fun z hz => by simp [he'] at hz⟩
      obtain ⟨z₀, hz₀, hm⟩ := hTc.exists_isMinOn hne hG.continuousOn
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => hz₀.2 ?_), fun z hz => hm hz⟩
      have hl := he.inj k hk j hj _ _ h
      rcases lt_trichotomy k j with hkj | rfl | hkj
      · obtain ⟨rfl, -, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := loop_eq_loop_of_lt hr hkj hj hl
        refine Or.inr ⟨2 * i + 1, 2 * i', Or.inr ⟨⟨i, rfl⟩, hj⟩,
          Or.inl ⟨even_two_mul i', k.succ_pos⟩, ?_, ?_⟩ <;>
          · push_cast
            simp only [hi, hi']
            ring_nf
            simpa using hw
      · obtain ⟨i, hi⟩ := loop_eq_loop_self hr hk hl
        exact Or.inl ⟨rfl, i, by rw [hi]; ring_nf; simpa using hr0⟩
      · obtain ⟨rfl, -, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := loop_eq_loop_of_lt hr hkj hk hl.symm
        refine Or.inr ⟨2 * i', 2 * i + 1, Or.inl ⟨even_two_mul i', j.succ_pos⟩,
          Or.inr ⟨⟨i, rfl⟩, hk⟩, ?_, ?_⟩ <;>
          · push_cast
            simp only [hi, hi']
            ring_nf
            simpa using hw
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hη0)] with η hη θ φ
    set i : ℤ := ⌊θ / (2 * π)⌋ with hi
    set i' : ℤ := ⌊φ / (2 * π)⌋ with hi'
    by_cases hU' : (θ - i * (2 * π), φ - i' * (2 * π)) ∈ U
    · right
      rcases hU' with ⟨rfl, n, hn⟩ | ⟨n, n', hn, hn', h1, h2⟩
      · refine Or.inl ⟨rfl, n + i - i', ?_⟩
        push_cast
        rwa [show θ - φ - ((n : ℝ) + i - i') * (2 * π) =
          θ - i * (2 * π) - (φ - i' * (2 * π)) - n * (2 * π) by ring]
      · refine Or.inr ⟨n + 2 * i, n' + 2 * i',
          (iff_of_even_sub (marks_add_two g k) ⟨i, by ring⟩).2 hn,
          (iff_of_even_sub (marks_add_two g j) ⟨i', by ring⟩).2 hn', ?_, ?_⟩ <;> push_cast
        · rwa [show θ - ((n : ℝ) + 2 * i) * π = θ - i * (2 * π) - n * π by ring]
        · rwa [show φ - ((n' : ℝ) + 2 * i') * π = φ - i' * (2 * π) - n' * π by ring]
    · left
      have hI : ∀ x : ℝ, x - ⌊x / (2 * π)⌋ * (2 * π) ∈ Icc 0 (2 * π) := fun x => by
        have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (x / (2 * π)))
        have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (x / (2 * π)))
        constructor <;> linarith
      have h := hmin _ ⟨⟨hI θ, hI φ⟩, hU'⟩
      simp only [(hd.periodic_c k).sub_int_mul_eq, (hd.periodic_c j).sub_int_mul_eq] at h
      exact hη.trans h
  obtain ⟨η, hη, hall⟩ := ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 : ℝ) < η from self_mem_nhdsWithin).and
    ((Finset.range (2 * g)).eventually_all.2 fun k hk => (Finset.range (2 * g)).eventually_all.2
      fun j hj => key k (Finset.mem_range.1 hk) j (Finset.mem_range.1 hj))).exists
  exact ⟨η, hη, fun k hk j hj => hall k (Finset.mem_range.2 hk) j (Finset.mem_range.2 hj)⟩

/-- Near every time one of the first two coordinates has no critical point. -/
theorem exists_dominant {d : SpineData} (hd : IsData g a δ d)
    (hreg : ∀ k < 2 * g, ∀ θ, deriv (d.c k) θ 0 ≠ 0 ∨ deriv (d.c k) θ 1 ≠ 0) :
    ∃ r > 0, ∀ k < 2 * g, ∀ θ, ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧
      ∀ t : ℝ, |t - θ| ≤ r → deriv (d.c k) t i ≠ 0 := by
  have key : ∀ k < 2 * g, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧
      ∀ t : ℝ, |t - θ| ≤ r → deriv (d.c k) t i ≠ 0 := by
    intro k hk
    set U : Bool → Set ℝ := fun b => {t | deriv (d.c k) t (if b then 0 else 1) ≠ 0} with hU
    obtain ⟨ρ, hρ, hcover⟩ := lebesgue_number_lemma_of_metric
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (c := U)
      (fun b => isClosed_singleton.isOpen_compl.preimage ((EuclideanSpace.proj (𝕜 := ℝ)
        (if b then (0 : Fin 3) else 1)).continuous.comp
          (contDiff_infty_iff_deriv.1 (hd.smooth_c k)).2.continuous))
      (fun t _ => mem_iUnion.2 <| (hreg k hk t).elim
        (fun h => ⟨true, by simpa [hU] using h⟩) fun h => ⟨false, by simpa [hU] using h⟩)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hρ)] with r hr θ
    set n : ℤ := ⌊θ / (2 * π)⌋ with hn
    have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (θ / (2 * π)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (θ / (2 * π)))
    obtain ⟨b, hb⟩ := hcover (θ - n * (2 * π))
      ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩
    refine ⟨if b then 0 else 1, by cases b <;> simp, fun t ht => ?_⟩
    have h3 : t - n * (2 * π) ∈ U b := hb (by
      rw [Metric.mem_ball, Real.dist_eq, show t - n * (2 * π) - (θ - n * (2 * π)) = t - θ by ring]
      exact ht.trans_lt hr)
    simpa only [hU, mem_ofPred_eq, (periodic_deriv (hd.periodic_c k)).sub_int_mul_eq] using h3
  obtain ⟨r, hr, hall⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 : ℝ) < r from self_mem_nhdsWithin).and
    ((Finset.range (2 * g)).eventually_all.2 fun k hk => key k (Finset.mem_range.1 hk))).exists
  exact ⟨r, hr, fun k hk => hall k (Finset.mem_range.2 hk)⟩

/-- An interval on which a staircase coordinate stands still lies in a constant step. -/
theorem IsStairValues.exists_step_of_eq {S : ℤ → Prop} {m : ℕ} {w : ℝ} {c : ℤ} {ρ f : ℝ → ℝ}
    {X : ℤ → ℝ} {η : ℝ} (h : IsStairValues S m w c ρ f X η) {α β s : ℝ} (hlt : α < β) (hs : s ≠ 0)
    (hmono : ∀ t ∈ Ioo α β, 0 ≤ s * deriv (stairCoord S m w c ρ f X) t)
    (heq : stairCoord S m w c ρ f X α = stairCoord S m w c ρ f X β) :
    ∃ q : ℤ, ρ α ∈ Icc (2 * q + c : ℝ) (2 * q + c + 1) ∧
      ρ β ∈ Icc (2 * q + c : ℝ) (2 * q + c + 1) := by
  have hdiff := h.contDiff_stairCoord.differentiable (by simp)
  have hm : MonotoneOn (fun t => s * stairCoord S m w c ρ f X t) (Icc α β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_const.mul hdiff.continuous).continuousOn
      ((differentiable_const s).mul hdiff).differentiableOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [deriv_const_mul_field']
    exact hmono t ht
  have hzero : ∀ t ∈ Ioo α β, deriv (stairCoord S m w c ρ f X) t = 0 := fun t ht => by
    refine (hdiff t).hasDerivAt.unique
      ((hasDerivAt_const t (stairCoord S m w c ρ f X α)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have h1 := hm (left_mem_Icc.2 hlt.le) (Ioo_subset_Icc_self hu) hu.1.le
    have h2 := hm (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hlt.le) hu.2.le
    simp only [← heq] at h2
    exact mul_left_cancel₀ hs (le_antisymm h2 h1)
  have hfree : ∀ q : ℤ, ∀ u ∈ Ioo (ρ α) (ρ β),
      u ∉ Ioo (2 * q + c + 1 : ℝ) (2 * q + c + 2) := fun q u hu hu' => by
    have h1 := h.mul_deriv_stairCoord_pos (q := q) (θ := invFun ρ u)
      (by rwa [h.warp.apply_invFun])
    rw [hzero _ ⟨h.warp.lt_invFun.2 hu.1, h.warp.invFun_lt.2 hu.2⟩, mul_zero] at h1
    exact lt_irrefl _ h1
  have hρlt : ρ α < ρ β := h.warp.strictMono hlt
  set t₀ := invFun ρ ((ρ α + ρ β) / 2) with ht₀
  have hρ0 : ρ t₀ = (ρ α + ρ β) / 2 := h.warp.apply_invFun _
  obtain ⟨q, hq | hq⟩ := IsStairValues.exists_step c ρ t₀
  swap
  · exact absurd hq (hfree q _ ⟨by linarith, by linarith⟩)
  refine ⟨q, ⟨?_, by linarith [hq.2]⟩, by linarith [hq.1], ?_⟩
  · by_contra hc
    rw [not_le] at hc
    refine hfree (q - 1) ((max (ρ α) (2 * q + c - 1) + (2 * q + c)) / 2) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      push_cast <;> rcases max_cases (ρ α) (2 * q + c - 1 : ℝ) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      linarith [hq.1, hq.2]
  · by_contra hc
    rw [not_le] at hc
    refine hfree q ((2 * q + c + 1 + min (ρ β) (2 * q + c + 2)) / 2) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      rcases min_cases (ρ β) (2 * q + c + 2 : ℝ) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      linarith [hq.1, hq.2]

/-- The segment from a long vector to a nearby one avoids the origin. -/
theorem lerp_ne_zero_of_close {x y : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ‖y - x‖ < ‖x‖) : (1 - t) • x + t • y ≠ 0 := fun h0 => by
  have e : (1 - t) • x + t • y = x + t • (y - x) := by module
  rw [e, add_eq_zero_iff_eq_neg] at h0
  have h1 := congrArg norm h0
  rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h1
  nlinarith [norm_nonneg (y - x), ht.2]

theorem norm_le_sum_abs (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), abs_nonneg (v 0), abs_nonneg (v 1),
    abs_nonneg (v 2), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

/-- **Normal data are isotopic to rectilinear data.** -/
theorem exists_rectilinear (hr : IsRoots g a) (hδ : IsWindow g a δ) {d : SpineData}
    (hd : IsData g a δ d) (he : IsEmbedded g a d)
    (hv : ∀ k, k + 1 < 2 * g → d.A k 0 ≠ 0 ∧ d.A k 1 = 0 ∧ d.A k 2 = 0 ∧ d.B k 0 = 0 ∧
      d.B k 1 ≠ 0 ∧ d.B k 2 = 0 ∧ d.D k = 0)
    (hgen : ∀ k j, k + 1 < 2 * g → j + 1 < 2 * g → k ≠ j →
      d.p k 0 ≠ d.p j 0 ∧ d.p k 1 ≠ d.p j 1)
    (hreg : ∀ k < 2 * g, ∀ θ, deriv (d.c k) θ 0 ≠ 0 ∨ deriv (d.c k) θ 1 ≠ 0) :
    ∃ (δ' : ℝ) (d' : SpineData) (r : ℕ → Rail), IsWindow g a δ' ∧ IsRectilinear g a δ' d' r ∧
      IsEmbedded g a d' ∧ SpineIsotopic g a (realise g a δ d) (realise g a δ' d') := by
  classical
  obtain ⟨r₀, hr₀, hdom⟩ := exists_dominant hd hreg
  obtain ⟨W, hWs, hW0⟩ := ((eventually_straight hr hδ hd hv hreg).and
    (show ∀ᶠ W in 𝓝[>] (0 : ℝ), (0 : ℝ) < W from self_mem_nhdsWithin)).exists
  set w := min (min (W / 6) (r₀ / 10)) (π / 12) with hwdef
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hwW : 6 * w ≤ W := by
    linarith [min_le_left (min (W / 6) (r₀ / 10)) (π / 12), min_le_left (W / 6) (r₀ / 10)]
  have hwr : 10 * w ≤ r₀ := by
    linarith [min_le_left (min (W / 6) (r₀ / 10)) (π / 12), min_le_right (W / 6) (r₀ / 10)]
  have hwπ : 5 * w < π := by
    linarith [min_le_right (min (W / 6) (r₀ / 10)) (π / 12), Real.pi_pos]
  obtain ⟨η₀, hη₀, hgap⟩ := exists_gap hr hd he (half_pos hr₀) hw
  set ε := η₀ / 40 with hεdef
  have hε : 0 < ε := by positivity
  choose ρ hρ hshort hfast hclose using fun k => exists_warps (marks_add_two g k) hw hwπ
  have hcs : ∀ k (i : Fin 3), ContDiff ℝ ∞ fun θ => d.c k θ i := fun k i =>
    contDiff_euclidean.1 (hd.smooth_c k) i
  have hcp : ∀ k (i : Fin 3), Periodic (fun θ => d.c k θ i) (2 * π) := fun k i θ =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (hd.periodic_c k θ)
  have hcd : ∀ k (i : Fin 3) θ, deriv (fun t => d.c k t i) θ = deriv (d.c k) θ i := fun k i θ =>
    (Rail.hasDerivAt_coord ((hd.smooth_c k).differentiable (by simp) θ) i).deriv
  have hX := eventually_exists_stairValues (f := fun k θ => d.c k θ 0) (c := 0) hw hwW hwπ hε
    (fun k => hcs k 0) (fun k => hcp k 0)
    (fun k hk n hn hev θ hθ => (((hWs k hk n hn).2.2 θ hθ).1 (by simpa using hev)).1)
    (fun k hk n hn hodd θ hθ => by
      rw [hcd]
      exact (((hWs k hk n hn).2.2 θ hθ).2.1 (by simpa using hodd)).2)
    (fun k hk j hj n n' hn hn' hev hev' h => by
      rw [add_zero] at hev hev'
      rcases hn with ⟨-, hk0⟩ | ⟨ho, -⟩
      swap
      · exact absurd hev (Int.not_even_iff_odd.2 ho)
      rcases hn' with ⟨-, hj0⟩ | ⟨ho, -⟩
      swap
      · exact absurd hev' (Int.not_even_iff_odd.2 ho)
      rw [(hWs k hk n (Or.inl ⟨hev, hk0⟩)).1 hev,
        (hWs j hj n' (Or.inl ⟨hev', hj0⟩)).1 hev'] at h
      by_contra hne
      exact (hgen (k - 1) (j - 1) (by omega) (by omega) (by omega)).1 h)
    hρ hshort hclose
  have hY := eventually_exists_stairValues (f := fun k θ => d.c k θ 1) (c := 1) hw hwW hwπ hε
    (fun k => hcs k 1) (fun k => hcp k 1)
    (fun k hk n hn hev θ hθ => (((hWs k hk n hn).2.2 θ hθ).2.1
      (by simpa [Int.even_add, Int.not_even_iff_odd] using hev)).1)
    (fun k hk n hn hodd θ hθ => by
      rw [hcd]
      exact (((hWs k hk n hn).2.2 θ hθ).1
        (by simpa [Int.odd_add, Int.not_odd_iff_even] using hodd)).2)
    (fun k hk j hj n n' hn hn' hev hev' h => by
      have ho : Odd n := by simpa [Int.even_add, Int.not_even_iff_odd] using hev
      have ho' : Odd n' := by simpa [Int.even_add, Int.not_even_iff_odd] using hev'
      rcases hn with ⟨h', -⟩ | ⟨-, hk1⟩
      · exact absurd h' (Int.not_even_iff_odd.2 ho)
      rcases hn' with ⟨h', -⟩ | ⟨-, hj1⟩
      · exact absurd h' (Int.not_even_iff_odd.2 ho')
      rw [(hWs k hk n (Or.inr ⟨ho, hk1⟩)).2.1 ho,
        (hWs j hj n' (Or.inr ⟨ho', hj1⟩)).2.1 ho'] at h
      by_contra hne
      exact (hgen k j hk1 hj1 hne).2 h)
    hρ hshort hclose
  have hT2 : 0 < deriv Real.smoothTransition (1 / 2) :=
    Real.deriv_smoothTransition_pos (by norm_num) (by norm_num)
  have hZ : ∀ k < 2 * g, ∀ᶠ N in atTop, ∀ θ, deriv (fun t => d.c k t 2) θ = 0 ∨
      |deriv (fun t => d.c k t 2) θ| <
        ε * (2 * deriv (ρ k N) θ) * deriv Real.smoothTransition (1 / 2) := by
    intro k hk
    have hper : Periodic (fun θ => deriv (d.c k) θ 2) (2 * π) := fun θ =>
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (periodic_deriv (hd.periodic_c k) θ)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      (contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 (hd.smooth_c k)).2
        2).continuous.continuousOn
    filter_upwards [hfast k (M / (ε * 2 * deriv Real.smoothTransition (1 / 2)))] with N hN θ
    rw [hcd]
    by_cases hwin : ∀ n, marks g k n → 2 * w ≤ |θ - n * π|
    swap
    · push Not at hwin
      obtain ⟨n, hn, hlt⟩ := hwin
      exact Or.inl ((hWs k hk n hn).2.2 θ (hlt.le.trans (by linarith))).2.2.1
    · right
      obtain ⟨x, hx, hxθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
      simp only at hxθ
      have h1 : |deriv (d.c k) θ 2| ≤ M := by
        rw [hxθ]
        simpa [Real.norm_eq_abs] using hM x (Ico_subset_Icc_self hx)
      have h2 := (div_lt_iff₀ (mul_pos (mul_pos hε two_pos) hT2)).1 (hN θ hwin)
      calc |deriv (d.c k) θ 2| ≤ M := h1
        _ < _ := h2
        _ = _ := by ring
  obtain ⟨N, hN, ⟨X, hXv, hXi, hXs⟩, ⟨Y, hYv, hYi, hYs⟩, hZN, hsh⟩ := ((eventually_ge_atTop 1).and
    (hX.and (hY.and (((Finset.range (2 * g)).eventually_all.2 fun k hk =>
      hZ k (Finset.mem_range.1 hk)).and
        ((Finset.range (2 * g)).eventually_all.2 fun k _ => hshort k))))).exists
  have hm3 : 3 ≤ 2 * N + 1 := by omega
  have hheight := fun k (hk : k < 2 * g) => exists_height (marks_add_two g k) hm3 (hρ k N)
    (by linarith) (hcs k 2) (hcp k 2) hε (hZN k (Finset.mem_range.2 hk))
  choose! Z hZs hZp hZε hZw hZj using hheight
  set G : ℕ → Fin 3 → ℝ → ℝ := fun k => ![
    stairCoord (marks g k) (2 * N + 1) w 0 (ρ k N) (fun θ => d.c k θ 0) (X k),
    stairCoord (marks g k) (2 * N + 1) w 1 (ρ k N) (fun θ => d.c k θ 1) (Y k),
    Z k] with hG
  set c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun k θ =>
    if k < 2 * g then WithLp.toLp 2 fun i => G k i θ else d.c k θ with hc'
  have hcoord : ∀ k < 2 * g, ∀ θ (i : Fin 3), c' k θ i = G k i θ := fun k hk θ i => by
    simp [hc', hk]
  have hGs : ∀ k < 2 * g, ∀ i, ContDiff ℝ ∞ (G k i) := fun k hk i => by
    fin_cases i
    exacts [(hXv k hk).contDiff_stairCoord, (hYv k hk).contDiff_stairCoord, hZs k hk]
  have hGp : ∀ k < 2 * g, ∀ i, Periodic (G k i) (2 * π) := fun k hk i => by
    fin_cases i
    exacts [(hXv k hk).periodic_stairCoord, (hYv k hk).periodic_stairCoord, hZp k hk]
  have hs : ∀ k, ContDiff ℝ ∞ (c' k) := fun k => by
    by_cases hk : k < 2 * g
    · exact contDiff_euclidean.2 fun i => by simpa only [hcoord k hk] using hGs k hk i
    · simpa [hc', hk] using hd.smooth_c k
  have hp : ∀ k, Periodic (c' k) (2 * π) := fun k θ => by
    by_cases hk : k < 2 * g
    · ext i
      rw [hcoord k hk, hcoord k hk, hGp k hk i θ]
    · simpa [hc', hk] using hd.periodic_c k θ
  have hder : ∀ k < 2 * g, ∀ θ i, deriv (c' k) θ i = deriv (G k i) θ := fun k hk θ i => by
    rw [← (Rail.hasDerivAt_coord ((hs k).differentiable (by simp) θ) i).deriv]
    simp only [hcoord k hk]
  have hexact : ∀ k < 2 * g, ∀ n, marks g k n → ∀ θ : ℝ, |θ - n * π| ≤ w → c' k θ = d.c k θ :=
    fun k hk n hn θ hθ => by
      ext i
      rw [hcoord k hk]
      fin_cases i
      exacts [(hXv k hk).stairCoord_of_window hn hθ, (hYv k hk).stairCoord_of_window hn hθ,
        hZw k hk n hn θ hθ]
  have hnear : ∀ k < 2 * g, ∀ θ, ‖c' k θ - d.c k θ‖ ≤ 9 * ε := fun k hk θ => by
    refine (norm_le_sum_abs _).trans ?_
    simp only [PiLp.sub_apply, hcoord k hk, hG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith [(hXv k hk).abs_stairCoord_sub_le θ, (hYv k hk).abs_stairCoord_sub_le θ,
      hZε k hk θ]
  -- the rails
  set rl : ℕ → Rail := fun k =>
    ⟨2 * N + 1, fun i => invFun (ρ k N) i, X k, Y k⟩ with hrl
  have hmem : ∀ k (lo hi : ℤ) θ, θ ∈ Icc ((rl k).τ lo) ((rl k).τ hi) →
      ρ k N θ ∈ Icc (lo : ℝ) hi := fun k lo hi θ hθ =>
    ⟨(hρ k N).invFun_le.1 hθ.1, (hρ k N).le_invFun.1 hθ.2⟩
  have hmem' : ∀ k (lo hi : ℤ) θ, θ ∈ Ioo ((rl k).τ lo) ((rl k).τ hi) →
      ρ k N θ ∈ Ioo (lo : ℝ) hi := fun k lo hi θ hθ =>
    ⟨(hρ k N).invFun_lt.1 hθ.1, (hρ k N).lt_invFun.1 hθ.2⟩
  have hrail : ∀ k < 2 * g, (rl k).IsRailOf (c' k) := fun k hk =>
    { pos := Nat.succ_pos _
      strictMono := fun i j hij => (hρ k N).invFun_lt.2 (by
        rw [(hρ k N).apply_invFun]; exact_mod_cast hij)
      period := fun i => by
        show invFun (ρ k N) ((i + 2 * ((2 * N + 1 : ℕ) : ℤ) : ℤ) : ℝ) = _
        rw [show ((i + 2 * ((2 * N + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
          i + ((1 : ℤ) : ℝ) * (2 * ((2 * N + 1 : ℕ) : ℝ)) by push_cast; ring,
          (hρ k N).invFun_add, Int.cast_one, one_mul]
      periodic_X := fun q => (hXv k hk).periodic_X q
      periodic_Y := fun q => (hYv k hk).periodic_X q
      vertical := fun q θ hθ => by
        have h := hmem k _ _ θ hθ
        push_cast at h
        rw [hcoord k hk]
        exact (hXv k hk).stairCoord_of_mem (by simpa using h)
      horizontal := fun q θ hθ => by
        have h := hmem k _ _ θ hθ
        push_cast at h
        rw [hcoord k hk]
        exact (hYv k hk).stairCoord_of_mem ⟨by push_cast; linarith [h.1],
          by push_cast; linarith [h.2]⟩
      deriv_vertical := fun q θ hθ => by
        have h := hmem' k _ _ θ hθ
        push_cast at h
        rw [hder k hk]
        have h1 := (hYv k hk).mul_deriv_stairCoord_pos (q := q - 1)
          ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
        rwa [sub_add_cancel] at h1
      deriv_horizontal := fun q θ hθ => by
        have h := hmem' k _ _ θ hθ
        push_cast at h
        rw [hder k hk]
        exact (hXv k hk).mul_deriv_stairCoord_pos (by simpa using h)
      up := fun q => by
        show 0 < deriv (c' k) (invFun (ρ k N) ((2 * q : ℤ) : ℝ)) 2
        rw [hder k hk]
        push_cast
        exact (hZj k hk q).1
      down := fun q => by
        show deriv (c' k) (invFun (ρ k N) ((2 * q + 1 : ℤ) : ℝ)) 2 < 0
        rw [hder k hk]
        push_cast
        exact (hZj k hk q).2 }
  -- the dominant coordinate moves with the old one
  have hweak : ∀ k < 2 * g, ∀ (i : Fin 3), (i = 0 ∨ i = 1) → ∀ θ, (∀ t : ℝ, |t - θ| ≤ r₀ →
      deriv (d.c k) t i ≠ 0) → ∀ t : ℝ, |t - θ| ≤ r₀ / 2 →
      0 ≤ deriv (d.c k) θ i * deriv (G k i) t := by
    intro k hk i hi θ hθ t ht
    have hsgn : ∀ u : ℝ, |u - θ| ≤ r₀ → 0 < deriv (d.c k) θ i * deriv (d.c k) u i := fun u hu =>
      mul_pos_of_forall_ne_zero
        (contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 (hd.smooth_c k)).2 i).continuous
        (fun x hx => hθ x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        ⟨by linarith, by linarith⟩
        (show u ∈ Icc (θ - r₀) (θ + r₀) from
          ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩)
    have hs' := hsh k (Finset.mem_range.2 hk)
    have hρk := hρ k N
    have hbox : ∀ lo hi : ℝ, lo ≤ ρ k N t → ρ k N t ≤ hi → hi - lo ≤ 4 →
        ∀ u ∈ Icc (invFun (ρ k N) lo) (invFun (ρ k N) hi),
          |u - θ| ≤ r₀ := fun lo hi h1 h2 h3 u hu => by
      have h4 := hs' (invFun (ρ k N) lo) (invFun (ρ k N) hi)
        (by rw [hρk.apply_invFun, hρk.apply_invFun]; linarith)
      have h5 : invFun (ρ k N) lo ≤ t := hρk.invFun_le.2 h1
      have h6 : t ≤ invFun (ρ k N) hi := hρk.le_invFun.2 h2
      rw [abs_le] at ht ⊢
      constructor <;> linarith [hu.1, hu.2]
    rcases hi with rfl | rfl
    · refine (hXv k hk).mul_deriv_stairCoord_nonneg fun q hq => hXs k hk q _ fun u hu => ?_
      rw [hcd]
      push_cast at hq
      exact hsgn u (hbox _ _ (by push_cast; linarith [hq.1]) (by push_cast; linarith [hq.2])
        (by push_cast; linarith) u hu)
    · refine (hYv k hk).mul_deriv_stairCoord_nonneg fun q hq => hYs k hk q _ fun u hu => ?_
      rw [hcd]
      push_cast at hq
      exact hsgn u (hbox _ _ (by push_cast; linarith [hq.1]) (by push_cast; linarith [hq.2])
        (by push_cast; linarith) u hu)
  -- nearby points of one circle
  have hpair : ∀ k < 2 * g, ∀ α β : ℝ, α < β → β - α < r₀ / 2 → ∀ t ∈ Ioc (0 : ℝ) 1,
      (1 - t) • (d.c k β - d.c k α) + t • (c' k β - c' k α) ≠ 0 := by
    intro k hk α β hlt hlen t ht h0
    obtain ⟨i, hi, hne⟩ := hdom k hk α
    set s := deriv (d.c k) α i with hs_def
    have hs0 : s ≠ 0 := hne α (by simp [hr₀.le])
    have hin : ∀ u ∈ Icc α β, |u - α| ≤ r₀ / 2 := fun u hu => by
      rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
      linarith [hu.2]
    have hold : 0 < s * (d.c k β i - d.c k α i) := by
      refine mul_sub_pos ((hcs k i).differentiable (by simp)) hlt fun u hu => ?_
      rw [hcd]
      exact mul_pos_of_forall_ne_zero
        (contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 (hd.smooth_c k)).2 i).continuous
        (fun x hx => hne x ((hin x hx).trans (by linarith))) (left_mem_Icc.2 hlt.le) hu
    have hnew : 0 ≤ s * (G k i β - G k i α) := by
      have hm : MonotoneOn (fun u => s * G k i u) (Icc α β) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (continuous_const.mul (hGs k hk i).continuous).continuousOn
          ((differentiable_const s).mul
            ((hGs k hk i).differentiable (by simp))).differentiableOn fun u hu => ?_
        rw [interior_Icc] at hu
        rw [deriv_const_mul_field']
        exact hweak k hk i hi α hne u (hin u (Ioo_subset_Icc_self hu))
      have h1 : s * G k i α ≤ s * G k i β :=
        hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
      linarith
    have hci : (1 - t) * (d.c k β i - d.c k α i) + t * (G k i β - G k i α) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h0
      simpa [hcoord k hk] using this
    rcases ht.2.lt_or_eq with ht1 | rfl
    · have h5 : (1 - t) * (s * (d.c k β i - d.c k α i)) + t * (s * (G k i β - G k i α)) = 0 := by
        linear_combination s * hci
      linarith [mul_pos (sub_pos.2 ht1) hold, mul_nonneg ht.1.le hnew]
    · rw [sub_self, zero_smul, zero_add, one_smul, sub_eq_zero] at h0
      have hmono : ∀ u ∈ Ioo α β, 0 ≤ s * deriv (G k i) u := fun u hu =>
        hweak k hk i hi α hne u (hin u (Ioo_subset_Icc_self hu))
      have heq : G k i α = G k i β := by rw [← hcoord k hk, ← hcoord k hk, h0]
      have hdiff : Differentiable ℝ (c' k) := (hs k).differentiable (by simp)
      rcases hi with rfl | rfl
      · obtain ⟨q, hα, hβ⟩ := (hXv k hk).exists_step_of_eq hlt hs0 hmono heq
        push_cast at hα hβ
        have hv : ∀ u, ρ k N u ∈ Icc (2 * q + 0 : ℝ) (2 * q + 0 + 1) → u ∈ (rl k).vertI q :=
          fun u hu => ⟨(hρ k N).invFun_le.2 (by push_cast; linarith [hu.1]),
            (hρ k N).le_invFun.2 (by push_cast; linarith [hu.2])⟩
        exact hlt.ne (((hrail k hk).strictMonoOn_vertI hdiff q).injOn (hv α hα) (hv β hβ)
          (by simp only [h0]))
      · obtain ⟨q, hα, hβ⟩ := (hYv k hk).exists_step_of_eq hlt hs0 hmono heq
        push_cast at hα hβ
        have hv : ∀ u, ρ k N u ∈ Icc (2 * q + 1 : ℝ) (2 * q + 1 + 1) → u ∈ (rl k).horI q :=
          fun u hu => ⟨(hρ k N).invFun_le.2 (by push_cast; linarith [hu.1]),
            (hρ k N).le_invFun.2 (by push_cast; linarith [hu.2])⟩
        exact hlt.ne (((hrail k hk).strictMonoOn_horI hdiff q).injOn (hv α hα) (hv β hβ)
          (by simp only [h0]))
  have key : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, loop g a k θ ≠ loop g a j φ →
      ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) • (d.c k θ - d.c j φ) + t • (c' k θ - c' j φ) ≠ 0 := by
    intro k hk j hj θ φ hne t ht
    rcases hgap k hk j hj θ φ with h | ⟨rfl, n, hn⟩ | ⟨n, n', hn, hn', h1, h2⟩
    · refine lerp_ne_zero_of_close ⟨ht.1.le, ht.2⟩ (lt_of_le_of_lt (b := 18 * ε) ?_
        (lt_of_lt_of_le (b := η₀) ?_ h))
      · calc ‖c' k θ - c' j φ - (d.c k θ - d.c j φ)‖
            = ‖(c' k θ - d.c k θ) - (c' j φ - d.c j φ)‖ := by congr 1; abel
          _ ≤ ‖c' k θ - d.c k θ‖ + ‖c' j φ - d.c j φ‖ := norm_sub_le _ _
          _ ≤ 18 * ε := by linarith [hnear k hk θ, hnear j hj φ]
      · rw [hεdef]
        linarith
    · set φ' := φ + n * (2 * π) with hφ'
      have e1 : c' k φ' = c' k φ := (hp k).int_mul n φ
      have e2 : d.c k φ' = d.c k φ := (hd.periodic_c k).int_mul n φ
      have hd' : |θ - φ'| < r₀ / 2 := by
        rwa [hφ', show θ - (φ + n * (2 * π)) = θ - φ - n * (2 * π) by ring]
      rw [abs_lt] at hd'
      rw [← e1, ← e2]
      rcases lt_trichotomy θ φ' with h | h | h
      · have := hpair k hk θ φ' h (by linarith) t ht
        intro h0
        refine this ?_
        rw [← neg_eq_zero, ← h0]
        module
      · refine absurd ?_ hne
        have hper : Periodic (fun x : ℝ => loop g a k x) (2 * π) := fun x => by
          push_cast
          exact loop_add_two_pi g a k x
        rw [h]
        exact hper.int_mul n φ
      · exact hpair k hk φ' θ h (by linarith) t ht
    · rw [hexact k hk n hn θ h1.le, hexact j hj n' hn' φ h2.le, ← add_smul, sub_add_cancel,
        one_smul]
      exact sub_ne_zero.2 fun h => hne (he.inj k hk j hj θ φ h)
  have hinj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, c' k θ = c' j φ →
      loop g a k θ = loop g a j φ := fun k hk j hj θ φ h => by_contra fun hne =>
    key k hk j hj θ φ hne 1 ⟨one_pos, le_rfl⟩ (by simp [h])
  -- the smaller windows
  obtain ⟨δ', hδ'0, hδ'δ, hδ'r⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : ℝ) < x from
    self_mem_nhdsWithin).and ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ δ from
      nhdsWithin_le_nhds (eventually_le_nhds hδ.1)).and
      ((Finset.range (2 * g)).eventually_all.2 fun k hk => nhdsWithin_le_nhds
        (eventually_lt_nhds (mul_pos (rad_pos hr (Finset.mem_range.1 hk)) (sub_pos.2
          (show Real.cos w < 1 by
            rw [← Real.cos_zero]
            exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hw.le, by linarith⟩
              hw))))))).exists
  have hδ' := hδ.mono hδ'0 hδ'δ
  have hfst : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a k θ).re - a (k + 1)| ≤ δ' →
      ∃ n, marks g k n ∧ Odd n ∧ |θ - n * π| < w := fun k hk θ hθ => by
    rw [loopX_ofReal, Complex.ofReal_re, show mid a k - rad a k * Real.cos θ - a (k + 1) =
      -(rad a k * (1 + Real.cos θ)) by simp only [mid, rad]; ring, abs_neg] at hθ
    have hrad := rad_pos hr (show k < 2 * g by omega)
    have h1 := (le_abs_self _).trans hθ
    have h2 := hδ'r k (Finset.mem_range.2 (by omega))
    obtain ⟨i, hi⟩ := exists_abs_sub_lt_of_cos_lt (θ := θ - π) hw.le (by linarith)
      (by rw [Real.cos_sub_pi]; nlinarith)
    refine ⟨2 * i + 1, Or.inr ⟨⟨i, rfl⟩, hk⟩, ⟨i, rfl⟩, ?_⟩
    push_cast
    rwa [show θ - (2 * (i : ℝ) + 1) * π = θ - π - i * (2 * π) by ring]
  have hsnd : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a (k + 1) θ).re - a (k + 1)| ≤ δ' →
      ∃ n, marks g (k + 1) n ∧ Even n ∧ |θ - n * π| < w := fun k hk θ hθ => by
    rw [loopX_ofReal, Complex.ofReal_re, show mid a (k + 1) - rad a (k + 1) * Real.cos θ -
      a (k + 1) = rad a (k + 1) * (1 - Real.cos θ) by simp only [mid, rad]; ring] at hθ
    have hrad := rad_pos hr hk
    have h1 := (le_abs_self _).trans hθ
    have h2 := hδ'r (k + 1) (Finset.mem_range.2 hk)
    obtain ⟨i, hi⟩ := exists_abs_sub_lt_of_cos_lt (θ := θ) hw.le (by linarith) (by nlinarith)
    refine ⟨2 * i, Or.inl ⟨even_two_mul i, k.succ_pos⟩, even_two_mul i, ?_⟩
    push_cast
    rwa [show θ - 2 * (i : ℝ) * π = θ - i * (2 * π) by ring]
  have hkeep : ∀ k < 2 * g, ∀ n, marks g k n → ∀ θ : ℝ, |θ - n * π| < w →
      c' k θ = d.c k θ ∧ deriv (c' k) θ = deriv (d.c k) θ := fun k hk n hn θ hθ => by
    refine ⟨hexact k hk n hn θ hθ.le, Filter.EventuallyEq.deriv_eq ?_⟩
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show θ ∈ {t : ℝ | |t - n * π| < w} from hθ)] with t ht
    exact hexact k hk n hn t (le_of_lt ht)
  obtain ⟨ν, hdata, hemb, hiso, -⟩ := exists_carried hr hδ' (hd.mono hδ'δ) he hs hp
    (fun k hk θ hθ => by
      obtain ⟨n, hn, -, h⟩ := hfst k hk θ hθ
      exact hkeep k (by omega) n hn θ h)
    (fun k hk θ hθ => by
      obtain ⟨n, hn, -, h⟩ := hsnd k hk θ hθ
      exact hkeep (k + 1) hk n hn θ h)
    (fun k hk θ => by
      refine ⟨(hrail k hk).deriv_ne_zero θ, ?_⟩
      obtain ⟨i, hi, hne⟩ := hdom k hk θ
      refine ⟨EuclideanSpace.single i (deriv (d.c k) θ i), ?_, ?_⟩ <;>
        simp only [EuclideanSpace.inner_single_left, conj_trivial]
      · exact mul_self_pos.2 (hne θ (by simp [hr₀.le]))
      · rw [hder k hk]
        exact hweak k hk i hi θ hne θ (by simp; linarith))
    hinj (fun k hk j hj θ φ hne t ht => key k hk j hj θ φ hne t (Ioo_subset_Ioc_self ht))
  refine ⟨δ', { d with c := c', ν := ν }, rl, hδ',
    { data := hdata
      rail := hrail
      inj_X := fun k hk j hj q q' h => hXi k hk j hj q q' h
      inj_Y := fun k hk j hj q q' h => hYi k hk j hj q q' h
      window_fst := fun k hk θ hθ => ?_
      window_snd := fun k hk θ hθ => ?_
      joint_ne := fun k hk i n h => ?_
      axis_A := fun k hk => ⟨(hv k hk).2.1, (hv k hk).2.2.1⟩
      axis_B := fun k hk => ⟨(hv k hk).2.2.2.1, (hv k hk).2.2.2.2.2.1⟩
      axis_D := fun k hk => ⟨by simp [(hv k hk).2.2.2.2.2.2], by simp [(hv k hk).2.2.2.2.2.2]⟩
      crossing := fun k hk j hj q q' θ hθ φ hφ h0 h1 => ?_ },
    hemb, (spineIsotopic_realise_mono hr hδ hδ'0 hδ'δ hd he).trans hiso⟩
  · obtain ⟨n, hn, ho, hlt⟩ := hfst k hk θ hθ
    obtain ⟨q, hq⟩ : Odd (n * ((2 * N + 1 : ℕ) : ℤ)) := ho.mul ⟨N, by push_cast; ring⟩
    refine ⟨q, ?_⟩
    have hu := (hρ k N).window n hn θ hlt.le
    have hd' : |(θ - n * π) / (2 * π)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith
    rw [abs_le] at hd'
    have hnq : (n : ℝ) * (2 * N + 1 : ℕ) = 2 * q + 1 := by exact_mod_cast hq
    exact ⟨(hρ k N).invFun_lt.2 (by push_cast; linarith),
      (hρ k N).lt_invFun.2 (by push_cast; linarith)⟩
  · obtain ⟨n, hn, hev, hlt⟩ := hsnd k hk θ hθ
    obtain ⟨q, hq⟩ : Even (n * ((2 * N + 1 : ℕ) : ℤ)) := hev.mul_right _
    refine ⟨q, ?_⟩
    have hu := (hρ (k + 1) N).window n hn θ hlt.le
    have hd' : |(θ - n * π) / (2 * π)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith
    rw [abs_le] at hd'
    have hnq : (n : ℝ) * (2 * N + 1 : ℕ) = q + q := by exact_mod_cast hq
    exact ⟨(hρ (k + 1) N).invFun_lt.2 (by push_cast; linarith),
      (hρ (k + 1) N).lt_invFun.2 (by push_cast; linarith)⟩
  · have h1 : ρ k N (invFun (ρ k N) (i : ℝ)) = i := (hρ k N).apply_invFun _
    change invFun (ρ k N) (i : ℝ) = n * π at h
    rw [h, (hρ k N).centre] at h1
    have h2 : (2 * i : ℤ) = 1 + 2 * (n * ((2 * N + 1 : ℕ) : ℤ)) := by
      have : (2 : ℝ) * i = 1 + 2 * (n * ((2 * N + 1 : ℕ) : ℝ)) := by linarith
      exact_mod_cast this
    omega
  · by_cases h2 : c' k θ 2 = c' j φ 2
    · exact Or.inl (hinj k hk j hj θ φ (by ext i; fin_cases i <;> assumption))
    · exact Or.inr h2

end Knot.SpineModel

end
