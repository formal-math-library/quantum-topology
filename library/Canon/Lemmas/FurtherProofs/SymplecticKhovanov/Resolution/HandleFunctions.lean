/-
A handle between two spheres.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleForm

/-!
# The functions of a handle

A handle exists for the points `-η`, `0`, `η` if `η` is at most one.  It is exact: the area of the
matrices depends on the height only, and the height over the plane makes up for the area there.

## Main results

* `SymplecticKhovanov.IsSpanRadius.exact`: the handle is exact.
* `SymplecticKhovanov.exists_isHandle`: a handle exists.
-/

open Set Real Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SymplecticKhovanov

variable {η s t u : ℝ} {F A R M : ℝ × ℝ → ℝ} {N : ℝ → ℝ} {B : ℝ × ℝ → ℂ}

/-- **The form on the matrices.**  It is that of the potentials. -/
theorem IsSpanRadius.form_eq (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A) (hη : 0 < η)
    (hη' : η ≤ 1) (hB : ContDiff ℝ ∞ B) (hB0 : B (u, t) ≠ 0) (hBe : u < 1 → ∀ᶠ q in 𝓝 (u, t),
      B q ^ 2 * (1 - q.1 ^ 2) = spanEntry R q * (spanEntry R q ^ 2 - η ^ 2)) (hu : u ∈ Icc (-1) 1)
    (ht : spanCap η F u ≤ t ^ 2 + 1) (w : ℝ × ℝ) :
    2 * (conj (spanEntry R (u, t)) * fderiv ℝ (spanEntry R) (u, t) w).im +
      2 * (conj (spanEntry R (u, t) ^ 2 - η ^ 2) *
        (2 * spanEntry R (u, t) * fderiv ℝ (spanEntry R) (u, t) w)).im +
      4 * (1 - u ^ 2) * (conj (B (u, t)) * fderiv ℝ B (u, t) w).im =
    fderiv ℝ A (spanAngle t, R (u, t)) (deriv spanAngle t * w.2, fderiv ℝ R (u, t) w) +
      F (spanAngle t, R (u, t)) * (deriv spanAngle t * w.2) := by
  have hd : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hE : ContDiff ℝ ∞ (spanEntry R) := ((Complex.ofRealCLM.contDiff.comp hR.contDiff).mul
    (contDiff_spanTurn.comp contDiff_snd)).neg
  have h3 : u < 1 → 4 * (1 - u ^ 2) * (conj (B (u, t)) * fderiv ℝ B (u, t) w).im =
      2 * (conj (spanEntry R (u, t) * (spanEntry R (u, t) ^ 2 - η ^ 2)) *
        ((3 * spanEntry R (u, t) ^ 2 - η ^ 2) * fderiv ℝ (spanEntry R) (u, t) w)).im /
          ‖spanEntry R (u, t) * (spanEntry R (u, t) ^ 2 - η ^ 2)‖ := fun hu1 =>
    im_conj_mul_root hd hB0 (by simpa using (hBe hu1).self_of_nhds)
      (fderiv_eq_of_sq (hB.differentiable (by simp) _) (hE.differentiable (by simp) _) (hBe hu1) w)
  rcases le_total |t| 1 with h1 | h1
  · obtain ⟨h2, h4⟩ := hR.small h hη hη' hu.1 h1 ht
    rw [h3 (by linarith), h.eq _ _ h2]
    refine im_spanForm h2.1 ?_ rfl ?_
    · exact pow_lt_pow_left₀ (h2.2.trans_lt (by nlinarith)) h2.1 two_ne_zero
    · rw [fderiv_spanEntry hR.contDiff]
      rfl
  · obtain ⟨ε, h2, h4⟩ : ∃ ε : ℝ, spanTurn t = ε ∧ sin (2 * spanAngle t) = 0 := by
      rcases le_abs.1 h1 with h2 | h2
      · exact ⟨-1, by simp [spanTurn_of_one_le h2], by simp [spanAngle_of_one_le h2]⟩
      · exact ⟨1, by simp [spanTurn_of_le (show t ≤ -1 by linarith)],
          by simp [spanAngle_of_le (show t ≤ -1 by linarith)]⟩
    have h5 : fderiv ℝ (spanEntry R) (u, t) w = ((-(fderiv ℝ R (u, t) w * ε) : ℝ) : ℂ) := by
      rw [fderiv_spanEntry hR.contDiff, deriv_spanAngle_eq_zero h1, h2]
      push_cast
      ring
    have h6 : spanEntry R (u, t) = ((-(R (u, t) * ε) : ℝ) : ℂ) := by
      rw [spanEntry, h2]
      push_cast
      ring
    have hre : ∀ a b : ℝ, (conj (a : ℂ) * b).im = 0 := by simp
    rw [h5, h6] at h3 ⊢
    generalize -(R (u, t) * ε) = x at h3 ⊢
    generalize -(fderiv ℝ R (u, t) w * ε) = y at h3 ⊢
    have h7 := hre (x ^ 2 - η ^ 2) (2 * x * y)
    have h8 := hre (x * (x ^ 2 - η ^ 2)) ((3 * x ^ 2 - η ^ 2) * y)
    push_cast at h7 h8
    have h9 : 4 * (1 - u ^ 2) * (conj (B (u, t)) * fderiv ℝ B (u, t) w).im = 0 := by
      rcases hu.2.eq_or_lt with rfl | hu1
      · norm_num
      · rw [h3 hu1, h8, mul_zero, zero_div]
    rw [h9, h7, hre, deriv_spanAngle_eq_zero h1, zero_mul, mul_zero, fderiv_apply_prod A,
      h.radial_eq_zero _ h4]
    ring

/-- The form on the plane. -/
theorem im_planeForm (s q b d : ℝ) : (conj ((1 + Complex.I) * (s + q * Complex.I)) *
    ((1 + Complex.I) * (b + d * Complex.I))).im / 2 = s * d - q * b := by
  simp
  ring

/-- **The handle is exact.** -/
theorem IsSpanRadius.exact (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A) (hη : 0 < η)
    (hη' : η ≤ 1) (hN : IsStepIntegral N) (hB : ContDiff ℝ ∞ B)
    (hB0 : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1) 1 → spanCap η F p.1 ≤ p.2 ^ 2 + 1 → B p ≠ 0 ∧
      (p.1 < 1 → ∀ᶠ q in 𝓝 p,
        B q ^ 2 * (1 - q.1 ^ 2) = spanEntry R q * (spanEntry R q ^ 2 - η ^ 2))) :
    ∃ k : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ u s t, u ∈ Icc (-1) 1 →
      t ^ 2 + 1 = spanCap η F u + spanRise η N s → ∀ a b c,
      2 * t * c = deriv (spanCap η F) u * a + deriv (spanRise η N) s * b →
      2 * (conj (spanEntry R (u, t)) * fderiv ℝ (spanEntry R) (u, t) (a, c)).im +
        2 * (conj (spanEntry R (u, t) ^ 2 - η ^ 2) *
          (2 * spanEntry R (u, t) * fderiv ℝ (spanEntry R) (u, t) (a, c))).im +
        4 * (1 - u ^ 2) * (conj (B (u, t)) * fderiv ℝ B (u, t) (a, c)).im +
        (s * fderiv ℝ (fun z : ℝ × ℝ => spanSide z.2 * spanSpread z.1) (s, t) (b, c) -
          spanSide t * spanSpread s * b) = fderiv ℝ k (u, s, t) (a, b, c) := by
  have hside := contDiff_spanSide
  have hspread := contDiff_spanSpread
  have hangle := contDiff_spanAngle
  have hcap := h.contDiff_spanCap
  have hA := h.contDiff_radial
  have hRs := hR.contDiff
  obtain ⟨hT, hT'⟩ := contDiff_integral_zero (f := fun t => t * spanSide t) (by fun_prop)
  set T : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, t * spanSide t
  let k : ℝ × ℝ × ℝ → ℝ := fun x => A (spanAngle x.2.2, R (x.1, x.2.2)) +
    x.2.1 * (spanSide x.2.2 * spanSpread x.2.1) +
      π * η ^ 4 / 128 * (spanSide x.2.2 * spanCap η F x.1 - 2 * T x.2.2)
  have hk : ContDiff ℝ ∞ k := by fun_prop
  refine ⟨k, hk, fun u s t hu hs a b c hw => ?_⟩
  have hr : 0 ≤ spanRise η N s := div_nonneg (hN.nonneg _) (by positivity)
  obtain ⟨h1, h2⟩ := hB0 (u, t) hu (by linarith)
  rw [hR.form_eq h hη hη' hB h1 h2 hu (by linarith)]
  have h3 : fderiv ℝ k (u, s, t) (a, b, c) =
      fderiv ℝ A (spanAngle t, R (u, t)) (deriv spanAngle t * c, fderiv ℝ R (u, t) (a, c)) +
      (b * (spanSide t * spanSpread s) +
        s * fderiv ℝ (fun z : ℝ × ℝ => spanSide z.2 * spanSpread z.1) (s, t) (b, c)) +
      π * η ^ 4 / 128 * (2 / π * deriv spanAngle t * c * spanCap η F u +
        spanSide t * (deriv (spanCap η F) u * a) - 2 * (t * spanSide t * c)) := by
    have e1 := hasLineDerivAt_snd (p := (s, t)) (hasDerivAt_spanAngle t) (b, c)
    have e2 : HasDerivAt (fun ε : ℝ => R ((u, t) + ε • (a, c))) (fderiv ℝ R (u, t) (a, c)) 0 :=
      (hRs.differentiable (by simp) (u, t)).hasFDerivAt.hasLineDerivAt (a, c)
    have e3 := HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hA.differentiable (by simp) (spanAngle t, R (u, t))).hasFDerivAt (e1.prodMk e2) (by simp)
    have e4 : HasDerivAt (fun ε : ℝ => s + ε * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add s
    have hq : ContDiff ℝ ∞ fun z : ℝ × ℝ => spanSide z.2 * spanSpread z.1 := by fun_prop
    have e5 := (hq.differentiable (by simp) (s, t)).hasFDerivAt.hasLineDerivAt (b, c)
    have e6 := hasLineDerivAt_snd (p := (s, t)) (hasDerivAt_spanSide t) (b, c)
    have e7 := hasLineDerivAt_snd (p := (s, u)) (hcap.differentiable (by simp) u).hasDerivAt (b, a)
    have e8 := hasLineDerivAt_snd (p := (s, t)) (hT' t) (b, c)
    have e9 := (e3.add (e4.mul e5)).add
      (((e6.mul e7).sub (e8.const_mul 2)).const_mul (π * η ^ 4 / 128))
    refine ((hk.differentiable (by simp) (u, s, t)).hasFDerivAt.hasLineDerivAt (a, b, c)).unique
      (HasDerivAt.congr_deriv e9 ?_)
    simp
  have h4 : F (spanAngle t, R (u, t)) = η ^ 4 / 64 * spanCap η F u := by
    rw [hR.area, spanCap, mul_div_cancel₀ _ (by positivity)]
  rw [h3, h4]
  rw [(hN.hasDerivAt_spanRise η s).deriv] at hw
  have h5 : π * η ^ 4 / 128 * (2 * t * c) =
      π * η ^ 4 / 128 * (deriv (spanCap η F) u * a) + 2 * spanSpread s * b := by
    rw [hw]
    field_simp
  have h6 : π * η ^ 4 / 128 * (2 / π * deriv spanAngle t * c * spanCap η F u) =
      η ^ 4 / 64 * spanCap η F u * (deriv spanAngle t * c) := by
    field_simp
    ring
  linear_combination -h6 + spanSide t * h5

/-- **A handle exists.** -/
theorem exists_isHandle {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) : ∃ H, IsHandle η H := by
  obtain ⟨F, A, h⟩ := exists_isSpanPotential hη hη'
  obtain ⟨G, hG, hGF, hFG⟩ := h.exists_inverse hη
  obtain ⟨M, hR⟩ := h.exists_radius hη hG hGF hFG
  generalize (fun p : ℝ × ℝ => G (spanAngle p.2, F (0, η / 2 * (1 + p.1)))) = R at hR
  obtain ⟨B, hB, hB'⟩ := exists_spanBlock hR h hη hη'
  obtain ⟨N, hN⟩ := exists_isStepIntegral
  obtain ⟨k, hk, hk'⟩ := hR.exact h hη hη' hN hB fun p h1 h2 =>
    ⟨(hB' p h1 h2).1, (hB' p h1 h2).2.2.2⟩
  refine ⟨spanHandle η F R B N, { h.isCross hη hη' hN with
    contDiff_entry := ((Complex.ofRealCLM.contDiff.comp hR.contDiff).mul
      (contDiff_spanTurn.comp contDiff_snd)).neg
    contDiff_block := hB
    contDiff_side := contDiff_spanSide
    contDiff_spread := contDiff_spanSpread
    abs_side_le := fun t => ?_
    side_eq := fun t ht => ?_
    spread_mem := fun s => ?_
    exists_inner := ⟨1, one_pos, fun s hs => ?_⟩
    exists_outer := ⟨2, two_pos, fun s hs => ?_⟩
    sq_block := fun u hu t ht => ?_
    norm_le := fun u hu t ht => ?_
    entry_eq := fun u t ht => ?_
    exists_graph := hR.exists_graph h hη hη' hG hFG
    injOn := hR.injOn h hη hN B
    immersive := fun x hx w hw h1 h2 => hR.immersive h hη hη' hN B hx hw h1 h2
    exact := ⟨k, hk, fun x hx w hw => ?_⟩ }⟩
  · have h1 := spanAngle_mem t
    have h2 : 2 / π * spanAngle t = 2 * (spanAngle t / π) := by ring
    have h3 : spanAngle t / π ≤ 1 := (div_le_one pi_pos).2 h1.2
    have h4 : 0 ≤ spanAngle t / π := div_nonneg h1.1 pi_pos.le
    change |2 / π * spanAngle t - 1| ≤ 1
    rw [h2, abs_le]
    constructor <;> linarith
  · change 2 / π * spanAngle t - 1 = 1 ∧ 2 / π * spanAngle (-t) - 1 = -1
    rw [spanAngle_of_one_le ht, spanAngle_of_le (neg_le_neg ht), div_mul_cancel₀ _ pi_ne_zero]
    norm_num
  · change s * (s * smoothTransition (s ^ 2 - 1)) ∈ Icc 0 (s ^ 2)
    rw [← mul_assoc, ← sq]
    exact ⟨mul_nonneg (sq_nonneg s) (smoothTransition.nonneg _),
      mul_le_of_le_one_right (sq_nonneg s) (smoothTransition.le_one _)⟩
  · have h1 : s ^ 2 - 1 ≤ 0 := sub_nonpos.2 ((sq_le_one_iff_abs_le_one s).2 hs)
    change s * smoothTransition (s ^ 2 - 1) = 0 ∧ N (s ^ 2 - 1) / (π * η ^ 4 / 128) = 0
    rw [smoothTransition.zero_of_nonpos h1, hN.eq_zero _ h1, mul_zero, zero_div]
    exact ⟨rfl, rfl⟩
  · have h1 : 4 ≤ s ^ 2 := by
      rw [← sq_abs]
      nlinarith
    change s * smoothTransition (s ^ 2 - 1) = s ∧ 2 ≤ N (s ^ 2 - 1) / (π * η ^ 4 / 128)
    refine ⟨by rw [smoothTransition.one_of_one_le (by linarith), mul_one], ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have h2 : π * η ^ 4 ≤ 4 * 1 :=
      mul_le_mul pi_le_four (pow_le_one₀ hη.le hη') (by positivity) (by norm_num)
    linarith [hN.sub_one_le (s ^ 2 - 1)]
  · exact ⟨(hB' (u, t) hu ht).1, (hB' (u, t) hu ht).2.2.1⟩
  · refine ⟨?_, (hB' (u, t) hu ht).2.1⟩
    have h1 := hR.mem_Icc h hη hη' hu ht
    change ‖-(R (u, t) * spanTurn t : ℂ)‖ ≤ η
    rw [norm_neg, norm_mul, norm_spanTurn, mul_one, Complex.norm_of_nonneg h1.1]
    exact h1.2
  · have h1 : 1 ≤ |t| := ht.trans (le_abs_self t)
    change -(R (u, t) * spanTurn t : ℂ) = _ ∧ -(R (u, -t) * spanTurn (-t) : ℂ) = _
    rw [spanTurn_of_one_le ht, spanTurn_of_le (neg_le_neg ht), hR.eq_mul, hR.eq_mul,
      hR.eq_of_le u t h1, hR.eq_of_le u (-t) (by rwa [abs_neg])]
    push_cast
    constructor <;> ring
  · obtain ⟨u, s, t⟩ := x
    obtain ⟨a, b, c⟩ := w
    refine Eq.trans ?_ (hk' u s t hx.1 hx.2 a b c hw)
    congr 1
    dsimp only
    rw [Handle.fderiv_plane contDiff_spanSide contDiff_spanSpread]
    refine Eq.trans ?_ (im_planeForm s (spanSide t * spanSpread s) b _)
    simp [Handle.plane, spanHandle]

end SymplecticKhovanov
