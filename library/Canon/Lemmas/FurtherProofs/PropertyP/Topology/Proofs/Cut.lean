/-
A side is cut along a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutFactors

/-!
# The cut

A side that is ready to be cut along the sheet `Φ = 1` is cut: some map to the circle, `Φ` times a
large power of `-E` far from the side, turns outside the side that is left.

## Main result

* `FurtherProofs.PropertyP.IsReady.exists_turnsOutside_cut`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {X : N → EuclideanSpace ℝ (Fin 3)} {h : N → ℝ} {E : N → ℂ} {d : ℝ}
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {ψ Φ : N → ℂ} {Z : N → EuclideanSpace ℝ (Fin 3)}

/-- **The cut.**  A side that is ready to be cut along the sheet `Φ = 1` is cut for all small widths
`ε`: outside the side that is left a map to the circle turns, which far from the old side is `Φ`
times a large power of `-E`.  Before the old edge it turns along the field that turns `E`. -/
theorem IsReady.exists_turnsOutside_cut (R : IsReady h E ψ X Z d)
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ) (hΦ1 : ∀ x, ‖Φ x‖ = 1) (hΦψ : ∀ x, -d ≤ h x → Φ x = ψ x) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ > 0, ∀ m, 0 < m → m ≤ m₀ → ∃ K : ℕ, ∀ k ≥ K,
      TurnsOutside (cutSide h Φ ε)
        (fun x => sheetTurn h E Φ d m (ε / 4) x * edgePower h E d k x) ∧
      ∀ x, h x < 0 →
        0 < turnRate X (fun x => sheetTurn h E Φ d m (ε / 4) x * edgePower h E d k x) x := by
  have hd := R.pos
  have hh := R.isCompactSide.contMDiff
  have hE := R.contMDiff_map
  have hE1 := R.norm_map
  have hh' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := fun x => hh.mdifferentiableAt (by simp)
  have hE' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x := fun x => hE.mdifferentiableAt (by simp)
  have hΦ' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) Φ x := fun x => hΦ.mdifferentiableAt (by simp)
  have hnear : ∀ {x}, -d < h x → Φ =ᶠ[𝓝 x] ψ := fun hx =>
    (hh.continuous.continuousAt.eventually_const_lt hx).mono fun y hy => hΦψ y hy.le
  -- the rates of the sheet
  have hXΦ : ∀ x, -d < h x → h x ≤ d → turnRate X Φ x = 0 := fun x h1 h2 => by
    rw [turnRate_congr (hnear h1)]
    exact R.sheet_along x (abs_le.2 ⟨h1.le, h2⟩)
  have hZΦ : ∀ x, -d < h x → Φ x ≠ -1 → 0 < turnRate Z Φ x := fun x h1 h2 => by
    rw [turnRate_congr (hnear h1)]
    exact R.sheet_across x h1.le (by rwa [← hΦψ x h1.le])
  have hre : ∀ x, (Φ x).re * (Φ x).re + (Φ x).im * (Φ x).im = 1 := fun x => by
    rw [← normSq_apply, normSq_eq_norm_sq, hΦ1, one_pow]
  have hg : ∀ x, normSq (Φ x - 1) = 2 - 2 * (Φ x).re := fun x => normSq_sub_one (hΦ1 x)
  -- the constants
  obtain ⟨d₀, hd₀, hreg⟩ := exists_subset_of_le (f := fun x => |h x|) hh.continuous.abs
    (Manifold.isOpen_setOf_mfderiv_ne_zero hh) fun x hx =>
      R.isCompactSide.regular x (abs_nonpos_iff.1 hx)
  have hcΦ := hΦ.continuous
  have hcre : Continuous fun x => (Φ x).re := continuous_re.comp hcΦ
  have hcim : Continuous fun x => (Φ x).im := continuous_im.comp hcΦ
  have hcn : Continuous fun x => normSq (Φ x - 1) := by
    simp_rw [hg]
    fun_prop
  have hct := continuous_turnRate hΦ R.contMDiff_across
  have hcr := (contMDiff_rateAlong hh R.contMDiff_across).continuous
  have hcE := continuous_turnRate hE R.contMDiff_across
  have hcEre : Continuous fun x => (E x).re := continuous_re.comp hE.continuous
  have hcEim : Continuous fun x => (E x).im := continuous_im.comp hE.continuous
  have hch := hh.continuous
  have hop : IsOpen {x | 0 < h x * turnRate Z Φ x - (Φ x).im * rateAlong Z h x -
        normSq (Φ x - 1) * ((E x).re * turnRate Z E x) ∧
      0 < (1 + (Φ x).re) * (h x * turnRate Z Φ x) + (Φ x).im * rateAlong Z h x ∧
      0 < (1 + (Φ x).re) * h x + 2 * (Φ x).im * (E x).im} := by
    refine IsOpen.and (isOpen_lt continuous_const ?_) (IsOpen.and (isOpen_lt continuous_const ?_)
      (isOpen_lt continuous_const ?_)) <;> fun_prop
  obtain ⟨η, hη, hfilm⟩ := exists_subset_of_le (f := fun x => max (normSq (Φ x - 1)) (d - h x))
    (hcn.max (continuous_const.sub hch)) hop fun x hx => by
      obtain ⟨h1, h2⟩ := max_le_iff.1 hx
      have h3 : Φ x = 1 := sub_eq_zero.1 (normSq_eq_zero.1 (h1.antisymm (normSq_nonneg _)))
      have h4 : 0 < h x := by linarith
      have h6 : 0 < h x * turnRate Z Φ x :=
        mul_pos h4 (hZΦ x (by linarith) (by rw [h3]; norm_num))
      simp only [mem_ofPred_eq, h3, sub_self, map_zero, zero_mul, sub_zero, one_im, one_re,
        mul_zero, add_zero]
      exact ⟨h6, by linarith, by linarith⟩
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn hch.continuousOn
  obtain ⟨e₀, he₀, hE₀⟩ := (isClosed_le hch continuous_const :
    IsClosed {x | h x ≤ d}).isCompact.exists_forall_le' (a := 0)
    (continuous_turnRate hE R.contMDiff_along).continuousOn R.turn_along
  refine ⟨min (min d₀ d) (η * d), by positivity, fun ε hε hε₀ => ?_⟩
  have hε1 : ε ≤ d₀ := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ d := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ η * d := hε₀.trans (min_le_right _ _)
  have hδ : 0 < ε / 4 := by positivity
  have hg4 : ∀ x, normSq (Φ x - 1) ≤ 4 := fun x => by
    rw [hg]
    nlinarith [hre x, sq_nonneg ((Φ x).re + 1), mul_self_nonneg (Φ x).im]
  -- the film
  have hfilm' : ∀ x, d ≤ h x → cutSide h Φ ε x ≤ 0 → 0 < h x * turnRate Z Φ x -
      (Φ x).im * rateAlong Z h x - normSq (Φ x - 1) * ((E x).re * turnRate Z E x) ∧
      0 < (1 + (Φ x).re) * (h x * turnRate Z Φ x) + (Φ x).im * rateAlong Z h x ∧
      0 < (1 + (Φ x).re) * h x + 2 * (Φ x).im * (E x).im := fun x hx hx1 => by
    refine hfilm x (max_le ?_ (by linarith))
    have h1 : normSq (Φ x - 1) * h x ≤ ε := by rw [cutSide] at hx1; linarith
    have h2 : normSq (Φ x - 1) * d ≤ η * d :=
      ((mul_le_mul_of_nonneg_left hx (normSq_nonneg _)).trans h1).trans hε3
    exact le_of_mul_le_mul_right h2 hd
  -- on the edge
  have hedge : ∀ x, cutSide h Φ ε x = 0 → 0 < normSq (Φ x - 1) ∧ ε / 4 ≤ h x ∧ 0 < h x ∧
      raise (ε / 4) (h x) = h x ∧ (Φ x).im * deriv (raise (ε / 4)) (h x) = (Φ x).im := fun x h0 => by
    have h1 : normSq (Φ x - 1) * h x = ε := sub_eq_zero.1 h0
    have h2 : 0 < normSq (Φ x - 1) := (normSq_nonneg _).lt_of_ne fun h => by
      rw [← h, zero_mul] at h1
      exact hε.ne h1
    have h3 : ε / 4 ≤ h x := by nlinarith [hg4 x]
    refine ⟨h2, h3, by linarith, raise_of_le hδ h3, ?_⟩
    rcases h3.eq_or_lt with h4 | h4
    · have h5 : normSq (Φ x - 1) = 4 := by
        rw [← h4] at h1
        field_simp at h1
        linarith
      have h6 : (Φ x).im = 0 := by
        have h7 := hre x
        have h8 : (Φ x).re = -1 := by linarith [hg x]
        rw [h8] at h7
        exact mul_self_eq_zero.1 (by linarith)
      rw [h6, zero_mul]
    · rw [deriv_raise_of_lt hδ h4, mul_one]
  have hyne : ∀ x, 0 < normSq (Φ x - 1) → Φ x ≠ -1 → (Φ x).im ≠ 0 := fun x h1 h2 h3 => by
    have h4 := hre x
    rw [h3, mul_zero, add_zero] at h4
    rcases mul_self_eq_one_iff.1 h4 with h5 | h5
    · rw [hg, h5] at h1
      linarith
    · exact h2 (Complex.ext (by simpa using h5) (by simpa using h3))
  have hrate : ∀ x, ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) (cutSide h Φ ε) x =
      normSq (Φ x - 1) * rateAlong (fun _ => v) h x +
        2 * h x * (Φ x).im * turnRate (fun _ => v) Φ x := fun x v =>
    rateAlong_cutSide (hh' x) (hΦ' x) hΦ1
  -- a vector with the right signs
  have key : ∀ x, 0 ≤ h x → cutSide h Φ ε x ≤ 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      0 < raise (ε / 4) (h x) * turnRate (fun _ => v) Φ x -
        (Φ x).im * (deriv (raise (ε / 4)) (h x) * rateAlong (fun _ => v) h x) -
        normSq (Φ x - 1) * ((E x).re * turnRate (fun _ => v) E x) ∧
      (cutSide h Φ ε x = 0 → ∃ c > 0, rateAlong (fun _ => v) (cutSide h Φ ε) x =
        c * (h x * (Φ x).im + normSq (Φ x - 1) * (E x).im)) := fun x hx hx1 => by
    have hposr := raise_pos hδ (t := h x)
    have hEre := R.re_map x (by linarith)
    rcases le_or_gt (h x) d with hxd | hxd
    · have habs : |h x| ≤ d := abs_le.2 ⟨by linarith, hxd⟩
      have hX1 : rateAlong (fun _ => X x) h x = (E x).im := R.height_along x habs
      have hX2 : turnRate (fun _ => X x) Φ x = 0 := hXΦ x (by linarith) hxd
      have hX3 : 0 < turnRate (fun _ => X x) E x := R.turn_along x hxd
      have hX4 : 0 < -((E x).re * turnRate (fun _ => X x) E x) := by nlinarith
      by_cases hne : Φ x = -1
      · refine ⟨X x, ?_, fun h0 => ?_⟩
        · rw [hX2, hne]
          norm_num [normSq_apply]
          linarith
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hedge x h0
          refine ⟨1, one_pos, ?_⟩
          rw [hrate, hX1, hX2, hne]
          simp
      have hZ1 := R.edge_across x habs (by rwa [← hΦψ x (by linarith)])
      have hZ2 : rateAlong (fun _ => Z x) h x = 0 := hZ1.1
      have hZ3 : turnRate (fun _ => Z x) E x = 0 := hZ1.2
      have hZ4 : 0 < turnRate (fun _ => Z x) Φ x := hZΦ x (by linarith) hne
      have hZ5 : 0 < raise (ε / 4) (h x) * turnRate (fun _ => Z x) Φ x := mul_pos hposr hZ4
      by_cases h0 : cutSide h Φ ε x = 0
      swap
      · exact ⟨Z x, by rw [hZ2, hZ3]; linarith, fun h => absurd h h0⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hedge x h0
      have hy := hyne x h1 hne
      have hX5 : (Φ x).im * (E x).im ≤ 0 → 0 < raise (ε / 4) (h x) * turnRate (fun _ => X x) Φ x -
          (Φ x).im * (deriv (raise (ε / 4)) (h x) * rateAlong (fun _ => X x) h x) -
          normSq (Φ x - 1) * ((E x).re * turnRate (fun _ => X x) E x) := fun h => by
        rw [hX2, hX1, ← mul_assoc, h5]
        have := mul_pos h1 hX4
        linarith
      have hZ6 : 0 < raise (ε / 4) (h x) * turnRate (fun _ => Z x) Φ x -
          (Φ x).im * (deriv (raise (ε / 4)) (h x) * rateAlong (fun _ => Z x) h x) -
          normSq (Φ x - 1) * ((E x).re * turnRate (fun _ => Z x) E x) := by
        rw [hZ2, hZ3]
        linarith
      have hZ7 : rateAlong (fun _ => Z x) (cutSide h Φ ε) x =
          2 * h x * turnRate (fun _ => Z x) Φ x * (Φ x).im := by
        rw [hrate, hZ2]
        ring
      have hX7 : rateAlong (fun _ => X x) (cutSide h Φ ε) x = normSq (Φ x - 1) * (E x).im := by
        rw [hrate, hX1, hX2]
        ring
      have h6 : 0 < 2 * h x * turnRate (fun _ => Z x) Φ x := by positivity
      rcases lt_trichotomy (h x * (Φ x).im + normSq (Φ x - 1) * (E x).im) 0 with hq | hq | hq
      · rcases hy.lt_or_gt with h7 | h7
        · refine ⟨Z x, hZ6, fun _ => ⟨_, div_pos_of_neg_of_neg ?_ hq,
            (div_mul_cancel₀ _ hq.ne).symm⟩⟩
          rw [hZ7]
          exact mul_neg_of_pos_of_neg h6 h7
        · have h8 : (E x).im < 0 := by
            have := mul_pos h3 h7
            exact (pos_iff_neg_of_mul_neg (by linarith)).1 h1
          refine ⟨X x, hX5 (mul_nonpos_of_nonneg_of_nonpos h7.le h8.le), fun _ =>
            ⟨_, div_pos_of_neg_of_neg ?_ hq, (div_mul_cancel₀ _ hq.ne).symm⟩⟩
          rw [hX7]
          exact mul_neg_of_pos_of_neg h1 h8
      · have h7 : (Φ x).im * (E x).im ≤ 0 := by
          have h8 : h x * ((Φ x).im * (E x).im) = -(normSq (Φ x - 1) * ((E x).im * (E x).im)) := by
            linear_combination (E x).im * hq
          have h9 := mul_nonneg h1.le (mul_self_nonneg (E x).im)
          by_contra! h10
          have := mul_pos h3 h10
          linarith
        have hl : ∀ F : N → ℂ, turnRate (fun _ => (2 * turnRate (fun _ => Z x) Φ x) • X x +
            (1 : ℝ) • Z x) F x = 2 * turnRate (fun _ => Z x) Φ x * turnRate (fun _ => X x) F x +
            1 * turnRate (fun _ => Z x) F x := fun F => by
          simp only [turnRate, rateAlong_add_smul_const]
          ring
        refine ⟨(2 * turnRate (fun _ => Z x) Φ x) • X x + (1 : ℝ) • Z x, ?_, fun _ =>
          ⟨1, one_pos, ?_⟩⟩
        · rw [hl, hl, rateAlong_add_smul_const]
          have h8 := mul_pos (mul_pos two_pos hZ4) (hX5 h7)
          linarith
        · rw [rateAlong_add_smul_const, hZ7, hX7]
          linear_combination (2 * turnRate (fun _ => Z x) Φ x - 1) * hq
      · rcases hy.lt_or_gt with h7 | h7
        · have h8 : 0 < (E x).im := by
            have := mul_neg_of_pos_of_neg h3 h7
            exact (mul_pos_iff_of_pos_left h1).1 (by linarith)
          refine ⟨X x, hX5 (mul_nonpos_of_nonpos_of_nonneg h7.le h8.le), fun _ =>
            ⟨_, div_pos ?_ hq, (div_mul_cancel₀ _ hq.ne').symm⟩⟩
          rw [hX7]
          exact mul_pos h1 h8
        · refine ⟨Z x, hZ6, fun _ => ⟨_, div_pos ?_ hq, (div_mul_cancel₀ _ hq.ne').symm⟩⟩
          rw [hZ7]
          exact mul_pos h6 h7
    · obtain ⟨h1, h2, h3⟩ := hfilm' x hxd.le hx1
      have h4 : ε / 4 < h x := by linarith
      refine ⟨Z x, ?_, fun _ => ⟨2 * ((1 + (Φ x).re) * (h x * turnRate Z Φ x) +
        (Φ x).im * rateAlong Z h x) / ((1 + (Φ x).re) * h x + 2 * (Φ x).im * (E x).im),
        by positivity, ?_⟩⟩
      · rw [raise_of_le hδ h4.le, deriv_raise_of_lt hδ h4, one_mul]
        exact h1
      · have h5 : 1 + (Φ x).re ≠ 0 := fun h => by
          have h6 := hre x
          have h7 : (Φ x).re = -1 := by linarith
          rw [h7] at h6
          have h8 : (Φ x).im = 0 := mul_self_eq_zero.1 (by linarith)
          rw [h, h8] at h3
          simp at h3
        rw [hrate, hg]
        change (2 - 2 * (Φ x).re) * rateAlong Z h x + 2 * h x * (Φ x).im * turnRate Z Φ x = _
        refine mul_left_cancel₀ h5 ?_
        rw [div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff h3.ne']
        linear_combination (4 * ((1 + (Φ x).re) * (h x * turnRate Z Φ x) +
          (Φ x).im * rateAlong Z h x) * (E x).im - 2 * rateAlong Z h x *
          ((1 + (Φ x).re) * h x + 2 * (Φ x).im * (E x).im)) * hre x
  have hside : Chartwise.IsCompactSide (cutSide h Φ ε) := by
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutSide h Φ ε) := by
      have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (2 - 2 * q.1.re) * q.2 - ε :=
        ((contDiff_const.sub (contDiff_const.mul (reCLM.contDiff.comp contDiff_fst))).mul
          contDiff_snd).sub contDiff_const
      exact (h1.contMDiff.comp (hΦ.prodMk_space hh)).congr fun x => by
        rw [cutSide, hg]
        rfl
    refine ⟨hs, fun x hx h0 => ?_, (isClosed_le continuous_const hs.continuous).isCompact⟩
    have h1 : ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) (cutSide h Φ ε) x = 0 :=
      fun v => by
        rw [rateAlong, h0]
        rfl
    obtain ⟨h2, h3, h4, -, -⟩ := hedge x hx
    by_cases hne : Φ x = -1
    · have h5 : normSq (Φ x - 1) = 4 := by rw [hne]; norm_num [normSq_apply]
      have h6 : h x = ε / 4 := by
        have h7 : normSq (Φ x - 1) * h x = ε := sub_eq_zero.1 hx
        rw [h5] at h7
        linarith
      refine hreg x (by rw [abs_of_pos h4]; linarith) (ContinuousLinearMap.ext fun v => ?_)
      have h7 := (hrate x v).symm.trans (h1 v)
      rw [h5, hne, neg_im, one_im, neg_zero, mul_zero, zero_mul, add_zero] at h7
      exact (mul_eq_zero.1 h7).resolve_left (by norm_num)
    · have h5 := h1 (Z x)
      have h6 : 0 < (1 + (Φ x).re) * (h x * turnRate Z Φ x) + (Φ x).im * rateAlong Z h x := by
        rcases le_or_gt (h x) d with hxd | hxd
        · have h7 := R.edge_across x (abs_le.2 ⟨by linarith, hxd⟩) (by rwa [← hΦψ x (by linarith)])
          have h8 := mul_pos h4 (hZΦ x (by linarith) hne)
          have h9 : 0 < 1 + (Φ x).re := by
            have := hre x
            have := mul_self_pos.2 (hyne x h2 hne)
            nlinarith
          rw [h7.1, mul_zero, add_zero]
          exact mul_pos h9 h8
        · exact (hfilm' x hxd.le hx.le).2.1
      rw [hrate, hg] at h5
      change (2 - 2 * (Φ x).re) * rateAlong Z h x + 2 * h x * (Φ x).im * turnRate Z Φ x = 0 at h5
      refine (mul_ne_zero (mul_ne_zero two_ne_zero (hyne x h2 hne)) h6.ne') ?_
      linear_combination (1 + (Φ x).re) * h5 + 2 * rateAlong Z h x * hre x
  obtain ⟨H₀, hH₀, hH'⟩ : ∃ H₀ > 0, ∀ x, h x ≤ H₀ := ⟨max 1 H, by positivity, fun x =>
    (le_abs_self _).trans ((hH x trivial).trans (le_max_right _ _))⟩
  refine ⟨min 1 (ε / (H₀ * (5 + 2 * H₀ + H₀ ^ 2))), by positivity, fun m hm hm₀ => ?_⟩
  have hm1 : m ≤ 1 := hm₀.trans (min_le_left _ _)
  have hm2 : m * (5 + 2 * H₀ + H₀ ^ 2) * H₀ ≤ ε := by
    have h1 := hm₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set F := sheetTurn h E Φ d m (ε / 4)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F := contMDiff_sheetTurn hm hδ hh hE hΦ hΦ1
  have hF1 : ∀ x, ‖F x‖ = 1 := fun x => norm_cutMap (sheetTurn_pos hm hδ _) (hΦ1 x)
  have hF' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F x := fun x => hF.mdifferentiableAt (by simp)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_turnRate hF R.contMDiff_along).continuousOn
  refine ⟨⌈B / e₀⌉₊ + 1, fun k hk => ?_⟩
  set w := edgePower h E d k
  have hk0 : 0 < k := (Nat.succ_pos _).trans_le hk
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w := contMDiff_edgePower hd hh hE hE1 R.re_map
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => norm_edgePower hd (hE1 x)
  have hmul : ∀ (V : N → EuclideanSpace ℝ (Fin 3)) x, turnRate V (fun x => F x * w x) x =
      turnRate V F x + turnRate V w x := fun V x =>
    turnRate_mul (hF' x) (hw.mdifferentiableAt (by simp)) (hF1 x) (hw1 x)
  have hbefore : ∀ x, h x < 0 → 0 < turnRate X (fun x => F x * w x) x := fun x hx => by
    rw [hmul]
    rcases lt_or_ge (h x) (-(d / 8)) with h1 | h1
    · have h2 : turnRate X w x = k * turnRate X E x := by
        have h3 : w =ᶠ[𝓝 x] fun y => (-E y) ^ k :=
          (hch.continuousAt.eventually_lt_const h1).mono fun y hy => edgePower_of_le hy.le
        rw [turnRate_congr h3, turnRate_pow (E := fun y => -E y) (hE.neg.mdifferentiableAt (by simp))
          (by rw [norm_neg, hE1]), turnRate_neg]
      have h3 := (abs_le.1 (hB x trivial)).1
      have h4 : B < k * e₀ := by
        rw [← div_lt_iff₀ he₀]
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
      have h5 : e₀ ≤ turnRate X E x := hE₀ x (show h x ≤ d by linarith)
      have h6 : (k : ℝ) * e₀ ≤ k * turnRate X E x := mul_le_mul_of_nonneg_left h5 k.cast_nonneg
      rw [h2]
      linarith
    · have hre0 := R.re_map x (by linarith)
      have h2 := R.turn_along x (by linarith)
      have h3 := turnRate_edgePower_pos (k := k) hd (hh' x) (hE' x) hE1 hre0 hk0 hx h2
        (R.height_along x (abs_le.2 ⟨by linarith, by linarith⟩))
      refine add_pos_of_nonneg_of_pos ?_ h3
      rw [turnRate_sheetTurn hm hδ hd hh hE hE1 hΦ hΦ1 (by linarith), hXΦ x (by linarith)
        (by linarith), deriv_raise_of_nonpos hδ hx.le, mul_zero, zero_mul, mul_zero, sub_zero,
        zero_sub]
      have h4 : 0 ≤ normSq (Φ x - 1) * -((E x).re * turnRate X E x) :=
        mul_nonneg (normSq_nonneg _) (by nlinarith)
      exact mul_nonneg (div_nonneg (by linarith) (normSq_nonneg _)) (by linarith)
  -- on the side
  have hon : ∀ x, 0 ≤ h x → w x = 1 := fun x hx => edgePower_of_nonneg hd (hE1 x) hx
  have hroot : ∀ x, 0 < normSq (cutRoot (m * -(E x).im) (m / 2 * raise (ε / 4) (h x)) (Φ x)) :=
    fun x => normSq_cutRoot_pos (mul_pos (by linarith) (raise_pos hδ)) (hΦ1 x)
  refine ⟨⟨hside, ?_, fun x => by rw [norm_mul, hF1, hw1, one_mul], fun x hx => ?_,
    fun x hx => ?_⟩, hbefore⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1 * q.2 := contDiff_mul
    exact h1.contMDiff.comp (hF.prodMk_space hw)
  · have h1 : ε ≤ normSq (Φ x - 1) * h x := sub_nonneg.1 hx
    have h2 : 0 < h x := (mul_pos_iff_of_pos_left ((normSq_nonneg _).lt_of_ne fun h => by
      rw [← h, zero_mul] at h1
      exact hε.not_ge h1)).1 (hε.trans_le h1)
    have h3 : ε / 4 ≤ h x := by nlinarith [hg4 x]
    have h4 : ε ≤ normSq (Φ x - 1) * H₀ :=
      h1.trans (mul_le_mul_of_nonneg_left (hH' x) (normSq_nonneg _))
    rw [hon x h2.le, mul_one, show F x = _ from sheetTurn_eq hd (by linarith), re_cutMap (hΦ1 x)]
    refine div_neg_of_neg_of_pos ?_ (hroot x)
    rw [raise_of_le hδ h3]
    have hE2 : (E x).im * (E x).im ≤ 1 := by
      rw [← one_pow 2, ← hE1 x, ← normSq_eq_norm_sq, normSq_apply]
      linarith [mul_self_nonneg (E x).re]
    have h5 : (E x).im * (Φ x).im ≤ 1 := by
      nlinarith [hre x, mul_self_nonneg (Φ x).re, mul_self_nonneg ((E x).im - (Φ x).im)]
    have h6 : (E x).im * (E x).im * normSq (Φ x - 1) ≤ 4 := by
      nlinarith [hg4 x, normSq_nonneg (Φ x - 1)]
    have h7 : (Φ x).re ≤ 1 := by nlinarith [hre x, mul_self_nonneg (Φ x).im]
    have h8 : m * (5 + 2 * H₀ + H₀ ^ 2) ≤ normSq (Φ x - 1) :=
      le_of_mul_le_mul_right (hm2.trans h4) hH₀
    have h9 : h x * ((E x).im * (Φ x).im) ≤ H₀ :=
      (mul_le_of_le_one_right h2.le h5).trans (hH' x)
    have h10 : h x ^ 2 * (1 + (Φ x).re) ≤ 2 * H₀ ^ 2 := by
      have h11 : h x ^ 2 ≤ H₀ ^ 2 := pow_le_pow_left₀ h2.le (hH' x) 2
      nlinarith [sq_nonneg (h x)]
    have h11 : m ^ 2 * ((E x).im * (E x).im * normSq (Φ x - 1) + 2 * (h x * ((E x).im * (Φ x).im)) +
        h x ^ 2 * (1 + (Φ x).re) / 2) ≤ m ^ 2 * (4 + 2 * H₀ + H₀ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
    have h12 : m ^ 2 * (4 + 2 * H₀ + H₀ ^ 2) ≤ m * (4 + 2 * H₀ + H₀ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  · rcases lt_or_ge (h x) 0 with h0 | h0
    · exact ⟨X x, hbefore x h0, fun h1 => by
        have h2 : normSq (Φ x - 1) * h x = ε := sub_eq_zero.1 h1
        exact absurd (mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg _) h0.le)
          (by rw [h2]; exact hε.not_ge)⟩
    have hturn : ∀ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) (fun x => F x * w x) x =
        2 * m / normSq (cutRoot (m * -(E x).im) (m / 2 * raise (ε / 4) (h x)) (Φ x)) *
          (raise (ε / 4) (h x) * turnRate (fun _ => v) Φ x -
            (Φ x).im * (deriv (raise (ε / 4)) (h x) * rateAlong (fun _ => v) h x) -
            normSq (Φ x - 1) * ((E x).re * turnRate (fun _ => v) E x)) := fun v => by
      rw [hmul, turnRate_edgePower_of_nonneg hd (hh' x) (hE' x) hE1 (R.re_map x (by linarith)) h0,
        add_zero, turnRate_sheetTurn hm hδ hd hh hE hE1 hΦ hΦ1 (by linarith)]
    obtain ⟨v, hv, hv1⟩ := key x h0 hx
    have h1 : 0 < turnRate (fun _ => v) (fun x => F x * w x) x := by
      rw [hturn]
      exact mul_pos (div_pos (by linarith) (hroot x)) hv
    by_cases h2 : cutSide h Φ ε x = 0
    swap
    · exact ⟨v, h1, fun h3 => absurd h3 h2⟩
    obtain ⟨c, hc, hc1⟩ := hv1 h2
    obtain ⟨h3, h4, h5, h6, -⟩ := hedge x h2
    obtain ⟨v', hv', hv''⟩ := exists_rescaled (a := (F x * w x).im) h1
      (c := c * normSq (cutRoot (m * -(E x).im) (m / 2 * raise (ε / 4) (h x)) (Φ x)) / (2 * m))
      (div_pos (mul_pos hc (hroot x)) (by linarith)) (by
        have h7 := (hroot x).ne'
        rw [hc1, hon x h0, mul_one, show F x = _ from sheetTurn_eq hd (by linarith),
          im_cutMap (hΦ1 x)]
        generalize normSq (cutRoot _ _ _) = n at h7 ⊢
        rw [h6]
        field_simp
        ring)
    exact ⟨v', hv', fun _ => hv''⟩

end FurtherProofs.PropertyP
