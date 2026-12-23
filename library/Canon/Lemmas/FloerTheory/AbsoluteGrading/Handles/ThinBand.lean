/-
Bands thinned along their fibres to the space between core and wave.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCrossing
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# Thin bands

The space between the core and the wave `sin / 4` of a band is a pair of lunes.  The band may be
compressed along its fibres into any open set that holds the lunes, its core and its wave being
kept: each fibre is mapped increasingly into a small neighbourhood of the interval between `0` and
the height `w` of the wave by a map that fixes both.

## Main definitions

* `FloerTheory.AbsoluteGrading.compressFibre ε w`: the map of a fibre.

## Main results

* `FloerTheory.AbsoluteGrading.exists_thinBand`: the compressed band.
-/

open scoped Manifold ContDiff Real
open Set Function FloerAnalysis
open FloerAnalysis.Isotopy (IsBand wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- An increasing map of the line into the interval of radius `|w| / 2 + ε` about `w / 2` that
fixes `0` and `w`. -/
def compressFibre (ε w t : ℝ) : ℝ :=
  w / 2 + (2 * t - w) * (√(w ^ 2 + ε ^ 2) + ε) /
    (2 * (√(t ^ 2 + ε ^ 2) + √((t - w) ^ 2 + ε ^ 2)))

variable {ε : ℝ}

private theorem root_pos (hε : 0 < ε) (x : ℝ) : 0 < √(x ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

private theorem abs_le_root (x : ℝ) : |x| ≤ √(x ^ 2 + ε ^ 2) :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

private theorem root_le (hε : 0 < ε) (x : ℝ) : √(x ^ 2 + ε ^ 2) ≤ |x| + ε :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg x, sq_abs x]⟩

theorem compressFibre_zero (hε : 0 < ε) (w : ℝ) : compressFibre ε w 0 = 0 := by
  have h := root_pos hε w
  have hne : √(w ^ 2 + ε ^ 2) + ε ≠ 0 := by positivity
  rw [compressFibre, zero_sub w, neg_sq, show (0 : ℝ) ^ 2 + ε ^ 2 = ε ^ 2 by ring,
    Real.sqrt_sq hε.le]
  field_simp
  ring

theorem compressFibre_self (hε : 0 < ε) (w : ℝ) : compressFibre ε w w = w := by
  have h := root_pos hε w
  rw [compressFibre, sub_self, show (0 : ℝ) ^ 2 + ε ^ 2 = ε ^ 2 by ring, Real.sqrt_sq hε.le]
  field_simp
  ring

/-- The fibre goes near the interval between its two fixed points. -/
theorem abs_compressFibre_sub_le (hε : 0 < ε) (w t : ℝ) :
    |compressFibre ε w t - w / 2| ≤ |w| / 2 + ε := by
  set s := √(t ^ 2 + ε ^ 2) + √((t - w) ^ 2 + ε ^ 2)
  have hs : 0 < s := add_pos (root_pos hε _) (root_pos hε _)
  have h1 : |2 * t - w| ≤ s := by
    rw [show 2 * t - w = t + (t - w) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_le_root t) (abs_le_root (t - w)))
  have h2 := root_le hε w
  rw [compressFibre, add_sub_cancel_left, abs_div, abs_mul,
    abs_of_pos (show 0 < 2 * s by positivity),
    abs_of_nonneg (show 0 ≤ √(w ^ 2 + ε ^ 2) + ε by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ √(w ^ 2 + ε ^ 2) + ε by positivity),
    mul_le_mul_of_nonneg_left h2 hs.le]

theorem contDiff_compressFibre (hε : 0 < ε) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => compressFibre ε p.1 p.2 := by
  have hne : ∀ a : ℝ, a ^ 2 + ε ^ 2 ≠ 0 := fun a => by positivity
  unfold compressFibre
  refine ContDiff.add (by fun_prop) (ContDiff.div ?_ ?_ fun p =>
    mul_ne_zero two_ne_zero (add_pos (root_pos hε _) (root_pos hε _)).ne')
  · exact ContDiff.mul (by fun_prop) ((ContDiff.sqrt (f := fun p : ℝ × ℝ => p.1 ^ 2 + ε ^ 2)
      (by fun_prop) fun p => hne p.1).add contDiff_const)
  · exact contDiff_const.mul ((ContDiff.sqrt (f := fun p : ℝ × ℝ => p.2 ^ 2 + ε ^ 2)
      (by fun_prop) fun p => hne p.2).add
      (ContDiff.sqrt (f := fun p : ℝ × ℝ => (p.2 - p.1) ^ 2 + ε ^ 2)
        (by fun_prop) fun p => hne (p.2 - p.1)))

/-- The map of a fibre has positive derivative. -/
theorem deriv_compressFibre_pos (hε : 0 < ε) (w t : ℝ) : 0 < deriv (compressFibre ε w) t := by
  set u := √(t ^ 2 + ε ^ 2) with hu
  set v := √((t - w) ^ 2 + ε ^ 2) with hv
  have hu0 := root_pos hε t
  have hv0 := root_pos hε (t - w)
  rw [← hu] at hu0
  rw [← hv] at hv0
  have hd : ∀ x, HasDerivAt (fun x => √(x ^ 2 + ε ^ 2)) (x / √(x ^ 2 + ε ^ 2)) x := fun x => by
    convert ((hasDerivAt_pow 2 x).add_const (ε ^ 2)).sqrt (by positivity) using 1
    push_cast
    ring
  have hdu : HasDerivAt (fun x => √(x ^ 2 + ε ^ 2)) (t / u) t := hd t
  have hdv : HasDerivAt (fun x => √((x - w) ^ 2 + ε ^ 2)) ((t - w) / v) t :=
    (hd (t - w)).comp_sub_const t w
  set C := √(w ^ 2 + ε ^ 2) + ε
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have h : HasDerivAt (compressFibre ε w)
      ((2 * C * (2 * (u + v)) - (2 * t - w) * C * (2 * (t / u + (t - w) / v))) /
        (2 * (u + v)) ^ 2) t := by
    have h1 : HasDerivAt (fun x => (2 * x - w) * C) (2 * C) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).sub_const w).mul_const C
    have hne : 2 * (√(t ^ 2 + ε ^ 2) + √((t - w) ^ 2 + ε ^ 2)) ≠ 0 :=
      (mul_pos two_pos (add_pos hu0 hv0)).ne'
    exact ((h1.div ((hdu.add hdv).const_mul 2) hne).const_add (w / 2))
  rw [h.deriv]
  refine div_pos ?_ (by positivity)
  have hu2 : u ^ 2 = t ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = (t - w) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have huv : t * (t - w) ≤ u * v :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (abs_le_root (ε := ε) t) (abs_le_root (ε := ε) (t - w)) (abs_nonneg _)
        hu0.le)
  have key : 0 < 2 * (u + v) - (2 * t - w) * (t / u + (t - w) / v) := by
    have e : 2 * (u + v) - (2 * t - w) * (t / u + (t - w) / v) =
        ((u ^ 2 - t ^ 2) * v + (v ^ 2 - (t - w) ^ 2) * u + (u + v) * (u * v - t * (t - w))) /
          (u * v) := by
      field_simp
      ring
    rw [e, hu2, hv2]
    have h' := mul_nonneg (add_pos hu0 hv0).le (sub_nonneg.2 huv)
    refine div_pos ?_ (by positivity)
    simp only [add_sub_cancel_left]
    nlinarith [mul_pos (pow_pos hε 2) hu0, mul_pos (pow_pos hε 2) hv0]
  calc (0 : ℝ) < 2 * C * (2 * (u + v) - (2 * t - w) * (t / u + (t - w) / v)) :=
        mul_pos (mul_pos two_pos hC) key
    _ = _ := by ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G : ℝ × ℝ → S}

/-- **The thin band.**  A band is compressed along its fibres into every open set that holds the
space between its core and its wave, both being kept. -/
theorem exists_thinBand (hG : IsBand G) {W : Set S} (hW : IsOpen W)
    (hmem : ∀ p : ℝ × ℝ, p.2 ∈ uIcc 0 (wave (1 / 4, 0) p.1) → G p ∈ W) :
    ∃ G' : ℝ × ℝ → S, IsBand G' ∧ (∀ p, ∃ q, |q.2| < 1 ∧ G' p = G q) ∧ (∀ p, G' p ∈ W) ∧
      (∀ s, G' (s, 0) = G (s, 0)) ∧
      ∀ s, G' (s, wave (1 / 4, 0) s) = G (s, wave (1 / 4, 0) s) := by
  set w := wave ((1 / 4 : ℝ), (0 : ℝ))
  have hw : ContDiff ℝ ∞ w := Isotopy.contDiff_wave _
  have hw' : ∀ s, w s = 1 / 4 * Real.sin s := fun s => by simp [w, wave]
  have hwb : ∀ s, |w s| ≤ 1 / 4 := fun s => by
    rw [hw', abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
    nlinarith [Real.abs_sin_le_one s]
  have hwp : ∀ s, w (s + 2 * π) = w s := fun s => by rw [hw', hw', Real.sin_add_two_pi]
  set Z := (fun p : ℝ × ℝ => (p.1, p.2 * w p.1)) '' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1)
  have hZc : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_snd.mul (hw.continuous.comp continuous_fst)))
  have hZW : Z ⊆ G ⁻¹' W := by
    rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
    refine hmem _ ?_
    rcases le_total 0 (w s) with h | h
    · exact uIcc_of_le h ▸ ⟨mul_nonneg hr.1 h, mul_le_of_le_one_left h hr.2⟩
    · exact uIcc_of_ge h ▸
        ⟨le_mul_of_le_one_left h hr.2, mul_nonpos_of_nonneg_of_nonpos hr.1 h⟩
  obtain ⟨δ, hδ, hδW⟩ :=
    hZc.exists_cthickening_subset_open (hW.preimage hG.contMDiff.continuous) hZW
  set ε := min δ (1 / 4)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, compressFibre ε (w p.1) p.2)
  set g : ℝ × ℝ → ℝ := fun p => compressFibre ε (w p.1) p.2
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_compressFibre hε).comp ((hw.comp contDiff_fst).prodMk contDiff_snd)
  have hb : ∀ p, |(A p).2| < 1 := fun p => by
    show |compressFibre ε (w p.1) p.2| < 1
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_compressFibre_sub_le hε (w p.1) p.2)
    obtain ⟨h3, h4⟩ := abs_le.1 (hwb p.1)
    have := min_le_right δ (1 / 4 : ℝ)
    have := hwb p.1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hmono : ∀ v, StrictMono (compressFibre ε v) := fun v =>
    strictMono_of_deriv_pos (deriv_compressFibre_pos hε v)
  refine ⟨G ∘ A, hG.comp (contDiff_fst.prodMk hg) hb (fun u y => ?_) (fun p q h => ?_)
    (fun p => ?_), fun p => ⟨A p, hb p, rfl⟩, fun p => ?_,
    fun s => congrArg G (Prod.ext rfl (compressFibre_zero hε _)),
    fun s => congrArg G (Prod.ext rfl (compressFibre_self hε _))⟩
  · simp only [A, hwp, Prod.mk_add_mk, add_zero]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [A] at h1 h2
    exact Prod.ext h1 ((hmono _).injective (by rwa [← h1] at h2))
  · have hd : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)) p :=
      hasFDerivAt_fst.prodMk (hg.differentiable (by simp) p).hasFDerivAt
    have ht : fderiv ℝ g p (0, 1) = deriv (compressFibre ε (w p.1)) p.2 := by
      have hl : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact (((hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hl).deriv).symm
    rw [hd.fderiv]
    suffices hi : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)) from
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hv
    simp only [ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hv
    obtain ⟨rfl, hv⟩ := hv
    have e : ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_smul, smul_eq_mul, ht] at hv
    simp [(mul_eq_zero.1 hv).resolve_right (deriv_compressFibre_pos hε _ _).ne']
  · -- the value lies near the interval between core and wave
    obtain ⟨n, hn⟩ : ∃ n : ℤ, p.1 - n * (2 * π) ∈ Icc (0 : ℝ) (2 * π) :=
      ⟨toIcoDiv Real.two_pi_pos 0 p.1, Ico_subset_Icc_self (by
        simpa [zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 p.1)⟩
    set s := p.1 - n * (2 * π) with hs
    have hwn : w p.1 = w s := by
      rw [hs, (Periodic.sub_int_mul_eq (f := w) (fun x => hwp x) n)]
    have hGn : G (p.1, compressFibre ε (w p.1) p.2) = G (s, compressFibre ε (w s) p.2) := by
      rw [hwn]
      exact ((Periodic.sub_int_mul_eq (f := fun x => G (x, compressFibre ε (w s) p.2))
        (fun x => hG.periodic x _) n)).symm
    show G (A p) ∈ W
    rw [show A p = (p.1, compressFibre ε (w p.1) p.2) from rfl, hGn]
    refine hδW ?_
    set c := max (min 0 (w s)) (min (max 0 (w s)) (compressFibre ε (w s) p.2)) with hc
    have hcI : c ∈ uIcc 0 (w s) := ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩
    obtain ⟨r, hr, hrc⟩ : ∃ r ∈ Icc (0 : ℝ) 1, r * w s = c := by
      by_cases h : w s = 0
      · rw [h, uIcc_self] at hcI
        exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [zero_mul]; exact hcI.symm⟩
      · refine ⟨c / w s, ?_, div_mul_cancel₀ _ h⟩
        rcases lt_or_gt_of_ne h with h' | h'
        · rw [uIcc_of_ge h'.le] at hcI
          exact ⟨div_nonneg_of_nonpos hcI.2 h'.le, (div_le_one_of_neg h').2 hcI.1⟩
        · rw [uIcc_of_le h'.le] at hcI
          exact ⟨div_nonneg hcI.1 h'.le, (div_le_one h').2 hcI.2⟩
    refine Metric.mem_cthickening_of_dist_le _ (s, c) δ Z ⟨(s, r), ⟨hn, hr⟩, by simp [hrc]⟩ ?_
    rw [Prod.dist_eq, dist_self, max_le_iff, Real.dist_eq]
    refine ⟨hδ.le, le_trans ?_ (min_le_left δ (1 / 4))⟩
    have hb' := abs_compressFibre_sub_le hε (w s) p.2
    obtain ⟨h1, h2⟩ := abs_le.1 hb'
    rw [abs_le, hc]
    rcases le_total 0 (w s) with h | h
    · rw [abs_of_nonneg h] at h1 h2
      rw [min_eq_left h, max_eq_right h]
      constructor <;> rcases max_cases 0 (min (w s) (compressFibre ε (w s) p.2)) with hm | hm <;>
        rcases min_cases (w s) (compressFibre ε (w s) p.2) with hm' | hm' <;> linarith [hm.1, hm.2,
          hm'.1, hm'.2]
    · rw [abs_of_nonpos h] at h1 h2
      rw [min_eq_right h, max_eq_left h]
      constructor <;> rcases max_cases (w s) (min 0 (compressFibre ε (w s) p.2)) with hm | hm <;>
        rcases min_cases 0 (compressFibre ε (w s) p.2) with hm' | hm' <;> linarith [hm.1, hm.2,
          hm'.1, hm'.2]

end FloerTheory.AbsoluteGrading

end
