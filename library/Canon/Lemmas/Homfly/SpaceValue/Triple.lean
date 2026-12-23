/-
The crossing relation for the value of bands.
-/
import Canon.Lemmas.Homfly.PlaneValue.SkeinTriple
import Canon.Lemmas.Homfly.SpaceValue.SameBands
import Canon.Lemmas.Homfly.SpaceValue.SmoothingPicture
import Canon.Lemmas.Homfly.SpaceValue.Value
import Canon.Lemmas.Homfly.SpaceValue.Window
import Canon.Lemmas.Skein.FramedSkein.LinkingInvariance
import Canon.Lemmas.Skein.SameSideManifold

/-!
# The crossing relation for the value of bands

For a skein triple `(L₊, L₋, L₀)` of bands of three-space the values satisfy `L₊ - L₋ = z L₀`.
After a slide the ball is the standard cube and after exchanges of edges the crossings have their
normal form.  The smoothing with the given point set and directions is then replaced by one that
shows the standard picture.

## Main results

* `Homfly.SpaceValue.value_skein`: the relation.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open Knot.BallCurve (vec)
open scoped ContDiff Manifold Topology Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace SpaceValue

open Writhe (crossArcs crossNormal smoothArcs normalField verticalField)

variable {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z) {n m : ℕ}
  {bp bm : Fin n → ℝ × ℝ → R3} {bz : Fin m → ℝ × ℝ → R3} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- The crossing relation at the standard cube for crossings in normal form. -/
theorem value_skein_normal (hp : IsBandFamily 𝓘(ℝ, R3) bp) (hm : IsBandFamily 𝓘(ℝ, R3) bm)
    (hzf : IsBandFamily 𝓘(ℝ, R3) bz) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp i₁ (t₁ + c₁ * x, 1 * s) = overStrip (x, s) ∧
        bm i₁ (t₁ + c₁ * x, 1 * s) = oppositeUnderStrip (x, s))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp i₂ (t₂ + c₂ * y, -1 * s) = underStrip (y, s) ∧
        bm i₂ (t₂ + c₂ * y, -1 * s) = oppositeOverStrip (y, s))
    (hP : bandSet bp ∩ standardBall = crossingTangle ∩ standardBall)
    (hout : ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ standardBall → bm i (s, t) = bp i (s, t))
    (hzin : bandSet bz ∩ standardBall = zeroSmoothing ∩ standardBall)
    (hzout : bandSet bz \ standardBall = bandSet bp \ standardBall)
    (hrun : RunsAlong standardBall bz bp) :
    value v hz bp hp - value v hz bm hm = z * value v hz bz hzf := by
  have hover1 := fun x hx s hs => (hover x hx s hs).1
  have hunder1 := fun x hx s hs => (hunder x hx s hs).1
  obtain ⟨m', bc, hc, hcout, hcin, hcrun, hcore, hshow, hag, hag'⟩ :=
    exists_smoothing hp hc₁ hc₂ hover1 hunder1 hP
  have hcl : IsClosed standardBall := by
    simp only [standardBall, ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
  -- the given smoothing has the value of the chosen one
  have hset : bandSet bz = bandSet bc := by
    rw [← inter_union_sdiff (bandSet bz) standardBall, hzin, hzout, ← hcin, ← hcout,
      inter_union_sdiff]
  have hzc : value v hz bz hzf = value v hz bc hc := by
    obtain ⟨h1, h2⟩ := linkValue_eq_of_bandSet_eq hc hzf hset fun j => by
      obtain ⟨s₀, hs₀⟩ := hcore j
      obtain ⟨G, hG, hdeg, hall⟩ := exists_window_degree hcl hp hc hcout
        (fun i s t ht h => core_mem_of_mem hp hover1 hunder1 hP ht h) hcrun hs₀
      exact ⟨G, hG, hdeg, hall bz hzf hset hrun⟩
    exact value_congr v hz hzf hc h1 (h2 v hz)
  -- the crossings
  have hp' : Writhe.Shows (heightArcs 1) crossNormal (core bp) (normal bp) :=
    shows_crossing hp one_ne_zero hc₁ hc₂
      (fun x hx s hs => by rw [hover1 x hx s hs]; ext k; fin_cases k <;> simp [overStrip])
      (fun x hx s hs => by rw [hunder1 x hx s hs]; ext k; fin_cases k <;> simp [underStrip])
      fun i u h => exists_strip_of_mem hp hover1 hunder1 hP (by simp) h
  have hback : ∀ i u, core bm i u ∈ standardBall → core bp i u ∈ standardBall := fun i u h => by
    by_contra hb
    rw [core, hout i u 0 (by simp) hb] at h
    exact hb h
  have hm' : Writhe.Shows (heightArcs (-1)) crossNormal (core bm) (normal bm) :=
    shows_crossing hm (by norm_num) hc₁ hc₂
      (fun x hx s hs => by
        rw [(hover x hx s hs).2]; ext k; fin_cases k <;> simp [oppositeUnderStrip])
      (fun x hx s hs => by
        rw [(hunder x hx s hs).2]; ext k; fin_cases k <;> simp [oppositeOverStrip])
      fun i u h => exists_strip_of_mem hp hover1 hunder1 hP (by simp) (hback i u h)
  have hnormal : ∀ i u, core bp i u ∉ standardBall → core bm i u = core bp i u ∧
      deriv (core bm i) u = deriv (core bp i) u ∧ normal bm i u = normal bp i u := fun i u h => by
    have hev : ∀ᶠ q in 𝓝 ((u, 0) : ℝ × ℝ), bm i q = bp i (0 + 1 * q.1, 1 * q.2) := by
      filter_upwards [((hp.contDiff i).continuous.continuousAt (x := (u, 0))).eventually
          (hcl.isOpen_compl.mem_nhds (x := bp i (u, 0)) h),
        (continuous_snd.abs.continuousAt (x := (u, (0 : ℝ)))).eventually
          (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))] with q hq hq'
      simpa using hout i q.1 q.2 hq'.le hq
    obtain ⟨h1, h2, h3⟩ := data_of_eventuallyEq hp hm hev
    simp only [zero_add, one_mul, one_smul] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    show Writhe.unitNormal (deriv (core bm i) u)
      (Writhe.unitNormal (deriv (core bm i) u) (side bm i u)) = _
    rw [h2, h3]
    rfl
  have hpm : Writhe.Agree (core bp) (normal bp) (core bm) (normal bm) := fun i u h => by
    obtain ⟨h1, h2, h3⟩ := hnormal i u h
    exact ⟨i, u, h1.symm, ⟨1, one_pos, by rw [one_smul, h2]⟩, h3.symm⟩
  have hmp : Writhe.Agree (core bm) (normal bm) (core bp) (normal bp) := fun i u h => by
    have hb : core bp i u ∉ standardBall := by
      intro hb
      obtain ⟨r, x, hx, p, -, e, -⟩ := core_crossing_point hm hc₁ hc₂ (σ := -1)
        (fun x hx s hs => by
          rw [(hover x hx s hs).2]; ext k; fin_cases k <;> simp [oppositeUnderStrip])
        (fun x hx s hs => by
          rw [(hunder x hx s hs).2]; ext k; fin_cases k <;> simp [oppositeOverStrip])
        (exists_strip_of_mem hp hover1 hunder1 hP (by simp) hb)
      rw [e, heightArcs_neg_one] at h
      exact h (Knot.mirrorMap_mem_standardBall ((Writhe.crossArcs_mem_iff r x).2 hx))
    obtain ⟨h1, h2, h3⟩ := hnormal i u hb
    exact ⟨i, u, h1, ⟨1, one_pos, by rw [one_smul, h2]⟩, h3⟩
  rw [heightArcs_one] at hp'
  rw [heightArcs_neg_one] at hm'
  -- the writhes
  have hwc : Writhe.writhe (core bp) (side bp) - Writhe.writhe (core bc) (side bc) = 1 := by
    rw [← writhe_normal hp, ← writhe_normal hc]
    exact Writhe.writhe_sub_eq_one (isFramed_normal hp) (isFramed_normal hc) hp' hshow hag hag'
  have hwm : Writhe.writhe (core bp) (side bp) = Writhe.writhe (core bm) (side bm) + 2 := by
    have hT := totalLinkingIntegral_eq_add_of_crossing (bp := bp) (bm := bm)
      ⟨id, isOrientedBall_id, hp, hm, ⟨i₁, t₁, c₁, 1, hc₁, abs_one, fun t ht s hs =>
          hover t ht s hs⟩,
        ⟨i₂, t₂, c₂, -1, hc₂, by simp, fun t ht s hs => hunder t ht s hs⟩, by simpa using hP,
        by simpa using hout⟩
    rw [totalLinkingIntegral_eq_writhe hp, totalLinkingIntegral_eq_writhe hm] at hT
    have h1 : (4 * π) * (Writhe.writhe (core bp) (side bp) : ℝ) =
        (4 * π) * ((Writhe.writhe (core bm) (side bm) + 2 : ℤ) : ℝ) := by
      rw [hT]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ (by positivity) h1
  have hlink : (↑v⁻¹ : R) * linkValue v hz (isFramed_band hp).link -
      (v : R) * linkValue v hz (isFramed_band hm).link = z *
          linkValue v hz (isFramed_band hc).link :=
    linkValue_skein_standard v hz (isFramed_normal hp) (isFramed_normal hm) (isFramed_normal hc)
      hp' hm' hshow hpm hmp hag hag'
  rw [hzc, value, value, value,
    show Writhe.writhe (core bp) (side bp) = Writhe.writhe (core bc) (side bc) + 1 by omega,
    show Writhe.writhe (core bm) (side bm) = Writhe.writhe (core bc) (side bc) + -1 by omega,
    zpow_add, zpow_add, zpow_one, zpow_neg_one, inv_inv, Units.val_mul, Units.val_mul]
  linear_combination ((v⁻¹ ^ Writhe.writhe (core bc) (side bc) : Rˣ) : R) * hlink

/-- **The crossing relation for the value of bands.** -/
theorem value_skein (hp : IsBandFamily 𝓘(ℝ, R3) bp) (hm : IsBandFamily 𝓘(ℝ, R3) bm)
    (hzf : IsBandFamily 𝓘(ℝ, R3) bz)
    (h : IsFramedSkeinTriple (Manifold.Orientation.euclidean 3) bp bm bz) :
    value v hz bp hp - value v hz bm hm = z * value v hz bz hzf := by
  obtain ⟨φ, hφ, -, -, -, ⟨i, t, c, e, hc, he, hi⟩, ⟨j, t', c', e', hc', he', hj⟩, hP, hout,
    hzin, hzout, -, hrun⟩ := h
  obtain ⟨J, hJ, hJφ, -⟩ := exists_slide_chart hφ
  have hJball : J '' (φ '' standardBall) = standardBall := by
    rw [image_image]
    exact (image_congr hJφ).trans (image_id' _)
  have hinter : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → R3) {S : Set R3},
      bandSet b ∩ φ '' standardBall = φ '' (S ∩ standardBall) →
      bandSet (fun i p => J (b i p)) ∩ standardBall = S ∩ standardBall := fun b S hb => by
    rw [bandSet_comp J b, ← hJball, ← image_inter hJ.2.1, hb, hJball, image_image]
    exact (image_congr fun x hx => hJφ x hx.2).trans (image_id' _)
  have hPJ := hinter bp hP
  have hJmem : ∀ x, J x ∈ standardBall ↔ x ∈ φ '' standardBall := fun x =>
    ⟨fun h => by rw [← hJball] at h; exact hJ.2.1.mem_set_image.1 h,
      fun h => hJball ▸ mem_image_of_mem J h⟩
  set p' := fun i q => J (bp i q)
  set m' := fun i q => J (bm i q)
  set z' := fun i q => J (bz i q)
  have hp' : IsBandFamily 𝓘(ℝ, R3) p' := isBandFamily_slide hp hJ
  have hm' : IsBandFamily 𝓘(ℝ, R3) m' := isBandFamily_slide hm hJ
  have hz' : IsBandFamily 𝓘(ℝ, R3) z' := isBandFamily_slide hzf hJ
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      p' i (t + c * x, e * s) = overStrip (x, s) ∧
        m' i (t + c * x, e * s) = oppositeUnderStrip (x, s) := fun x hx s hs => by
    obtain ⟨h1, h2⟩ := hi x hx s hs
    exact ⟨by rw [← hJφ _ (overStrip_mem_standardBall ⟨hx, hs⟩), ← h1],
      by rw [← hJφ (oppositeUnderStrip (x, s)) (by
        intro k
        have := overStrip_mem_standardBall (p := (x, s)) ⟨hx, hs⟩ k
        fin_cases k <;> simpa [overStrip, oppositeUnderStrip] using this), ← h2]⟩
  have hunder : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      p' j (t' + c' * x, e' * s) = underStrip (x, s) ∧
        m' j (t' + c' * x, e' * s) = oppositeOverStrip (x, s) := fun x hx s hs => by
    obtain ⟨h1, h2⟩ := hj x hx s hs
    exact ⟨by rw [← hJφ _ (underStrip_mem_standardBall ⟨hx, hs⟩), ← h1],
      by rw [← hJφ (oppositeOverStrip (x, s)) (by
        intro k
        have := underStrip_mem_standardBall (p := (x, s)) ⟨hx, hs⟩ k
        fin_cases k <;> simpa [underStrip, oppositeOverStrip] using this), ← h2]⟩
  have hzinJ := hinter bz hzin
  have hzoutJ : bandSet z' \ standardBall = bandSet p' \ standardBall := by
    rw [bandSet_comp J bz, bandSet_comp J bp, ← hJball, ← image_sdiff hJ.2.1, hzout,
      ← image_sdiff hJ.2.1]
  have hij : i = j → e * e' = -1 := by
    rintro rfl
    exact mul_eq_neg_one_of_crossing_of_eq hp' (φ := id) contMDiff_id (injOn_id _)
      (mul_pos hc hc') he he' (fun x hx s hs => (hover x hx s hs).1)
      (fun x hx s hs => (hunder x hx s hs).1) (by simpa using hPJ) hz' (by simpa using hzinJ)
      (by simpa using hzoutJ.symm)
  classical
  set f : Fin n → ℝ := fun k => if k = i then e else if k = j then -e' else 1 with hf
  have hf1 : ∀ k, |f k| = 1 := fun k => by
    simp only [hf]
    split_ifs <;> simp [he, he']
  have hfi : f i = e := by simp [hf]
  have hfj : f j = -e' := by
    simp only [hf]
    split_ifs with h1
    · have := hij h1.symm
      rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> linarith
    · rfl
  have hfl : ∀ {b : Fin n → ℝ × ℝ → R3}, IsBandFamily 𝓘(ℝ, R3) b →
      IsBandFamily 𝓘(ℝ, R3) fun k (q : ℝ × ℝ) => b k (q.1, f k * q.2) := fun hb => by
    simpa using isBandFamily_flip hb (σ := fun _ => 1) (fun _ => abs_one) hf1
  rw [← value_slide v hz hp hJ, ← value_slide v hz hm hJ, ← value_slide v hz hzf hJ,
    ← value_reindex_flip v hz hp' (Equiv.refl _) hf1 (hfl hp'),
    ← value_reindex_flip v hz hm' (Equiv.refl _) hf1 (hfl hm')]
  have hset : bandSet (fun k (q : ℝ × ℝ) => p' k (q.1, f k * q.2)) = bandSet p' := by
    ext x
    constructor
    · rintro ⟨k, s, u, hu, rfl⟩
      exact ⟨k, s, f k * u, by rwa [abs_mul, hf1, one_mul], rfl⟩
    · rintro ⟨k, s, u, hu, rfl⟩
      exact ⟨k, s, f k * u, by rwa [abs_mul, hf1, one_mul],
        by simp [← mul_assoc, ← abs_mul_abs_self (f k), hf1]⟩
  refine value_skein_normal v hz _ _ hz' (i₁ := i) (i₂ := j) (t₁ := t) (t₂ := t') hc hc'
    (fun x hx s hs => ?_) (fun x hx s hs => ?_) (by rw [← hPJ]; exact congrArg (· ∩ _) hset)
    (fun k s u hu hb => ?_) hzinJ (by rw [hzoutJ]; exact congrArg (· \ _) hset.symm)
    fun k s hb => ?_
  · simp only [Equiv.refl_apply, one_mul, hfi]
    exact hover x hx s hs
  · simp only [Equiv.refl_apply, hfj, neg_mul, one_mul, mul_neg, neg_neg]
    exact hunder x hx s hs
  · have hu' : |f k * u| ≤ 1 := by rwa [abs_mul, hf1, one_mul]
    exact congrArg J (hout k s _ hu' fun h => hb ((hJmem _).2 h))
  · obtain ⟨l, ε, ρ, hε, hρ, hρe⟩ := hrun k s fun h => hb ((hJmem _).2 h)
    exact ⟨l, ε, ρ, hε, hρ, fun u hu => by
      simp only [Equiv.refl_apply, mul_zero]
      exact congrArg J (hρe u hu)⟩

end SpaceValue

end Homfly
