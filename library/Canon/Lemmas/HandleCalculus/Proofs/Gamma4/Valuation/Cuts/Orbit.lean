/-
A sheet with tangencies of one sign over a circle with an empty disc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Step
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Straighten

/-!
# Orbits through a sheet with tangencies of one sign

Where all horizontal tangencies of a sheet have one sign some field of vertical speed one crosses
it in one direction, so a step across the sheet can only rise along its orbits. If the sheet
stands on a circle whose disc, with nothing else in it, is on the low side, its orbits start in
that disc and the sheet meets the bottom in that circle only; and it cannot then be closed off
above by a lid with tangencies of the other sign.

## Main results

* `HandleCalculus.Gamma4.exists_field`
* `HandleCalculus.Gamma4.fst_mem_circle_of_rising`
* `HandleCalculus.Gamma4.false_of_rising_lid`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The plane outside the closed unit disc is connected. -/
theorem isPreconnected_outside_disc : IsPreconnected (closedBall (0 : ℂ) 1)ᶜ := by
  have h : (closedBall (0 : ℂ) 1)ᶜ =
      (fun q : ℝ × ℂ => q.1 • q.2) '' (Ioi (1 : ℝ) ×ˢ sphere 0 1) := by
    ext w
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    refine ⟨fun hw => ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hw, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    · show ‖w‖ • ‖w‖⁻¹ • w = w
      rw [smul_smul, mul_inv_cancel₀ (show ‖w‖ ≠ 0 by linarith), one_smul]
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      rw [mem_Ioi] at ht
      show 1 < ‖t • u‖
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ht
  rw [h]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num) 0 1)).image _ continuous_smul.continuousOn

/-- A field of vertical speed one crossing a compact part of a surface upwards, if all its
tangencies are positive. -/
theorem exists_field {v : ℂ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hcrit : ∀ p ∈ K, (∀ a : ℂ, fderiv ℝ v p (a, 0) = 0) → 0 < fderiv ℝ v p (0, 1)) :
    ∃ w : ℂ × ℝ → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ p ∈ K, 0 < fderiv ℝ v p (w p, 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  set gx : ℂ × ℝ → ℝ := fun p => fderiv ℝ v p ((1 : ℂ), 0)
  set gy : ℂ × ℝ → ℝ := fun p => fderiv ℝ v p (Complex.I, 0)
  set gz : ℂ × ℝ → ℝ := fun p => fderiv ℝ v p (0, 1)
  have hgx : ContDiff ℝ ∞ gx := hd.clm_apply contDiff_const
  have hgy : ContDiff ℝ ∞ gy := hd.clm_apply contDiff_const
  have hgz : ContDiff ℝ ∞ gz := hd.clm_apply contDiff_const
  have hlin : ∀ p (a : ℂ) (t : ℝ),
      fderiv ℝ v p (a, t) = a.re * gx p + a.im * gy p + t * gz p := fun p a t => by
    have e : ((a, t) : ℂ × ℝ) =
        a.re • ((1 : ℂ), (0 : ℝ)) + a.im • (Complex.I, (0 : ℝ)) + t • ((0 : ℂ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  obtain ⟨M, hM, hMK⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ K, 0 < M * (gx p ^ 2 + gy p ^ 2) + gz p := by
    set K' := K ∩ gz ⁻¹' Iic 0
    have hK' : IsCompact K' := hK.inter_right (isClosed_Iic.preimage hgz.continuous)
    have hpos : ∀ p ∈ K', 0 < gx p ^ 2 + gy p ^ 2 := fun p hp => by
      by_contra h
      have hx : gx p = 0 := by nlinarith [sq_nonneg (gy p)]
      have hy : gy p = 0 := by nlinarith [sq_nonneg (gx p)]
      exact (hcrit p hp.1 fun a => by simp [hlin, hx, hy]).not_ge hp.2
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, fun p hp => ?_⟩
      have : p ∉ K' := by simp [h]
      simp only [K', mem_inter_iff, hp, true_and, mem_preimage, mem_Iic, not_le] at this
      simpa using this
    obtain ⟨m, hm, hmin⟩ := hK'.exists_isMinOn h
      ((hgx.pow 2).add (hgy.pow 2)).continuous.continuousOn
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgz.continuous.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC m hm.1)
    refine ⟨(C + 1) / (gx m ^ 2 + gy m ^ 2), by have := hpos m hm; positivity, fun p hp => ?_⟩
    by_cases hp' : gz p ≤ 0
    · have h1 : gx m ^ 2 + gy m ^ 2 ≤ gx p ^ 2 + gy p ^ 2 := hmin ⟨hp, hp'⟩
      have h2 : C + 1 ≤ (C + 1) / (gx m ^ 2 + gy m ^ 2) * (gx p ^ 2 + gy p ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (hpos m hm)]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith [abs_le.1 (show |gz p| ≤ C from hC p hp)]
    · push Not at hp'
      have := hpos m hm
      have : 0 ≤ (C + 1) / (gx m ^ 2 + gy m ^ 2) * (gx p ^ 2 + gy p ^ 2) := by positivity
      linarith
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let χ : ContDiffBump (0 : ℂ × ℝ) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨fun p => (M * χ p * gx p : ℝ) + (M * χ p * gy p : ℝ) * Complex.I, ?_, ?_,
    fun p hp => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul χ.contDiff).mul hgx)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul χ.contDiff).mul hgy)).mul
        contDiff_const)
  · refine χ.hasCompactSupport.mono' fun p hp => subset_tsupport _ fun h => hp ?_
    simp [h]
  · have h1 : χ p = 1 := χ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ((hR p hp).trans (by linarith [le_max_left R 0])))
    rw [hlin]
    simp [h1]
    linarith [hMK p hp, show M * gx p * gx p + M * gy p * gy p = M * (gx p ^ 2 + gy p ^ 2) by ring]

variable {v : ℂ × ℝ → ℝ} {lo hi h : ℝ} {K U : Set (ℂ × ℝ)} {ψ : ℂ ≃ₘ[ℝ] ℂ}

/-- **A rising sheet over an empty disc.** A connected part of a zero set with positive tangencies
standing on a circle whose disc is negative and empty meets the heights of the collar in it
only. -/
theorem fst_mem_circle_of_rising (hv : ContDiff ℝ ∞ v) (hlh : lo < h) (hh : h ≤ hi)
    (hK : IsCompact K) (hKc : IsConnected K) (hKs : K ⊆ Prod.snd ⁻¹' Icc lo hi)
    (hv0 : ∀ p ∈ K, v p = 0) (hU : IsOpen U) (hKU : K ⊆ U)
    (hiso : ∀ p ∈ U, p.2 ∈ Icc lo hi → v p = 0 → p ∈ K)
    (hcrit : ∀ p ∈ K, (∀ a : ℂ, fderiv ℝ v p (a, 0) = 0) → 0 < fderiv ℝ v p (0, 1))
    (hcol : ∀ x ∈ ψ '' sphere 0 1, ∀ z ∈ Icc lo h, (x, z) ∈ K)
    (hbox : ∀ y ∈ closedBall (0 : ℂ) 1, ∀ z ∈ Icc lo h, (ψ y, z) ∈ K → ‖y‖ = 1)
    (hside : ∀ x₀ ∈ ψ '' sphere 0 1, ∀ᶠ x in 𝓝 x₀, v (x, lo) < 0 → x ∈ ψ '' ball 0 1)
    (hpre : ∀ᶠ s in 𝓝[>] lo, IsPreconnected (K ∩ Prod.snd ⁻¹' Ici s))
    (hband : ∀ x, (x, lo) ∈ K → ∃ z, lo < z ∧ z ≤ h ∧ (x, z) ∈ K) :
    ∀ p ∈ K, p.2 ≤ h → p.1 ∈ ψ '' sphere 0 1 := by
  obtain ⟨w, hw, hws, hwK⟩ := exists_field hv hK hcrit
  set O : Set (ℂ × ℝ) := {p | 0 < fderiv ℝ v p (w p, 1)}
  have hO : IsOpen O := isOpen_lt continuous_const
    ((hv.continuous_fderiv (by simp)).clm_apply (hw.continuous.prodMk continuous_const))
  obtain ⟨f, hf⟩ := exists_step hv.continuous (hlh.le.trans hh) hK hKc hKs hv0 hU hKU hiso hO hwK
  obtain ⟨Φ, hΦc, hΦ0, hΦa, hΦz, hΦd, -⟩ := Canon.Alexander.exists_diffeomorph_flow hw hws
  have hd : ∀ q t, Φ t q ∈ O → ∃ d > 0, HasDerivAt (v ∘ fun t => Φ t q) d t := fun q t ht =>
    ⟨_, ht, ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hΦd q t))⟩
  -- the start of the orbit through a point
  set start : ℂ × ℝ → ℂ × ℝ := fun p => Φ (lo - p.2) p
  have hstart : Continuous start :=
    hΦc.comp ((continuous_const.sub continuous_snd).prodMk continuous_id)
  have hseg : ∀ p : ℂ × ℝ, p.2 ≤ hi → ∀ t ∈ Icc 0 (p.2 - lo), (Φ t (start p)).2 ∈ Icc lo hi :=
    fun p hp t ht => by
      simp only [start, hΦz]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hend : ∀ p : ℂ × ℝ, Φ (p.2 - lo) (start p) = p := fun p => by
    simp only [start, ← hΦa, sub_add_sub_cancel, sub_self, hΦ0]
  have hlow : ∀ p ∈ K, lo < p.2 → f (start p) < 1 / 2 := fun p hp hlt => by
    have := hf.lt_half hwK hv0 (γ := fun t => Φ t (start p))
      (hΦc.comp (continuous_id.prodMk continuous_const)) (hseg p (hKs hp).2)
      (fun t _ => hd _ t) (t := p.2 - lo) ⟨sub_pos.2 hlt, le_rfl⟩ (by rwa [hend])
    simpa [hΦ0] using this
  have hstart2 : ∀ p, start p = ((start p).1, lo) := fun p =>
    Prod.ext rfl (by simp [start, hΦz])
  have hoff : ∀ p ∈ K, lo < p.2 → (start p).1 ∉ ψ '' sphere 0 1 := fun p hp hlt hm => by
    have := hf.eq_half _ (hcol _ hm lo (left_mem_Icc.2 hlh.le))
    rw [← hstart2] at this
    exact (hlow p hp hlt).ne this
  -- every orbit starts in the disc
  have hin : ∀ p ∈ K, lo < p.2 → (start p).1 ∈ ψ '' ball 0 1 := fun p hp hlt => by
    set x₀ := ψ 1
    have hx₀ : x₀ ∈ ψ '' sphere 0 1 := ⟨1, by simp, rfl⟩
    have hk₀ : (x₀, lo) ∈ K := hcol _ hx₀ lo (left_mem_Icc.2 hlh.le)
    have hs0 : start (x₀, lo) = (x₀, lo) := by simp [start, hΦ0]
    have hc : Continuous fun z : ℝ => start (x₀, z) :=
      hstart.comp (continuous_const.prodMk continuous_id)
    have hT : Tendsto (fun z : ℝ => start (x₀, z)) (𝓝[>] lo)
        (𝓝[Prod.snd ⁻¹' Icc lo hi] (x₀, lo)) := tendsto_nhdsWithin_iff.2
      ⟨hs0 ▸ (hc.tendsto lo).mono_left nhdsWithin_le_nhds, Eventually.of_forall fun z => by
        simp only [mem_preimage, start, hΦz]
        exact ⟨by linarith, by linarith [hh, hlh]⟩⟩
    have hT1 : Tendsto (fun z : ℝ => (start (x₀, z)).1) (𝓝[>] lo) (𝓝 x₀) :=
      (continuous_fst.tendsto' (x₀, lo) x₀ rfl).comp (hT.mono_right nhdsWithin_le_nhds)
    obtain ⟨z, ⟨⟨⟨hnear, hsd⟩, hzU⟩, hzpre⟩, hz1, hz2⟩ :=
      (((((hT.eventually (hf.near _ hk₀)).and (hT1.eventually (hside _ hx₀))).and
        ((hT.mono_right nhdsWithin_le_nhds).eventually (hU.mem_nhds (hKU hk₀)))).and hpre).and
        (Ioo_mem_nhdsGT (lt_min hlt hlh))).exists
    have hz1' : z ≤ p.2 := hz2.le.trans (min_le_left _ _)
    have hz1'' : z ≤ h := hz2.le.trans (min_le_right _ _)
    have hkz : (x₀, z) ∈ K := hcol _ hx₀ z ⟨hz1.le, hz1''⟩
    have hneg : v ((start (x₀, z)).1, lo) < 0 := by
      rw [← hstart2]
      have hl := hlow _ hkz hz1
      rcases lt_trichotomy (v (start (x₀, z))) 0 with h' | h' | h'
      · exact h'
      · exact absurd (hf.eq_half _ (hiso _ hzU (by simp [start, hΦz, hlh.le.trans hh]) h')) hl.ne
      · exact absurd (hnear.2 h') hl.not_gt
    have hX := (hzpre.image _ (continuous_fst.comp hstart).continuousOn)
    rcases Canon.Alexander.subset_disc_or_compl ψ hX (disjoint_left.2 fun y ⟨q, hq, e⟩ hy =>
      hoff q hq.1 (hz1.trans_le hq.2) (by rw [show (start q).1 = y from e]; exact hy)) with hs | hs
    · exact hs ⟨p, ⟨hp, hz1'⟩, rfl⟩
    · obtain ⟨a, ha, e⟩ := hs ⟨(x₀, z), ⟨hkz, le_refl z⟩, rfl⟩
      obtain ⟨b, hb, e'⟩ := hsd hneg
      exact absurd (ball_subset_closedBall (ψ.injective (e'.trans e.symm) ▸ hb)) ha
  have main : ∀ p ∈ K, lo < p.2 → p.2 ≤ h → p.1 ∈ ψ '' sphere 0 1 := fun p hp hlt hph => by
    by_cases hcd : p.1 ∈ ψ '' closedBall 0 1
    · obtain ⟨y, hy, e⟩ := hcd
      exact ⟨y, mem_sphere_zero_iff_norm.2
        (hbox y hy p.2 ⟨hlt.le, hph⟩ (by rw [e]; exact hp)), e⟩
    exfalso
    set g : ℝ → ℝ := fun t => ‖ψ.symm (Φ t (start p)).1‖
    have hgc : Continuous g := (ψ.symm.continuous.comp (continuous_fst.comp
      (hΦc.comp (continuous_id.prodMk continuous_const)))).norm
    have hg0 : g 0 < 1 := by
      obtain ⟨y, hy, e⟩ := hin p hp hlt
      simp only [g, hΦ0, ← e, ψ.symm_apply_apply]
      exact mem_ball_zero_iff.1 hy
    have hg1 : 1 < g (p.2 - lo) := by
      by_contra hle
      push Not at hle
      exact hcd ⟨ψ.symm p.1, mem_closedBall_zero_iff.2 (by simpa [g, hend] using hle),
        ψ.apply_symm_apply _⟩
    obtain ⟨t, ht, htg⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ p.2 - lo)
      hgc.continuousOn ⟨hg0.le, hg1.le⟩
    have htlt : t < p.2 - lo := ht.2.lt_of_ne fun e => hg1.ne' (e ▸ htg)
    have hm : Φ t (start p) ∈ K := by
      rw [show Φ t (start p) = ((Φ t (start p)).1, lo + t) from
        Prod.ext rfl (by simp [start, hΦz])]
      exact hcol _ ⟨_, mem_sphere_zero_iff_norm.2 htg, ψ.apply_symm_apply _⟩ _
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hf.half_lt hwK hv0 (γ := fun t => Φ t (start p))
      (hΦc.comp (continuous_id.prodMk continuous_const)) (hseg p (hKs hp).2)
      (fun t _ => hd _ t) (t := t) ⟨ht.1, htlt⟩ hm
    rw [hend, hf.eq_half p hp] at this
    exact lt_irrefl _ this
  rintro ⟨x, z⟩ hp hph
  rcases (hKs hp).1.lt_or_eq with hlt | heq
  · exact main _ hp hlt hph
  · obtain rfl : lo = z := heq
    obtain ⟨z', hz1, hz2, hz⟩ := hband x hp
    exact main (x, z') hz hz1 hz2

/-- **No lid over a rising sheet.** A sheet standing on a circle with a negative empty disc is
not closed off above by tangencies of the negative sign. -/
theorem false_of_rising_lid {z₀ : ℝ} (hv : ContDiff ℝ ∞ v) (hlh : lo < h) (hhz : h ≤ z₀)
    (hzh : z₀ ≤ hi) (hK : IsCompact K) (hKc : IsConnected K)
    (hKs : K ⊆ Prod.snd ⁻¹' Icc lo hi) (hv0 : ∀ p ∈ K, v p = 0) (hU : IsOpen U) (hKU : K ⊆ U)
    (hiso : ∀ p ∈ U, p.2 ∈ Icc lo hi → v p = 0 → p ∈ K)
    (hcrit : ∀ p ∈ K, p.2 ≤ z₀ →
      (∀ a : ℂ, fderiv ℝ v p (a, 0) = 0) → 0 < fderiv ℝ v p (0, 1))
    (hcrit' : ∀ p ∈ K, z₀ ≤ p.2 →
      (∀ a : ℂ, fderiv ℝ v p (a, 0) = 0) → fderiv ℝ v p (0, 1) < 0)
    (hK₀ : IsConnected (K ∩ Prod.snd ⁻¹' Iic z₀)) (hmid : (K ∩ Prod.snd ⁻¹' {z₀}).Nonempty)
    (htop : ∀ p ∈ K, p.2 ≠ hi)
    (hcol : ∀ x ∈ ψ '' sphere 0 1, ∀ z ∈ Icc lo h, (x, z) ∈ K)
    (hbox : ∀ y ∈ closedBall (0 : ℂ) 1, ∀ z ∈ Icc lo h, (ψ y, z) ∈ K → ‖y‖ = 1)
    (hside : ∀ x₀ ∈ ψ '' sphere 0 1, ∀ᶠ x in 𝓝 x₀, v (x, lo) < 0 → x ∈ ψ '' ball 0 1)
    (hpre : ∀ᶠ s in 𝓝[>] lo, IsPreconnected (K ∩ Prod.snd ⁻¹' Iic z₀ ∩ Prod.snd ⁻¹' Ici s))
    (hband : ∀ x, (x, lo) ∈ K → ∃ z, lo < z ∧ z ≤ h ∧ (x, z) ∈ K) : False := by
  set K₀ := K ∩ Prod.snd ⁻¹' Iic z₀
  have hlz : lo ≤ z₀ := hlh.le.trans hhz
  have hK₀c : IsCompact K₀ := hK.inter_right (isClosed_Iic.preimage continuous_snd)
  -- the bottom is the circle
  have hbot : ∀ p ∈ K, p.2 = lo → p.1 ∈ ψ '' sphere 0 1 := fun p hp hp2 => by
    refine fst_mem_circle_of_rising hv hlh hhz hK₀c hK₀ (fun q hq => ⟨(hKs hq.1).1, hq.2⟩)
      (fun q hq => hv0 q hq.1) hU (fun q hq => hKU hq.1)
      (fun q hqU hqz hq => ⟨hiso q hqU ⟨hqz.1, hqz.2.trans hzh⟩ hq, hqz.2⟩)
      (fun q hq => hcrit q hq.1 hq.2) (fun x hx z hz => ⟨hcol x hx z hz, hz.2.trans hhz⟩)
      (fun y hy z hz hyz => hbox y hy z hz hyz.1) hside hpre (fun x hx => ?_) p
      ⟨hp, hp2.trans_le hlz⟩ (hp2.trans_le hlh.le)
    obtain ⟨z, h1, h2, h3⟩ := hband x hx.1
    exact ⟨z, h1, h2, h3, h2.trans hhz⟩
  -- a field crossing downwards above
  obtain ⟨w, hw, hws, hwK⟩ := exists_field hv.neg
    (hK.inter_right (isClosed_Ici.preimage continuous_snd)) (K := K ∩ Prod.snd ⁻¹' Ici z₀)
    fun p hp hh' => by
      have e : fderiv ℝ (fun q => -v q) p = -fderiv ℝ v p := fderiv_fun_neg
      rw [e] at hh' ⊢
      exact neg_pos.2 (hcrit' p hp.1 hp.2 fun a => neg_eq_zero.1 (hh' a))
  set O : Set (ℂ × ℝ) := {p | 0 < fderiv ℝ (fun q => -v q) p (w p, 1)} ∪ {p | p.2 < z₀}
  have hO : IsOpen O := (isOpen_lt continuous_const ((hv.neg.continuous_fderiv (by simp)).clm_apply
    (hw.continuous.prodMk continuous_const))).union (isOpen_lt continuous_snd continuous_const)
  have hKO : K ⊆ O := fun p hp => (lt_or_ge p.2 z₀).elim Or.inr fun hz => Or.inl (hwK p ⟨hp, hz⟩)
  obtain ⟨f, hf⟩ := exists_step hv.continuous (hlz.trans hzh) hK hKc hKs hv0 hU hKU hiso hO hKO
  have hlohi : lo ≤ hi := hlz.trans hzh
  -- off the sheet the step is on one side
  have side : ∀ {S : Set (ℂ × ℝ)}, IsPreconnected S → S ⊆ Prod.snd ⁻¹' Icc lo hi → Disjoint S K →
      ∀ {a b : ℂ × ℝ}, a ∈ S → b ∈ S → 1 / 2 < f a → 1 / 2 < f b :=
    fun {S} hS hSs hd {a b} ha hb hfa => by
    by_contra hfb
    push Not at hfb
    obtain ⟨c, hc, hfc⟩ := hS.intermediate_value hb ha hf.continuous.continuousOn ⟨hfb, hfa.le⟩
    exact disjoint_left.1 hd hc (hf.mem_of_eq_half c (hSs hc) hfc)
  -- just outside the circle
  have hS1 : IsPreconnected ((fun x : ℂ => (x, lo)) '' (ψ '' (closedBall 0 1)ᶜ)) := by
    refine IsPreconnected.image ?_ _ (continuous_id.prodMk continuous_const).continuousOn
    exact isPreconnected_outside_disc.image _ ψ.continuous.continuousOn
  have hS1K : Disjoint ((fun x : ℂ => (x, lo)) '' (ψ '' (closedBall 0 1)ᶜ)) K := by
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hm
    obtain ⟨y', hy', e⟩ := hbot _ hm rfl
    exact hy (ψ.injective e ▸ sphere_subset_closedBall hy')
  have hout : ∀ y : ℂ, 1 < ‖y‖ → 1 / 2 < f (ψ y, lo) := by
    set x₀ := ψ 1
    have hx₀ : x₀ ∈ ψ '' sphere 0 1 := ⟨1, by simp, rfl⟩
    have hk₀ : (x₀, lo) ∈ K := hcol _ hx₀ lo (left_mem_Icc.2 hlh.le)
    have hc : Continuous fun t : ℝ => (ψ (t : ℂ), lo) :=
      ((ψ.continuous.comp Complex.continuous_ofReal).prodMk continuous_const)
    have hT : Tendsto (fun t : ℝ => (ψ (t : ℂ), lo)) (𝓝[>] 1)
        (𝓝[Prod.snd ⁻¹' Icc lo hi] (x₀, lo)) := tendsto_nhdsWithin_iff.2
      ⟨(hc.tendsto' 1 (x₀, lo) (by simp [x₀])).mono_left nhdsWithin_le_nhds,
        Eventually.of_forall fun t => ⟨le_rfl, hlohi⟩⟩
    obtain ⟨t, ⟨⟨hnear, hsd⟩, htU⟩, ht⟩ :=
      ((((hT.eventually (hf.near _ hk₀)).and (((continuous_fst.tendsto' (x₀, lo) x₀ rfl).comp
        (hT.mono_right nhdsWithin_le_nhds)).eventually (hside _ hx₀))).and
        ((hT.mono_right nhdsWithin_le_nhds).eventually (hU.mem_nhds (hKU hk₀)))).and
        self_mem_nhdsWithin).exists
    have htn : (1 : ℝ) < ‖(t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt ht))]
      exact ht
    have hpos : 0 < v (ψ (t : ℂ), lo) := by
      rcases lt_trichotomy (v (ψ (t : ℂ), lo)) 0 with h' | h' | h'
      · obtain ⟨b, hb, e⟩ := hsd h'
        rw [ψ.injective e, mem_ball_zero_iff] at hb
        linarith
      · obtain ⟨b, hb, e⟩ := hbot _ (hiso _ htU ⟨le_rfl, hlohi⟩ h') rfl
        rw [ψ.injective e, mem_sphere_zero_iff_norm] at hb
        linarith
      · exact h'
    refine fun y hy => side hS1 ?_ hS1K ⟨_, ⟨(t : ℂ), by simpa using htn, rfl⟩, rfl⟩
      ⟨_, ⟨y, by simpa using hy, rfl⟩, rfl⟩ (hnear.2 hpos)
    rintro _ ⟨x, -, rfl⟩
    exact ⟨le_rfl, hlohi⟩
  -- far away, hence at the top
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).union
    ((isCompact_closedBall (0 : ℂ) 1).image ψ.continuous) |>.isBounded.exists_norm_le
  set xR : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hxR : R < ‖xR‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  have htopR : 1 / 2 < f (xR, hi) := by
    refine side (S := {xR} ×ˢ Icc lo hi) (isPreconnected_singleton.prod isPreconnected_Icc)
      (fun q hq => hq.2) (disjoint_left.2 fun q hq hqK => hxR.not_ge ?_)
      (a := (xR, lo)) ⟨rfl, left_mem_Icc.2 hlohi⟩ ⟨rfl, right_mem_Icc.2 hlohi⟩ ?_
    · rw [← (hq.1 : q.1 = xR)]
      exact hR _ (Or.inl ⟨q, hqK, rfl⟩)
    · rw [← ψ.apply_symm_apply xR]
      refine hout _ (lt_of_not_ge fun hle => hxR.not_ge ?_)
      exact hR _ (Or.inr ⟨_, mem_closedBall_zero_iff.2 hle, ψ.apply_symm_apply xR⟩)
  have htop' : ∀ x : ℂ, 1 / 2 < f (x, hi) := fun x => by
    refine side (S := (univ : Set ℂ) ×ˢ {hi}) (isPreconnected_univ.prod isPreconnected_singleton)
      (fun q hq => ?_) (disjoint_left.2 fun q hq hqK => htop q hqK hq.2) (a := (xR, hi))
      ⟨mem_univ _, rfl⟩ ⟨mem_univ _, rfl⟩ htopR
    rw [mem_preimage, (hq.2 : q.2 = hi)]
    exact right_mem_Icc.2 hlohi
  -- a low point in the middle plane
  obtain ⟨⟨x, z⟩, hk, rfl⟩ := hmid
  obtain ⟨a, ha⟩ : ∃ a : ℂ, fderiv ℝ v (x, z) (a, 0) < 0 := by
    by_contra hh'
    push Not at hh'
    have hz : ∀ a : ℂ, fderiv ℝ v (x, z) (a, 0) = 0 := fun a => by
      have := hh' (-a)
      rw [show ((-a, 0) : ℂ × ℝ) = -(a, (0 : ℝ)) by simp, map_neg] at this
      linarith [hh' a]
    linarith [hcrit _ hk le_rfl hz, hcrit' _ hk le_rfl hz]
  have hder : HasDerivAt (fun s : ℝ => v (x + s • a, z)) (fderiv ℝ v (x, z) (a, 0)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((x + s • a, z) : ℂ × ℝ)) ((a, 0) : ℂ × ℝ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x).prodMk
        (hasDerivAt_const (0 : ℝ) z)
    exact ((hv.differentiable (by simp) (x, z)).hasFDerivAt).comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hT : Tendsto (fun s : ℝ => ((x + s • a, z) : ℂ × ℝ)) (𝓝[>] 0)
      (𝓝[Prod.snd ⁻¹' Icc lo hi] (x, z)) := tendsto_nhdsWithin_iff.2
    ⟨(((by fun_prop : Continuous fun s : ℝ => ((x + s • a, z) : ℂ × ℝ))).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds,
      Eventually.of_forall fun s => ((hKs hk :) : z ∈ Icc lo hi)⟩
  obtain ⟨s, ⟨hnear, hs⟩, hspos⟩ := (((hT.eventually (hf.near _ hk)).and
    (((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono 0 fun s (hs : 0 < s) => hs.ne')).eventually_lt_const ha)).and
      self_mem_nhdsWithin).exists
  have hslo : f (x + s • a, z) < 1 / 2 := by
    refine hnear.1 ?_
    by_contra hle
    push Not at hle
    have hs0 : v (x + (0 : ℝ) • a, z) = 0 := by simpa using hv0 _ hk
    simp only [slope_def_field, hs0, sub_zero] at hs
    rcases div_neg_iff.1 hs with hh' | hh'
    · have := hh'.2
      linarith [(hspos : (0 : ℝ) < s)]
    · linarith [hh'.1]
  -- its orbit falls from the top
  obtain ⟨Φ, hΦc, hΦ0, hΦa, hΦz, hΦd, -⟩ := Canon.Alexander.exists_diffeomorph_flow hw hws
  set q := Φ (hi - z) (x + s • a, z)
  have hq : q = (q.1, hi) := Prod.ext rfl (by simp [q, hΦz])
  have hfall := hf.mono (fun t => Φ (-t) q) 0 (hi - z)
    (hΦc.comp (continuous_neg.prodMk continuous_const))
    (fun t ht => by
      simp only [q, hΦz]
      exact ⟨by linarith [ht.2, (hKs hk).1], by linarith [ht.1]⟩)
    (fun t ht hm => ?_) (left_mem_Icc.2 (sub_nonneg.2 hzh)) (right_mem_Icc.2 (sub_nonneg.2 hzh))
    (sub_nonneg.2 hzh)
  · simp only [comp_apply, neg_zero, hΦ0, q, ← hΦa, neg_add_cancel, zero_add] at hfall
    have h3 : 1 / 2 < f q := hq ▸ htop' q.1
    linarith
  · rcases hm with hm | hm
    · refine ⟨_, hm, ?_⟩
      have h2 := ((hv.neg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (-t)
        (hΦd q (-t))).scomp t (hasDerivAt_neg t)
      have e : v ∘ (fun t => Φ (-t) q) = fun t => -(((fun r => -v r) ∘ fun t => Φ t q) (-t)) :=
        funext fun t => (neg_neg _).symm
      rw [e]
      simpa [comp_def] using h2.fun_neg
    · exfalso
      have hm' : (Φ (-t) q).2 < z := hm
      simp only [q, hΦz] at hm'
      linarith [ht.2]

end HandleCalculus.Gamma4

end
