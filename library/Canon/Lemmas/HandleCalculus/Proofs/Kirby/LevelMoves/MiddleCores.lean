/-
The middle cores of an exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleGerm

/-!
# The middle cores

In a manifold in which the circle of an exchange is surgered there are cores along chosen
components, the one which moves straight through the new core, of which the shifts to either
side are in space the arc links.

## Main results

* `HandleCalculus.exists_middleCores`
-/

noncomputable section

open Set Function Filter Metric Real
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold)
open Canon.Link (frameDet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {G : ℝ → ℂ → E3} {W W' : SpatialFramedLink}
  {E : Fin W.numComponents ≃ Fin W'.numComponents} {i a : Fin W.numComponents} {σ : ℝ}
  {hex : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ}
  {m : ℕ} {p : Fin m ↪ Fin W.numComponents} {i₀ : Fin m}
  {Z : ClosedOrientedManifold 3} {χ : E3 → Z.carrier} {U : Set E3} {T : ℝ × ℂ → Z.carrier}
  {e r₁ : ℝ}

/-- The point of the tube of the new core under the germ. -/
private def tubePoint (e : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (e * q.2.im, (middlePos q.1 : ℂ) + q.2.re * Complex.I)

private theorem contDiff_tubePoint (e : ℝ) : ContDiff ℝ ∞ (tubePoint e) :=
  (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)).prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_middlePos.comp contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const))

/-- What the new tube and the germ in space satisfy. -/
private structure IsMiddleData (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    (p : Fin m ↪ Fin W.numComponents) (i₀ : Fin m) (χ : E3 → Z.carrier) (U : Set E3)
    (T : ℝ × ℂ → Z.carrier) (e r₁ : ℝ) : Prop where
  apply_i₀ : p i₀ = i
  sign : e = 1 ∨ e = -1
  det : ∀ q ∈ polarDomain, e * frameDet (fderiv ℝ (polarTube G) q (0, Complex.I))
    (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0)) < 0
  local_diffeo : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x
  injOn : InjOn χ U
  tubes : Cerf.IsTubes fun _ : Fin 1 => T
  core : ∀ θ, T (θ, 0) ∉ χ '' U
  polar : ∀ (h : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ ≤ 3 / 5 →
    T (2 * π * h, z) = χ (polarTube G (h, (4 / π : ℝ) • (Complex.I * z)))
  radius : 0 < r₁ ∧ r₁ ≤ 1 / 10
  arc_mem : ∀ {f : ℝ → ℂ} (hf : IsArc f) (l : Fin m) (u : ℝ),
    (arcLink hex hf 1).curve (p l) u ∈ U
  mem : ∀ (l : Fin m) (t : ℝ) (n : ℤ) (v : ℂ), t ∈ Ioc (-π) π → (l = i₀ → 1 / 8 ≤ |t|) →
    ‖v‖ < 2 * r₁ → spaceGerm hex p e i₀ l (t + n * (2 * π), v) ∈ U

namespace IsMiddleData

variable (h : IsMiddleData hex p i₀ χ U T e r₁)
include h

/-- The two formulas agree off the middle within the window. -/
theorem polar_eq {t : ℝ} (n : ℤ) (ht : t ∈ Ioc (-π) π) (h3 : |t| ≤ 3 / 10) {v : ℂ}
    (hv : ‖v‖ < 2 * r₁) (h0 : t ≠ 0 ∨ v.re ≠ 0) :
    T (tubePoint e (t + n * (2 * π), v)) =
      χ (polarTube G (middleLine e (t + n * (2 * π), v))) := by
  have hz : (t : ℂ) + v.re * Complex.I ≠ 0 := fun e' => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e'
    simp at h1 h2
    rcases h0 with h0 | h0 <;> exact h0 (by assumption)
  have hn : ‖(t : ℂ) + v.re * Complex.I‖ ≤ 3 / 5 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    linarith [(Complex.abs_re_le_norm v), h.radius.2]
  have e1 := h.polar (e * v.im / (2 * π)) _ hz hn
  rw [mul_div_cancel₀ _ two_pi_pos.ne'] at e1
  simp only [tubePoint, middleLine, middlePos_eq n ht (h3.trans (by norm_num))]
  rw [e1]
  congr 3
  apply Complex.ext <;> simp

/-- Off the middle the germ is space followed by the chart. -/
theorem germ_off {l : Fin m} {t : ℝ} (n : ℤ) (ht : t ∈ Ioc (-π) π) (h0 : l = i₀ → t ≠ 0)
    (w : ℂ) : middleGerm hex p e i₀ χ T r₁ l (t + n * (2 * π), w) =
      χ (spaceGerm hex p e i₀ l (t + n * (2 * π), narrow r₁ w)) := by
  by_cases hl : l = i₀ ∧ innerWeight (t + n * (2 * π)) ≠ 0
  · have h4 := abs_lt_of_innerWeight n ht hl.2
    rw [middleGerm, if_pos hl, spaceGerm, if_pos hl.1,
      middleBlend_eq n hex e _ (by linarith) ht]
    exact h.polar_eq n ht (by linarith) (norm_narrow_lt h.radius.1 w) (.inl (h0 hl.1))
  · rw [middleGerm, if_neg hl]

/-- Near the middle the germ is in the new tube. -/
theorem germ_in {t : ℝ} (n : ℤ) (ht : t ∈ Ioc (-π) π) (h3 : |t| ≤ 3 / 10) (w : ℂ) :
    middleGerm hex p e i₀ χ T r₁ i₀ (t + n * (2 * π), w) =
      T (tubePoint e (t + n * (2 * π), narrow r₁ w)) := by
  by_cases hl : innerWeight (t + n * (2 * π)) ≠ 0
  · rw [middleGerm, if_pos ⟨rfl, hl⟩]
    rfl
  · have h0 : t ≠ 0 := fun e0 => hl (by
      rw [innerWeight_eq_one n ht (by rw [e0]; norm_num)]
      norm_num)
    rw [h.germ_off n ht (fun _ => h0), spaceGerm, if_pos rfl, middleBlend_eq n hex e _ h3 ht,
      h.polar_eq n ht h3 (norm_narrow_lt h.radius.1 w) (.inl h0)]

/-- The middle point. -/
theorem germ_zero (n : ℤ) (v : ℝ) (hv : |v| ≤ r₁) :
    middleGerm hex p e i₀ χ T r₁ i₀ ((0 : ℝ) + n * (2 * π), (v : ℂ)) =
      T (0, (v : ℂ) * Complex.I) := by
  have h0 : (0 : ℝ) ∈ Ioc (-π) π := ⟨neg_lt_zero.2 pi_pos, pi_pos.le⟩
  rw [h.germ_in n h0 (by norm_num), narrow_of_norm_le h.radius.1 (by simpa using hv), tubePoint,
    middlePos_eq n h0 (by norm_num)]
  simp

/-- The germs are smooth. -/
theorem contMDiff_germ (l : Fin m) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (middleGerm hex p e i₀ χ T r₁ l) := fun q => by
  obtain ⟨t, n, ht, hq⟩ := Cerf.exists_eq_add_int q.1
  have hΦ : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.1, narrow r₁ x.2) :=
    contDiff_fst.prodMk ((contDiff_narrow r₁).comp contDiff_snd)
  by_cases hm : l = i₀ ∧ |t| < 1 / 5
  · obtain ⟨rfl, h5⟩ := hm
    refine (((h.tubes.contMDiff 0).comp (Cerf.contMDiff_prod_of_contDiff
      ((contDiff_tubePoint e).comp hΦ))) q).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.sub continuous_const).continuousAt.preimage_mem_nhds
      (show Ioo (-(3 / 10)) (3 / 10 : ℝ) ∈ 𝓝 (q.1 - n * (2 * π)) from by
        rw [hq, add_sub_cancel_right]
        exact Ioo_mem_nhds (by linarith [(abs_lt.1 h5).1]) (by linarith [(abs_lt.1 h5).2]))]
      with x hx
    obtain ⟨hx1, hx2⟩ : x.1 - n * (2 * π) ∈ Ioo (-(3 / 10)) (3 / 10 : ℝ) := hx
    rw [show x = ((x.1 - n * (2 * π)) + n * (2 * π), x.2) from
        Prod.ext (sub_add_cancel _ _).symm rfl,
      h.germ_in n ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        (abs_le.2 ⟨hx1.le, hx2.le⟩)]
    rfl
  · have h8 : l = i₀ → 1 / 8 ≤ |t| := fun hl => by
      linarith [not_lt.1 fun h' => hm ⟨hl, h'⟩]
    have hs : l = i₀ → sin (q.1 / 2) ≠ 0 := fun hl => by
      rw [hq]
      exact sin_half_ne_zero n (abs_le.2 ⟨ht.1.le, ht.2⟩) fun e0 => by
        linarith [abs_eq_zero.2 e0 ▸ h8 hl]
    have hU : spaceGerm hex p e i₀ l (q.1, narrow r₁ q.2) ∈ U := by
      rw [hq]
      exact h.mem l t n _ ht h8 (norm_narrow_lt h.radius.1 _)
    set g := fun x : ℝ × ℂ => spaceGerm hex p e i₀ l (x.1, narrow r₁ x.2) with hg
    have hgs : ContDiffAt ℝ ∞ g q :=
      ContDiffAt.comp (f := fun x : ℝ × ℂ => (x.1, narrow r₁ x.2)) q
        (contDiffAt_spaceGerm hex p e l (q := (q.1, narrow r₁ q.2)) hs) hΦ.contDiffAt
    refine (chart_comp_spec hgs (h.local_diffeo _ hU) ?_).1
    have hev : ∀ᶠ x : ℝ × ℂ in 𝓝 q, l = i₀ → sin (x.1 / 2) ≠ 0 := by
      by_cases hl : l = i₀
      · exact (((Real.continuous_sin.comp (continuous_fst.div_const 2)).continuousAt
          (x := q)).eventually_ne (hs hl)).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h' => absurd h' hl
    filter_upwards [hev] with x hx
    obtain ⟨t', n', ht', hx'⟩ := Cerf.exists_eq_add_int x.1
    rw [show x = (t' + n' * (2 * π), x.2) from Prod.ext hx' rfl,
      h.germ_off n' ht' fun hl => ne_zero_of_sin_half (n := n') (hx' ▸ hx hl)]
    rfl

variable {D : ℝ → ℝ}

/-- Where the shift has ended the shifted germ is space followed by the chart. -/
theorem shift_far (hD : IsMiddleShift (r₁ / 2) D) (l : Fin m) {t : ℝ} (n : ℤ)
    (ht : t ∈ Ioc (-π) π) (h8 : l = i₀ → 1 / 8 ≤ |t|) :
    shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l =ᶠ[𝓝 (t + n * (2 * π), 0)]
      χ ∘ spaceGerm hex p e i₀ l := by
  have hw : ∀ᶠ x : ℝ × ℂ in 𝓝 (t + n * (2 * π), 0), ‖x.2‖ ≤ r₁ :=
    (continuous_snd.norm.tendsto' (t + n * (2 * π), (0 : ℂ)) 0 norm_zero).eventually
      (eventually_le_nhds h.radius.1)
  have hoff : ∀ᶠ x : ℝ × ℂ in 𝓝 (t + n * (2 * π), 0),
      l = i₀ → sin (x.1 / 2) ≠ 0 ∧ D x.1 = 0 := by
    by_cases hl : l = i₀
    · have hπ : |t| ≤ π := abs_le.2 ⟨ht.1.le, ht.2⟩
      have h9 := h8 hl
      filter_upwards [((continuous_fst.sub continuous_const).abs.continuousAt
        (x := (t + n * (2 * π), (0 : ℂ)))).preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (show |t + n * (2 * π) - n * (2 * π)| ∈ Ioo (1 / 10) (2 * π - 1 / 10) by
            rw [add_sub_cancel_right]; exact ⟨by linarith, by linarith [pi_gt_three]⟩))] with x hx _
      obtain ⟨h₁, h₂⟩ : 1 / 10 < |x.1 - n * (2 * π)| ∧
        |x.1 - n * (2 * π)| < 2 * π - 1 / 10 := hx
      set y := x.1 - n * (2 * π) with hy
      obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, y + k * (2 * π) ∈ Ioc (-π) π ∧
          1 / 10 ≤ |y + k * (2 * π)| := by
        obtain ⟨h₃, h₄⟩ := abs_lt.1 h₂
        rcases lt_abs.1 h₁ with hp | hp
        · rcases le_or_gt y π with h5 | h5
          · exact ⟨0, ⟨by push_cast; linarith [pi_pos], by push_cast; linarith⟩,
              le_abs.2 (.inl (by push_cast; linarith))⟩
          · exact ⟨-1, ⟨by push_cast; linarith, by push_cast; linarith [pi_pos]⟩,
              le_abs.2 (.inr (by push_cast; linarith))⟩
        · rcases le_or_gt y (-π) with h5 | h5
          · exact ⟨1, ⟨by push_cast; linarith [pi_pos], by push_cast; linarith⟩,
              le_abs.2 (.inl (by push_cast; linarith))⟩
          · exact ⟨0, ⟨by push_cast; linarith, by push_cast; linarith [pi_pos]⟩,
              le_abs.2 (.inr (by push_cast; linarith))⟩
      have hx' : x.1 = y + k * (2 * π) + ((n - k : ℤ) : ℝ) * (2 * π) := by
        push_cast
        rw [hy]
        ring
      refine ⟨?_, ?_⟩
      · rw [hx']
        exact sin_half_ne_zero _ (abs_le.2 ⟨hk.1.le, hk.2⟩) fun e0 => by
          rw [e0, abs_zero] at hk'
          norm_num at hk'
      · rw [hx', hD.eq_rep, hD.eq_zero _ hk hk']
    · exact Eventually.of_forall fun x h' => absurd h' hl
  filter_upwards [hw, hoff] with x hx hx'
  obtain ⟨t', n', ht', hx1⟩ := Cerf.exists_eq_add_int x.1
  have hsh : x.2 + ((if l = i₀ then D x.1 else 0 : ℝ) : ℂ) = x.2 := by
    split_ifs with hl
    · simp [(hx' hl).2]
    · simp
  rw [shiftGerm, hsh, comp_apply, show x = (t' + n' * (2 * π), x.2) from Prod.ext hx1 rfl,
    h.germ_off n' ht' fun hl => ne_zero_of_sin_half (n := n') (hx1 ▸ (hx' hl).1)]
  exact congrArg χ (congrArg _ (Prod.ext rfl (narrow_of_norm_le h.radius.1 hx)))

/-- Near the middle the shifted germ is in the new tube. -/
theorem shift_near (hD : IsMiddleShift (r₁ / 2) D) {t : ℝ} (n : ℤ) (h5 : |t| < 1 / 5) :
    ∀ᶠ x : ℝ × ℂ in 𝓝 (t + n * (2 * π), 0),
      |x.1 - n * (2 * π)| < 3 / 10 ∧ ‖x.2 + (D x.1 : ℂ)‖ < 2 * r₁ ∧
      shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D i₀ x =
        T (tubePoint e (x.1, x.2 + (D x.1 : ℂ))) := by
  have h1 : ∀ᶠ x : ℝ × ℂ in 𝓝 (t + n * (2 * π), 0), |x.1 - n * (2 * π)| < 3 / 10 :=
    ((continuous_fst.sub continuous_const).abs.tendsto' (t + n * (2 * π), (0 : ℂ)) |t|
      (by simp)).eventually (eventually_lt_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ × ℂ in 𝓝 (t + n * (2 * π), 0), ‖x.2‖ < r₁ / 2 :=
    (continuous_snd.norm.tendsto' (t + n * (2 * π), (0 : ℂ)) 0 norm_zero).eventually
      (eventually_lt_nhds (half_pos h.radius.1))
  filter_upwards [h1, h2] with x hx hx2
  have hn : ‖x.2 + (D x.1 : ℂ)‖ ≤ r₁ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hD.abs_le x.1]
  refine ⟨hx, by linarith [h.radius.1], ?_⟩
  rw [shiftGerm, if_pos rfl]
  obtain ⟨hx1, hx2'⟩ := abs_lt.1 hx
  nth_rw 1 [show x.1 = x.1 - n * (2 * π) + n * (2 * π) by ring]
  rw [h.germ_in n ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hx.le,
    narrow_of_norm_le h.radius.1 hn, sub_add_cancel]

/-- **Shifted off the new core the germs are in space the arc link.** -/
theorem band (hD : IsMiddleShift (r₁ / 2) D) (h0 : D 0 ≠ 0) (hp : IsArc (shiftArc D))
    (l : Fin m) (s : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) χ (⟨(arcLink hex hp 1).curve (p l) (loopTime i₀ l s),
        (arcLink hex hp 1).framing (p l) (loopTime i₀ l s)⟩ : TangentBundle (𝓡 3) E3) =
      ⟨shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l (s, 0),
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l)
          (s, 0) ((0 : ℝ), (1 : ℂ))⟩ := by
  obtain ⟨t, n, ht, rfl⟩ := Cerf.exists_eq_add_int s
  suffices hg : ∃ g : ℝ × ℂ → E3, ContDiffAt ℝ ∞ g (t + n * (2 * π), 0) ∧
      shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l =ᶠ[𝓝 (t + n * (2 * π), 0)] χ ∘ g ∧
      g (t + n * (2 * π), 0) = (arcLink hex hp 1).curve (p l) (loopTime i₀ l (t + n * (2 * π))) ∧
      fderiv ℝ g (t + n * (2 * π), 0) (0, 1) =
        (arcLink hex hp 1).framing (p l) (loopTime i₀ l (t + n * (2 * π))) by
    obtain ⟨g, hg, he, hv, hd⟩ := hg
    have hx : g (t + n * (2 * π), 0) ∈ U := hv.symm ▸ h.arc_mem hp l _
    refine Eq.trans ?_ ((chart_comp_spec hg (h.local_diffeo _ hx) he).2.1 (0, 1)).symm
    rw [hv, hd]
  by_cases hm : l = i₀ ∧ |t| < 1 / 5
  · obtain ⟨rfl, h5⟩ := hm
    set s := t + n * (2 * π)
    set Φ : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, x.2 + (D x.1 : ℂ))
    have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk
      (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp (hD.contDiff.comp contDiff_fst)))
    have hv : middleLine e (Φ (s, 0)) = (0, ⟨-(4 / π) * D t, 4 / π * t⟩) := by
      simp only [middleLine, Φ, s, middlePos_eq n ht (h5.le.trans (by norm_num)), hD.eq_rep]
      refine Prod.ext (by simp) ?_
      apply Complex.ext <;> simp
    have hne : ((4 / π : ℝ) • (⟨-D t, t⟩ : ℂ)) ≠ 0 := smul_ne_zero (div_pos four_pos pi_pos).ne'
      fun e' => h0 (by
        obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e'
        simp at h1 h2
        rwa [h2] at h1)
    have hv' : (middleLine e (Φ (s, 0))).2 ≠ 0 := by
      rw [hv]
      convert hne using 1
      apply Complex.ext <;> simp
    have hpt := contDiffAt_polarTube hex.isFrameMap.contDiff hex.isFrameMap.periodic
      (q := middleLine e (Φ (s, 0))) hv'
    obtain ⟨hc, hf⟩ := arcLink_shiftArc_near hex hD hp n ht (h5.le.trans (by norm_num))
    rw [h.apply_i₀, loopTime, if_pos rfl]
    have hg : ContDiffAt ℝ ∞ (polarTube G ∘ middleLine e ∘ Φ) (s, 0) :=
      ContDiffAt.comp (f := middleLine e ∘ Φ) (s, (0 : ℂ)) hpt
        ((contDiff_middleLine e).comp hΦ).contDiffAt
    refine ⟨polarTube G ∘ middleLine e ∘ Φ, hg, ?_, ?_, ?_⟩
    · filter_upwards [h.shift_near hD n h5,
        (((contDiff_middleLine e).comp hΦ).continuous.snd.continuousAt
          (x := (s, (0 : ℂ)))).eventually_ne hv'] with x ⟨hx1, hx2, hx3⟩ hx4
      obtain ⟨hx5, hx6⟩ := abs_lt.1 hx1
      have hti : x.1 - n * (2 * π) ∈ Ioc (-π) π :=
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
      have hne' : x.1 - n * (2 * π) ≠ 0 ∨ (x.2 + (D x.1 : ℂ)).re ≠ 0 := by
        by_contra hc'
        simp only [not_or, not_not] at hc'
        refine hx4 ?_
        show (middleLine e (x.1, x.2 + (D x.1 : ℂ))).2 = 0
        rw [middleLine, show x.1 = x.1 - n * (2 * π) + n * (2 * π) by ring,
          middlePos_eq n hti (by linarith), sub_add_cancel, hc'.1, hc'.2]
        apply Complex.ext <;> simp
      have := h.polar_eq n hti hx1.le hx2 hne'
      rw [sub_add_cancel] at this
      rw [hx3, this]
      rfl
    · rw [comp_apply, comp_apply, hv, hc]
    · rw [hf, ← hv]
      have hl : HasDerivAt (fun x : ℝ => middleLine e (Φ (s, (x : ℂ))))
          ((0 : ℝ), ((-(4 / π) : ℝ) : ℂ)) 0 := by
        have e' : (fun x : ℝ => middleLine e (Φ (s, (x : ℂ)))) = fun x : ℝ =>
            middleLine e (Φ (s, 0)) + x • (((0 : ℝ), ((-(4 / π) : ℝ) : ℂ)) : ℝ × ℂ) := by
          funext x
          simp only [middleLine, Φ]
          refine Prod.ext (by simp) ?_
          apply Complex.ext <;> simp; ring
        rw [e']
        exact ((((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _))
      have h1 : HasDerivAt ((polarTube G ∘ middleLine e ∘ Φ) ∘ fun x : ℝ => (s, (x : ℂ)))
          (fderiv ℝ (polarTube G ∘ middleLine e ∘ Φ) (s, 0) (0, 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hg.differentiableAt (by simp)).hasFDerivAt
          ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
      have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (f := fun x : ℝ => middleLine e (Φ (s, (x : ℂ))))
        (hpt.differentiableAt (by simp)).hasFDerivAt hl (by simp)
      exact h1.unique h2
  · have h8 : l = i₀ → 1 / 8 ≤ |t| := fun hl => by
      linarith [not_lt.1 fun h' => hm ⟨hl, h'⟩]
    obtain ⟨hc, hf⟩ := arcLink_shiftArc_far hex p h.apply_i₀ hD hp l n ht h8
    obtain ⟨hv, -, hd⟩ := spaceGerm_spec hex p h.det h.apply_i₀ l n ht h8
    refine ⟨spaceGerm hex p e i₀ l, contDiffAt_spaceGerm hex p e l fun hl =>
      sin_half_ne_zero n (abs_le.2 ⟨ht.1.le, ht.2⟩) fun e0 => ?_, h.shift_far hD l n ht h8,
      hv.trans hc.symm, hd.trans hf.symm⟩
    linarith [abs_eq_zero.2 e0 ▸ h8 hl]

/-- Off the middle the shifted cores are in space and only a period separates them. -/
theorem shift_eq_imp (hD : IsMiddleShift (r₁ / 2) D) {l l' : Fin m} {t t' : ℝ} {n n' : ℤ}
    (ht : t ∈ Ioc (-π) π) (ht' : t' ∈ Ioc (-π) π) (h0 : D 0 ≠ 0 ∨ (l = i₀ → t ≠ 0))
    (h0' : D 0 ≠ 0 ∨ (l' = i₀ → t' ≠ 0)) :
    shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l (t + n * (2 * π), 0) ∈ χ '' U ∧
    (shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l (t + n * (2 * π), 0) =
      shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l' (t' + n' * (2 * π), 0) →
      l = l' ∧ ∃ k : ℤ, t + n * (2 * π) - (t' + n' * (2 * π)) = k * (2 * π)) := by
  obtain ⟨D', hD', hD0, hag, hag'⟩ : ∃ D', IsMiddleShift (r₁ / 2) D' ∧ D' 0 ≠ 0 ∧
      (l = i₀ → D' t = D t) ∧ (l' = i₀ → D' t' = D t') := by
    by_cases hz : D 0 = 0
    · set c : ℝ → ℝ := fun x => if x = 0 then 1 else |x|
      have hc : ∀ x, 0 < c x := fun x => by
        simp only [c]
        split_ifs with hx
        · exact one_pos
        · exact abs_pos.2 hx
      obtain ⟨D', h1, h2, h3⟩ := hD.exists_of_ne (half_pos h.radius.1)
        (lt_min (hc t) (hc t'))
      refine ⟨D', h1, h2, fun hl => h3 t ht ?_, fun hl => h3 t' ht' ?_⟩
      · refine (min_le_left _ _).trans_eq (if_neg ?_)
        exact h0.resolve_left (not_not.2 hz) hl
      · refine (min_le_right _ _).trans_eq (if_neg ?_)
        exact h0'.resolve_left (not_not.2 hz) hl
    · exact ⟨D, hD, hz, fun _ => rfl, fun _ => rfl⟩
  have hp := isArc_shiftArc hD' (by linarith [h.radius.1, h.radius.2]) hD0
  have key : ∀ (l : Fin m) (t : ℝ) (n : ℤ), t ∈ Ioc (-π) π → (l = i₀ → D' t = D t) →
      shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l (t + n * (2 * π), 0) =
        χ ((arcLink hex hp 1).curve (p l) (loopTime i₀ l (t + n * (2 * π)))) :=
    fun l t n _ hl => by
      have h1 := congrArg Bundle.TotalSpace.proj (h.band hD' hD0 hp l (t + n * (2 * π)))
      refine Eq.trans ?_ (h1.symm : _ = χ _)
      simp only [shiftGerm]
      split_ifs with hl'
      · rw [hD.eq_rep, hD'.eq_rep, hl hl']
      · rfl
  rw [key l t n ht hag, key l' t' n' ht' hag']
  refine ⟨⟨_, h.arc_mem hp l _, rfl⟩, fun e' => ?_⟩
  obtain ⟨hl, k, hk⟩ := arcCurve_eq_imp hex hp (h.injOn (h.arc_mem hp l _) (h.arc_mem hp l' _) e')
  obtain rfl := p.injective hl
  refine ⟨rfl, -k, ?_⟩
  simp only [loopTime, middleTime] at hk
  split_ifs at hk <;> field_simp at hk <;> push_cast <;> linarith

/-- Only the middle meets the new core. -/
theorem germ_only (l : Fin m) (s θ : ℝ) (e' : middleGerm hex p e i₀ χ T r₁ l (s, 0) = T (θ, 0)) :
    l = i₀ ∧ ∃ n : ℤ, s = n * (2 * π) := by
  obtain ⟨t, n, ht, rfl⟩ := Cerf.exists_eq_add_int s
  by_cases hmid : l = i₀ ∧ t = 0
  · exact ⟨hmid.1, n, by rw [hmid.2, zero_add]⟩
  have hD : IsMiddleShift (r₁ / 2) fun _ => 0 := ⟨contDiff_const, fun _ => rfl,
    fun _ => abs_zero.trans_le (half_pos h.radius.1).le, fun _ _ _ => rfl⟩
  have h' := (h.shift_eq_imp hD (l' := l) (n := n) (n' := n) ht ht
    (.inr fun hl ht0 => hmid ⟨hl, ht0⟩) (.inr fun hl ht0 => hmid ⟨hl, ht0⟩)).1
  simp only [shiftGerm, ite_self, Complex.ofReal_zero, add_zero, e'] at h'
  exact absurd h' (h.core θ)

/-- The differentials of the shifts are bijective along their cores. -/
theorem shift_bijective (hD : IsMiddleShift (r₁ / 2) D) (l : Fin m) (s : ℝ) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l) (s, 0)) := by
  obtain ⟨t, n, ht, rfl⟩ := Cerf.exists_eq_add_int s
  by_cases hm : l = i₀ ∧ |t| < 1 / 5
  · obtain ⟨rfl, h5⟩ := hm
    set s := t + n * (2 * π) with hs
    set Ψ : ℝ × ℂ → ℝ × ℂ := fun x => tubePoint e (x.1, x.2 + (D x.1 : ℂ))
    have hΨ : ContDiff ℝ ∞ Ψ := (contDiff_tubePoint e).comp (contDiff_fst.prodMk
      (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp (hD.contDiff.comp contDiff_fst))))
    have hev : shiftGerm (middleGerm hex p e l χ T r₁) l D l =ᶠ[𝓝 (s, 0)] T ∘ Ψ := by
      filter_upwards [h.shift_near hD n h5] with x hx
      exact hx.2.2
    rw [hev.mfderiv_eq]
    refine Cerf.bijective_mfderiv_comp_prod (h.tubes.contMDiff 0) hΨ
      (h.tubes.mfderiv_bijective 0 _) ?_
    set L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (e • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ) +
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
            deriv D s • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight Complex.I)
    have hd : HasFDerivAt Ψ L (s, 0) := by
      have hD' : HasFDerivAt (fun x : ℝ × ℂ => D x.1)
          (deriv D s • ContinuousLinearMap.fst ℝ ℝ ℂ) (s, 0) :=
        ((hD.contDiff.differentiable (by simp) s).hasDerivAt).comp_hasFDerivAt
          ((s, 0) : ℝ × ℂ) hasFDerivAt_fst
      refine HasFDerivAt.congr_of_eventuallyEq
        (f := fun x : ℝ × ℂ => ((e * x.2.im, ((x.1 - n * (2 * π) : ℝ) : ℂ) +
          (x.2.re + D x.1) • Complex.I) : ℝ × ℂ)) ?_ ?_
      · refine HasFDerivAt.prodMk ?_ (HasFDerivAt.add ?_ ?_)
        · exact ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt).const_mul e
        · exact Complex.ofRealCLM.hasFDerivAt.comp ((s, 0) : ℝ × ℂ)
            (hasFDerivAt_fst.sub_const _)
        · exact ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.add
            hD').smul_const Complex.I
      · filter_upwards [h.shift_near hD n h5] with x ⟨hx, _, _⟩
        have hti : x.1 - n * (2 * π) ∈ Ioc (-π) π := by
          obtain ⟨h1, h2⟩ := abs_lt.1 hx
          exact ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        have hmp := middlePos_eq n hti (by linarith)
        rw [sub_add_cancel] at hmp
        simp [Ψ, tubePoint, hmp, Complex.real_smul]
    rw [hd.fderiv]
    have hLv : ∀ v : ℝ × ℂ, L v =
        (e * v.2.im, ((v.1 : ℂ) + (v.2.re + deriv D s * v.1) • Complex.I)) := fun v => rfl
    have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      rw [hLv, Prod.mk_eq_zero, Complex.real_smul, Complex.ext_iff] at hv
      obtain ⟨h1, h3, h4⟩ := hv
      simp at h3 h4
      have h5 : v.2.im = 0 := by rcases h.sign with rfl | rfl <;> linarith
      rw [h3, mul_zero, add_zero] at h4
      exact Prod.ext h3 (Complex.ext h4 h5)
    exact ⟨hLi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLi⟩
  · have h8 : l = i₀ → 1 / 8 ≤ |t| := fun hl => by
      linarith [not_lt.1 fun h' => hm ⟨hl, h'⟩]
    obtain ⟨-, hi, -⟩ := spaceGerm_spec hex p h.det h.apply_i₀ l n ht h8
    have hg : ContDiffAt ℝ ∞ (spaceGerm hex p e i₀ l) (t + n * (2 * π), 0) :=
      contDiffAt_spaceGerm hex p e l fun hl =>
        sin_half_ne_zero n (abs_le.2 ⟨ht.1.le, ht.2⟩) fun e0 => by
          linarith [abs_eq_zero.2 e0 ▸ h8 hl]
    have hmem := h.mem l t n 0 ht h8 (by rw [norm_zero]; linarith [h.radius.1])
    exact (chart_comp_spec hg (h.local_diffeo _ hmem) (h.shift_far hD l n ht h8)).2.2 hi

/-- The shifts are cores. -/
theorem shift_isCores (hD : IsMiddleShift (r₁ / 2) D) :
    Cerf.IsCores (shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D) := by
  refine ⟨fun l => ?_, fun l s w => ?_, h.shift_bijective hD, fun l l' s s' e' => ?_⟩
  · have hΦ : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
        (x.1, x.2 + ((if l = i₀ then D x.1 else 0 : ℝ) : ℂ)) := by
      have hd : ContDiff ℝ ∞ fun x : ℝ × ℂ => if l = i₀ then D x.1 else (0 : ℝ) := by
        by_cases hl : l = i₀
        · simpa only [hl, if_true] using! hD.contDiff.comp contDiff_fst
        · simp only [hl, if_false]
          exact contDiff_const
      exact contDiff_fst.prodMk (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp hd))
    exact (h.contMDiff_germ l).comp (Cerf.contMDiff_prod_of_contDiff hΦ)
  · have hs : ∀ v, spaceGerm hex p e i₀ l (s + 2 * π, v) = spaceGerm hex p e i₀ l (s, v) :=
      fun v => by simpa using spaceGerm_add hex p l 1 s v
    simp only [shiftGerm, middleGerm, hD.periodic s, innerWeight_add, middlePos_add, hs]
  obtain ⟨t, n, ht, rfl⟩ := Cerf.exists_eq_add_int s
  obtain ⟨t', n', ht', rfl⟩ := Cerf.exists_eq_add_int s'
  by_cases hA : D 0 ≠ 0 ∨ ¬(l = i₀ ∧ t = 0) ∧ ¬(l' = i₀ ∧ t' = 0)
  · exact (h.shift_eq_imp hD ht ht' (hA.imp_right fun hh hl ht0 => hh.1 ⟨hl, ht0⟩)
      (hA.imp_right fun hh hl ht0 => hh.2 ⟨hl, ht0⟩)).2 e'
  obtain ⟨hz, hmid⟩ := not_or.1 hA
  rw [not_not] at hz
  have hT : ∀ n : ℤ, shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D i₀
      ((0 : ℝ) + n * (2 * π), 0) = T (0, 0) := fun n => by
    have h' := h.germ_zero n 0 (by simpa using h.radius.1.le)
    simp only [Complex.ofReal_zero, zero_mul] at h'
    have hDn : D (n * (2 * π)) = 0 := by simpa [hz] using hD.eq_rep 0 n
    simpa [shiftGerm, hDn] using h'
  have key : ∀ (l : Fin m) (t : ℝ) (n : ℤ), t ∈ Ioc (-π) π → ¬(l = i₀ ∧ t = 0) →
      shiftGerm (middleGerm hex p e i₀ χ T r₁) i₀ D l (t + n * (2 * π), 0) ≠ T (0, 0) :=
    fun l t n ht h0 e0 => h.core 0 (e0 ▸ (h.shift_eq_imp hD (l' := l) (n := n) (n' := n) ht ht
      (.inr fun hl ht0 => h0 ⟨hl, ht0⟩) (.inr fun hl ht0 => h0 ⟨hl, ht0⟩)).1)
  by_cases h1 : l = i₀ ∧ t = 0 <;> by_cases h2 : l' = i₀ ∧ t' = 0
  · exact ⟨h1.1.trans h2.1.symm, n - n', by rw [h1.2, h2.2]; push_cast; ring⟩
  · obtain ⟨rfl, rfl⟩ := h1
    exact absurd (e'.symm.trans (hT n)) (key l' t' n' ht' h2)
  · obtain ⟨rfl, rfl⟩ := h2
    exact absurd (e'.trans (hT n')) (key l t n ht h1)
  · exact absurd ⟨h1, h2⟩ hmid

/-- **The middle cores.** -/
theorem isMiddleCores : IsMiddleCores hex p i₀ χ T (middleGerm hex p e i₀ χ T r₁) e (r₁ / 2) := by
  refine ⟨h.sign, half_pos h.radius.1, by linarith [h.radius.1, h.radius.2], fun s w hs hw => ?_,
    h.germ_only, fun D hD => h.shift_isCores hD, fun D hD hD0 =>
      ⟨isArc_shiftArc hD (by linarith [h.radius.1, h.radius.2]) hD0, h.band hD hD0 _⟩⟩
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hti : s ∈ Ioc (-π) π := ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hi := h.germ_in (t := s) 0 hti (by linarith) w
  have hm := middlePos_eq (t := s) 0 hti (by linarith)
  simp only [Int.cast_zero, zero_mul, add_zero] at hi hm
  rw [hi, narrow_of_norm_le h.radius.1 (by linarith [h.radius.1]), tubePoint, hm]

end IsMiddleData

/-- **Middle cores of an exchange exist.** -/
theorem exists_middleCores (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    (p : Fin m ↪ Fin W.numComponents) (hi₀ : p i₀ = i)
    (hU : U = {x | ∀ k, k ∉ range p → x ∉ range (W.curve k)})
    (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x) (hinj : InjOn χ U)
    (hT : Cerf.IsTubes fun _ : Fin 1 => T) (hcore : ∀ θ, T (θ, 0) ∉ χ '' U)
    (hpolar : ∀ (h : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ ≤ 3 / 5 →
      T (2 * π * h, z) = χ (polarTube G (h, (4 / π : ℝ) • (Complex.I * z)))) :
    ∃ Γ e r, IsMiddleCores hex p i₀ χ T Γ e r := by
  obtain ⟨e', he', hdet⟩ := exists_sign_polarTube hex.embedded hex.isFrameMap.contDiff
    hex.isFrameMap.periodic
  have he : ∀ q ∈ polarDomain, -e' * frameDet (fderiv ℝ (polarTube G) q (0, Complex.I))
      (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0)) < 0 := fun q hq => by
    rw [neg_mul]
    exact neg_lt_zero.2 (hdet q hq)
  have harc : ∀ {f : ℝ → ℂ} (hf : IsArc f) (l : Fin m) (u : ℝ),
      (arcLink hex hf 1).curve (p l) u ∈ U := fun {f} hf l u => by
    rw [hU]
    rintro k hk ⟨x, hx⟩
    have hki : k ≠ i := fun e => hk ⟨i₀, hi₀.trans e.symm⟩
    exact hk ⟨l, ((arcLink hex hf 1).eq_imp (p l) k u x
      (by rw [show (arcLink hex hf 1).curve k = W.curve k from Function.update_of_ne hki _ _]
          exact hx.symm)).1⟩
  have hopen : IsOpen U := by
    have h : U = ⋂ k, ⋂ _ : k ∉ range p, (range (W.curve k))ᶜ := by
      rw [hU]
      ext x
      simp
    rw [h]
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      ((W.periodic k).compact_of_continuous one_ne_zero (W.smooth k).continuous).isClosed
        |>.isOpen_compl
  set K : Fin m → Set ℝ := fun l => Icc (-π) π ∩ {t | l = i₀ → 1 / 8 ≤ |t|}
  have hK : ∀ l, IsCompact (K l) := fun l => by
    refine isCompact_Icc.inter_right ?_
    by_cases hl : l = i₀
    · simpa [hl] using isClosed_le continuous_const continuous_abs
    · simp [hl]
  have hmem : ∀ l, ∀ t ∈ K l, spaceGerm hex p (-e') i₀ l (t, 0) ∈ U := fun l t ht => by
    obtain ⟨⟨ht1, ht2⟩, h8⟩ := ht
    obtain ⟨t', n, ht', rfl, h8'⟩ : ∃ (t' : ℝ) (n : ℤ), t' ∈ Ioc (-π) π ∧
        t = t' + n * (2 * π) ∧ (l = i₀ → 1 / 8 ≤ |t'|) := by
      rcases ht1.lt_or_eq with h | rfl
      · exact ⟨t, 0, ⟨h, ht2⟩, by simp, h8⟩
      · exact ⟨π, -1, ⟨by linarith [pi_pos], le_rfl⟩, by push_cast; ring,
          fun hl => by simpa using h8 hl⟩
    rw [(spaceGerm_spec hex p he hi₀ l n ht' h8').1]
    exact harc _ l _
  have hsin : ∀ l, ∀ t ∈ K l, l = i₀ → sin (t / 2) ≠ 0 := fun l t ht hl => by
    have h8 : 1 / 8 ≤ |t| := ht.2 hl
    simpa using sin_half_ne_zero (t := t) 0 (abs_le.2 ht.1) fun e0 => by
      rw [e0, abs_zero] at h8
      norm_num at h8
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ ⦃v : ℂ⦄, dist v 0 < δ → ∀ l, ∀ t ∈ K l,
      spaceGerm hex p (-e') i₀ l (t, v) ∈ U :=
    Metric.eventually_nhds_iff.1
      (eventually_all.2 fun l => (hK l).eventually_forall_of_forall_eventually fun t ht =>
        ((contDiffAt_spaceGerm hex p (-e') l (q := (t, (0 : ℂ))) (hsin l t ht)).continuousAt
          |>.comp_of_eq (continuous_swap.continuousAt (x := ((0 : ℂ), t))) rfl).eventually_mem
            (hopen.mem_nhds (hmem l t ht)))
  refine ⟨_, _, _, IsMiddleData.isMiddleCores (hex := hex) (U := U)
    (r₁ := min (δ / 2) (1 / 10)) ⟨hi₀, ?_, he, hχ, hinj, hT, hcore, hpolar,
      ⟨lt_min (half_pos hδ) (by norm_num), min_le_right _ _⟩, @harc,
      fun l t n v ht h8 hv => ?_⟩⟩
  · rcases he' with rfl | rfl <;> simp
  · rw [spaceGerm_add]
    refine hball (v := v) ?_ l t ⟨Ioc_subset_Icc_self ht, h8⟩
    rw [dist_zero_right]
    linarith [min_le_left (δ / 2) (1 / 10 : ℝ)]

end HandleCalculus

end
