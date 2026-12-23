import Canon.Lemmas.Links2.Proofs.Skein.StripCurves
import Canon.Lemmas.Skein.SameBands.AnnulusCore
import Canon.Lemmas.Skein.SameBands.Cores
import Canon.Lemmas.Skein.SameBands.MoebiusCore

/-!
# Two parametrisations of one annulus or Möbius band

Two parametrisations of one band, an annulus or a Möbius band, each give a framed closed curve:
the core, with the vectors across the band. In an oriented three-manifold the two framed curves
are joined near the band, up to the direction of the second curve and the sign of its vectors.

## Main results

* `Published2.Links.BandLink.exists_isBandPath_of_band_eq`: the path between the two curves.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Skein (IsTwistedBandFamily IsStripImmersion band windSign keyFamily keyPath lateParam)
open Skein.Fibred (step)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- A continuous function without zeros has one sign. -/
theorem exists_sign_of_ne_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, 0 < σ * g t := by
  rcases lt_or_gt_of_ne (h0 0) with h | h
  · refine ⟨-1, .inr rfl, fun t => ?_⟩
    by_contra! ht
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨0, h.le⟩
      ⟨t, show (0 : ℝ) ≤ g t by linarith⟩
    exact h0 x hx
  · refine ⟨1, .inl rfl, fun t => ?_⟩
    by_contra! ht
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hg
      ⟨t, show g t ≤ (0 : ℝ) by linarith⟩ ⟨0, h.le⟩
    exact h0 x hx

omit [T2Space M] [IsManifold I ∞ M] in
/-- The image of a vector under a change of parameters of a band. -/
theorem pushVector_strip {f g : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ) (hcomp : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → f (ψ p) = g p)
    {p : ℝ × ℝ} (hp : |p.2| < 1) (v : ℝ × ℝ) :
    pushVector I g p v = pushVector I f (ψ p) (fderiv ℝ ψ p v) := by
  refine pushVector_comp hf ((hψ.contDiffAt hp).differentiableAt (by simp)).hasFDerivAt ?_ v
  filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp]
    with q hq
  exact (hcomp q (le_of_lt hq)).symm

omit [T2Space M] [IsManifold I ∞ M] in
/-- The image of a vector under a map with reflected parameters. -/
theorem pushVector_reflect {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (κ e : ℝ)
    (p v : ℝ × ℝ) :
    pushVector I (fun p : ℝ × ℝ => g (κ * p.1, e * p.2)) p v =
      pushVector I g (κ * p.1, e * p.2) (κ * v.1, e * v.2) :=
  pushVector_comp hg (((κ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (e • ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := p)) (Eventually.of_forall fun _ => rfl) v

/-- **One annulus with two parametrisations.** The core of the first with the vectors across the
band moves inside the band to the core of the second, up to direction and sign. -/
theorem exists_isBandPath_of_periodic (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    (hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) :
    ∃ κ ε : ℝ, (κ = 1 ∨ κ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      IsBandPath (band b i) (fun t => pushVector I (b i) (2 * Real.pi * t, 0) (0, 1))
        fun t => pushVector I (b' i') (κ * (2 * Real.pi * t), 0) (0, ε) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hper' : ∀ s u, b' i' (s + 2 * Real.pi, u) = b' i' (s, u) :=
    (hb.periodic_iff_of_band_eq hb' h).1 hper
  obtain ⟨κ, e, ψ, hκ, he, hψ, hcomp, hequi⟩ := hb.exists_isStripImmersion hb' h
  have hw : windSign b i 1 = 1 := by simp only [windSign, hper, implies_true, if_true]
  simp only [hw] at hequi
  have hequi1 : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + 2 * Real.pi, p.2) =
      ((ψ p).1 + 2 * Real.pi, (ψ p).2) := by simpa only [one_mul] using hequi
  obtain ⟨η, hη0, hη1, hpos⟩ := hψ.exists_fst_deriv_pos hequi1
  obtain ⟨hf1, hf2, hf3, hf4⟩ := reflect_spec hb' i' (.inl rfl)
    (fun k => by simp only [windSign, hper', implies_true, if_true, one_zpow]) hκ he
  rw [h]
  -- the levels of the first band
  let Q : ℝ → ℝ → ℝ × ℝ := fun r t => (2 * Real.pi * t, step r * (1 - η))
  have hQ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Q q.1 q.2 := by
    have := Skein.Fibred.contDiff_step.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (contDiff_const.mul contDiff_snd).prodMk (this.mul contDiff_const)
  have hQl : ∀ r t, |(Q r t).2| < 1 := fun r t => by
    have h1 := Skein.Fibred.step_mem_Icc r
    have h2 : step r * (1 - η) ≤ 1 * (1 - η) := mul_le_mul_of_nonneg_right h1.2 (by linarith)
    have h3 : 0 ≤ step r * (1 - η) := mul_nonneg h1.1 (by linarith)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hQ1 : ∀ r t, Q r (t + 1) = ((Q r t).1 + 2 * Real.pi, 1 * (Q r t).2) := fun r t =>
    Prod.ext (by simp only [Q]; ring) (one_mul _).symm
  have hQd : ∀ r t, HasDerivAt (Q r) (2 * Real.pi, 0) t := fun r t => by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).prodMk (hasDerivAt_const t _)
  have hQi : ∀ r, Injective (Q r) := fun r t t' htt' =>
    mul_left_cancel₀ hpi.ne' (congrArg Prod.fst htt')
  have hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ (Q q.1 q.2) := contDiff_iff_contDiffAt.2 fun q =>
    (hψ.contDiffAt (hQl q.1 q.2)).comp q hQ.contDiffAt
  have hν : ContDiff ℝ ∞ fun q : ℝ × ℝ => across ψ (Q q.1 q.2) :=
    contDiff_iff_contDiffAt.2 fun q =>
      ContDiffAt.comp (g := across ψ) q (contDiffAt_across hψ (hQl q.1 q.2)) hQ.contDiffAt
  have hΓ1 : ∀ r t, ψ (Q r (t + 1)) = ((ψ (Q r t)).1 + 2 * Real.pi, 1 * (ψ (Q r t)).2) :=
    fun r t => by rw [hQ1, hequi _ (hQl r t).le]
  have hν1 : ∀ r t, across ψ (Q r (t + 1)) =
      (1 * (across ψ (Q r t)).1, (across ψ (Q r t)).2) := fun r t => by
    rw [hQ1, across_once hψ (one_mul 1) hequi (hQl r t)]
  have hd : ∀ r t, area (deriv (fun t => ψ (Q r t)) t) (across ψ (Q r t)) ≠ 0 := fun r t =>
    area_across hψ (hQd r t) (hQl r t) hpi.ne'
  have s0 := isBandPath_band hf1 (.inl rfl) hf2 hf3 hf4 hΓ hν (fun r _ => hΓ1 r)
    (fun r _ => hν1 r) (fun r _ t => (hψ.abs_snd_lt _ (hQl r t)).le)
    (fun r _ t t' htt' => hQi r (hψ.injOn (Skein.mem_closedStrip (hQl r t).le)
      (Skein.mem_closedStrip (hQl r t').le) htt')) fun r _ => hd r
  -- the upper level is a graph
  let φ : ℝ → ℝ × ℝ := fun t => ψ (Q 1 t)
  let a : ℝ → ℝ × ℝ := fun t => across ψ (Q 1 t)
  have hφ : ContDiff ℝ ∞ φ := hΓ.comp (contDiff_const.prodMk contDiff_id)
  have ha : ContDiff ℝ ∞ a := hν.comp (contDiff_const.prodMk contDiff_id)
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hφ.differentiable (by simp) t).hasDerivAt
  have hφpos : ∀ t, 0 < (deriv φ t).1 := fun t => by
    have h1 := ((hψ.contDiffAt (hQl 1 t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hQd 1 t)
    have h2 : ((2 * Real.pi, 0) : ℝ × ℝ) = (2 * Real.pi) • (1, 0) := by simp
    have h3 : Q 1 t = (2 * Real.pi * t, 1 - η) := by
      simp only [Q, Skein.Fibred.step_eq_one (by norm_num : (3 / 4 : ℝ) ≤ 1), one_mul]
    rw [show deriv φ t = _ from h1.deriv, h2, map_smul, h3]
    exact mul_pos hpi (hpos _)
  obtain ⟨σ, hσ, hσa⟩ := exists_sign_of_ne_zero (g := fun t => area (deriv φ t) (a t)) (by
    have h1 : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have h2 := ha.continuous
    unfold area
    fun_prop) (hd 1)
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hφ1 : ∀ t, φ (t + 1) = ((φ t).1 + 2 * Real.pi, (φ t).2) := fun t =>
    (hΓ1 1 t).trans (by rw [one_mul])
  have ha1 : ∀ t, a (t + 1) = a t := fun t => (hν1 1 t).trans (by rw [one_mul])
  have hφl : ∀ t, |(φ t).2| ≤ 1 := fun t => (hψ.abs_snd_lt _ (hQl 1 t)).le
  have s1 := isBandPath_band (Γ := fun _ => φ) (ν := fun r t => (1 - r) • a t + r • (0, σ)) hf1
    (.inl rfl) hf2 hf3 hf4 (hφ.comp contDiff_snd)
    (((contDiff_const.sub contDiff_fst).smul (ha.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)) (fun r _ t => by rw [hφ1, one_mul])
    (fun r _ t => by rw [ha1, one_mul]) (fun r _ => hφl)
    (fun r _ t t' htt' => hQi 1 (hψ.injOn (Skein.mem_closedStrip (hQl 1 t).le)
      (Skein.mem_closedStrip (hQl 1 t').le) htt')) fun r hr t h0 => by
    have h1 : σ * ((1 - r) * area (deriv φ t) (a t) + r * ((deriv φ t).1 * σ)) = 0 := by
      rw [area_add, area_smul, area_smul] at h0
      have : area (deriv φ t) (0, σ) = (deriv φ t).1 * σ := by simp [area]
      rw [← this, h0, mul_zero]
    have h2 : (1 - r) * (σ * area (deriv φ t) (a t)) + r * (deriv φ t).1 = 0 := by
      linear_combination h1 - r * (deriv φ t).1 * hσσ
    have h3 := hσa t
    have h4 := hφpos t
    rcases hr.2.lt_or_eq with h5 | h5
    · have := mul_pos (sub_pos.2 h5) h3
      have := mul_nonneg hr.1 h4.le
      linarith
    · rw [h5] at h2
      linarith
  -- straight to the core
  let Γ : ℝ → ℝ → ℝ × ℝ := fun r t => (1 - r) • φ t + r • (2 * Real.pi * t, 0)
  have hΓd : ∀ r t, HasDerivAt (Γ r) ((1 - r) • deriv φ t + r • (2 * Real.pi, 0)) t := fun r t => by
    have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * t, (0 : ℝ))) (2 * Real.pi, 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).prodMk (hasDerivAt_const t (0 : ℝ))
    exact ((hφd t).const_smul (1 - r)).add (h1.const_smul r)
  have hΓp : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (1 - r) * (deriv φ t).1 + r * (2 * Real.pi) :=
    fun r hr t => by
      rcases hr.2.lt_or_eq with h5 | h5
      · have := mul_pos (sub_pos.2 h5) (hφpos t)
        have := mul_nonneg hr.1 hpi.le
        linarith
      · rw [h5]
        linarith
  have s2 := isBandPath_band (Γ := Γ) (ν := fun _ _ => (0, σ)) hf1 (.inl rfl) hf2 hf3 hf4
    (((contDiff_const.sub contDiff_fst).smul (hφ.comp contDiff_snd)).add
      (contDiff_fst.smul (by fun_prop))) contDiff_const (fun r _ t => by
        simp only [Γ]
        rw [hφ1]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          ring
        · simp) (fun r _ t => by simp) (fun r hr t => by
        simp only [Γ, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, abs_mul,
          abs_of_nonneg (sub_nonneg.2 hr.2)]
        exact mul_le_one₀ (by linarith [hr.1]) (abs_nonneg _) (hφl t)) (fun r hr => ?_)
    fun r hr t h0 => ?_
  · refine ⟨κ, e * σ, hκ, ?_, ((s0.trans_of_eq s1 fun t => ?_).trans_of_eq s2 fun t => ?_).congr
      (fun t => ?_) fun t => ?_⟩
    · rcases he with h | h <;> rcases hσ with h' | h' <;> simp [h, h']
    · simp only [sub_zero, one_smul, zero_smul, add_zero]
      rfl
    · simp only [Γ, sub_self, sub_zero, one_smul, zero_smul, zero_add, add_zero]
    · rw [show Q 0 t = (2 * Real.pi * t, 0) by
        simp only [Q, Skein.Fibred.step_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 4), zero_mul]]
      exact (pushVector_strip hf1 hψ hcomp (by simp) (0, 1)).symm
    · simp only [Γ, sub_self, one_smul, zero_smul, zero_add]
      rw [pushVector_reflect (hb'.1 i'), mul_zero, mul_zero]
  · have h1 : StrictMono fun t => (Γ r t).1 := strictMono_of_deriv_pos fun t => by
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := Γ r t)).comp_hasDerivAt t (hΓd r t)
      rw [show deriv (fun t => (Γ r t).1) t = _ from h2.deriv]
      exact hΓp r hr t
    exact fun t t' htt' => h1.injective (congrArg Prod.fst htt')
  · have h1 := hΓp r hr t
    rw [(hΓd r t).deriv] at h0
    simp only [area, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, sub_zero] at h0
    rcases hσ with h | h <;> rw [h] at h0 <;> linarith

/-- The curves between the centre line and the key path advance along the strip. -/
theorem deriv_keyFamily_fst_pos (η : ℝ) {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < (deriv (keyFamily η δ r) t).1 := by
  have h0 : 0 < (1 - r) / 2 + r * δ := by
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
    · have := mul_pos h0 hδ0
      linarith [hr.2]
  have h1 : (1 - r) / 2 + r * δ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hδ1.le hr.1
    linarith
  have h2 : HasDerivAt (fun t => (keyFamily η δ r t).1)
      (2 * Real.pi * deriv (lateParam ((1 - r) / 2 + r * δ)) t) t :=
    (Skein.hasDerivAt_lateParam _ t).differentiableAt.hasDerivAt.const_mul _
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := keyFamily η δ r t)).comp_hasDerivAt t
    (Skein.differentiable_keyFamily η δ r t).hasDerivAt
  rw [show (deriv (keyFamily η δ r) t).1 = _ from h3.unique h2]
  exact mul_pos (by positivity) (Skein.deriv_lateParam_pos h0 h1 t)

/-- A vector that spans an area with another is not zero. -/
theorem ne_zero_of_area_ne_zero {a b : ℝ × ℝ} (h : area a b ≠ 0) : a ≠ 0 := by
  rintro rfl
  simp [area] at h

/-- The velocity of a plane curve with rescaled second coordinate. -/
theorem deriv_scale {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (w : ℝ) :
    deriv (fun t => ((γ t).1, w * (γ t).2)) t = ((deriv γ t).1, w * (deriv γ t).2) :=
  (((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ.hasDerivAt).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ.hasDerivAt).const_mul w)).deriv

/-- A smooth family of embedded curves of the strip of width `w` that commute with the glide, with
vector fields nowhere tangent to them. -/
structure IsGlideFamily (w : ℝ) (γ n : ℝ → ℝ → ℝ × ℝ) : Prop where
  /-- The curves form a smooth family. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2
  /-- The vectors form a smooth family. -/
  contDiff' : ContDiff ℝ ∞ fun q : ℝ × ℝ => n q.1 q.2
  /-- The curves commute with the glide. -/
  add_one : ∀ r t, γ r (t + 1) = ((γ r t).1 + 2 * Real.pi, -(γ r t).2)
  /-- The vectors close up, with the opposite sign. -/
  add_one' : ∀ r t, n r (t + 1) = (-(n r t).1, (n r t).2)
  /-- The curves stay in the strip. -/
  abs_le : ∀ r t, |(γ r t).2| ≤ w
  /-- The curves are injective. -/
  injective : ∀ r ∈ Icc (0 : ℝ) 1, Injective (γ r)
  /-- The vectors are not tangent to the curves. -/
  area_ne_zero : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, area (deriv (γ r) t) (n r t) ≠ 0

/-- A family may be narrowed. -/
theorem IsGlideFamily.scale {w : ℝ} {γ n : ℝ → ℝ → ℝ × ℝ} (h : IsGlideFamily 1 γ n) (hw : 0 < w) :
    IsGlideFamily w (fun r t => ((γ r t).1, w * (γ r t).2))
      fun r t => ((n r t).1, w * (n r t).2) := by
  refine ⟨(contDiff_fst.comp h.contDiff).prodMk (contDiff_const.mul (contDiff_snd.comp h.contDiff)),
    (contDiff_fst.comp h.contDiff').prodMk (contDiff_const.mul (contDiff_snd.comp h.contDiff')),
    fun r t => by rw [h.add_one, mul_neg], fun r t => by rw [h.add_one'], fun r t => ?_,
    fun r hr t t' htt' => h.injective r hr (Prod.ext (Prod.mk.inj htt').1
      (mul_left_cancel₀ hw.ne' (Prod.mk.inj htt').2)), fun r hr t => ?_⟩
  · rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (h.abs_le r t)
  · have h1 : ContDiff ℝ ∞ (γ r) := h.contDiff.comp (contDiff_const.prodMk contDiff_id)
    rw [deriv_scale (h1.differentiable (by simp) t), area_scale]
    exact mul_ne_zero hw.ne' (h.area_ne_zero r hr t)

/-- The images of the curves between the centre line and the key path. -/
theorem isGlideFamily_key {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    (hequi : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, -1 * p.2) = ((ψ p).1 + 2 * Real.pi, -1 * (ψ p).2))
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    IsGlideFamily 1 (fun r t => ψ (keyFamily η δ r t)) fun r t => across ψ (keyFamily η δ r t) := by
  have hPl : ∀ r t, |(keyFamily η δ r t).2| < 1 := Skein.abs_keyFamily_snd_lt hη0 hη1 δ
  refine ⟨contDiff_iff_contDiffAt.2 fun q =>
    (hψ.contDiffAt (hPl q.1 q.2)).comp q (Skein.contDiff_keyFamily η δ).contDiffAt,
    contDiff_iff_contDiffAt.2 fun q => ContDiffAt.comp (g := across ψ) q
      (contDiffAt_across hψ (hPl q.1 q.2)) (Skein.contDiff_keyFamily η δ).contDiffAt,
    fun r t => ?_, fun r t => ?_, fun r t => (hψ.abs_snd_lt _ (hPl r t)).le,
    fun r hr t t' htt' => Skein.injective_keyFamily η hδ0 hδ1 hr
      (hψ.injOn (Skein.mem_closedStrip (hPl r t).le) (Skein.mem_closedStrip (hPl r t').le) htt'),
    fun r hr t => area_across hψ (Skein.differentiable_keyFamily η δ r t).hasDerivAt (hPl r t)
      (deriv_keyFamily_fst_pos η hδ0 hδ1 hr t).ne'⟩
  · have h1 := hequi _ (hPl r t).le
    rw [neg_one_mul, neg_one_mul] at h1
    rw [Skein.keyFamily_add_one, h1]
  · have h1 := across_once hψ (by norm_num : (-1 : ℝ) * -1 = 1) hequi (hPl r t)
    rw [neg_one_mul, neg_one_mul] at h1
    rw [Skein.keyFamily_add_one, h1]

omit [T2Space M] in
/-- A framed curve in a Möbius band may be narrowed. -/
theorem isBandPath_narrow {V : Set M} {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hper : ∀ s u, f (s + 2 * Real.pi, -1 * u) = f (s, u))
    (himm : ∀ s u, |u| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, u)) ∧ f (s, u) ∈ V)
    (hinj : ∀ s u s' u', |u| ≤ 1 → |u'| ≤ 1 → f (s, u) = f (s', u') →
      ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u)
    {γ n : ℝ → ℝ → ℝ × ℝ} (h : IsGlideFamily 1 γ n) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    IsBandPath V (fun t => pushVector I f (γ 0 t) (n 0 t))
      fun t => pushVector I f ((γ 0 t).1, w * (γ 0 t).2) ((n 0 t).1, w * (n 0 t).2) := by
  have hμ : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 - r * (1 - w) ∧ 1 - r * (1 - w) ≤ 1 := fun r hr => by
    have h1 := mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.2 hw1)
    have h2 := mul_nonneg hr.1 (sub_nonneg.2 hw1)
    constructor <;> linarith
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hμs : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.1 * (1 - w) := by fun_prop
  have hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ 0 q.2 :=
    h.contDiff.comp (contDiff_const.prodMk contDiff_snd)
  have hn : ContDiff ℝ ∞ fun q : ℝ × ℝ => n 0 q.2 :=
    h.contDiff'.comp (contDiff_const.prodMk contDiff_snd)
  have hh := fun r hr => h.scale (w := 1 - r * (1 - w)) (hμ r hr).1
  refine (isBandPath_band (V := V) (Γ := fun r t => ((γ 0 t).1, (1 - r * (1 - w)) * (γ 0 t).2))
    (ν := fun r t => ((n 0 t).1, (1 - r * (1 - w)) * (n 0 t).2)) hf (.inr rfl) hper himm hinj
    ((contDiff_fst.comp hγ).prodMk (hμs.mul (contDiff_snd.comp hγ)))
    ((contDiff_fst.comp hn).prodMk (hμs.mul (contDiff_snd.comp hn)))
    (fun r hr t => by rw [h.add_one, mul_neg, neg_one_mul])
    (fun r hr t => by rw [h.add_one', neg_one_mul])
    (fun r hr t => ((hh r hr).abs_le 0 t).trans (hμ r hr).2)
    (fun r hr => (hh r hr).injective 0 h0) fun r hr => (hh r hr).area_ne_zero 0 h0).congr
    (fun t => ?_) fun t => ?_
  · simp only [zero_mul, sub_zero, one_mul]
  · simp only [one_mul, sub_sub_cancel]

omit [T2Space M] in
/-- In a tube along a Möbius band, the image of the centre line under a change of parameters moves
to the core. -/
theorem exists_isBandPath_key {V : Set M} {l : ℝ} {N : ℝ × ℝ × ℝ → M} (hl : 0 < l)
    (hN : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ N)
    (hglide : ∀ s u v, N (s + 2 * Real.pi, -u, -v) = N (s, u, v))
    (himm : ∀ s u v, |u| ≤ l → |v| ≤ l → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v)) ∧
      I.IsInteriorPoint (N (s, u, v)) ∧ N (s, u, v) ∈ V)
    (hinj : ∀ s u v s' u' v', |u| ≤ l → |v| ≤ l → |u'| ≤ l → |v'| ≤ l →
      N (s, u, v) = N (s', u', v') →
      ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u ∧ v' = (-1) ^ k * v)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    (hequi : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, -1 * p.2) = ((ψ p).1 + 2 * Real.pi, -1 * (ψ p).2))
    {w : ℝ} (hw0 : 0 < w) (hwl : w ≤ l) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsBandPath V
      (fun t => pushVector I N ((ψ (2 * Real.pi * t, 0)).1, w * (ψ (2 * Real.pi * t, 0)).2, 0)
        ((across ψ (2 * Real.pi * t, 0)).1, w * (across ψ (2 * Real.pi * t, 0)).2, 0))
      fun t => pushVector I N (2 * Real.pi * t, 0, 0) (0, σ, 0) := by
  obtain ⟨η, δ, hη0, hη1, hδ0, hδ1, hkey1, hkey2⟩ := hψ.exists_keyPath
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h := (isGlideFamily_key hψ hequi hη0 hη1 hδ0 hδ1).scale hw0
  -- lifting the curve over the key path
  have s1 := isBandPath_tube hN hglide himm hinj (h := fun r t => r * (l * Real.sin (Real.pi * t)))
    h.contDiff h.contDiff' (by fun_prop) (fun r _ => h.add_one r) (fun r _ => h.add_one' r)
    (fun r _ t => by
      simp only [mul_add, mul_one, Real.sin_add_pi]
      ring) (fun r _ t => (h.abs_le r t).trans hwl)
    (fun r hr t => by
      rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_pos hl]
      calc r * (l * |Real.sin (Real.pi * t)|) ≤ 1 * (l * 1) :=
            mul_le_mul hr.2 (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hl.le)
              (by positivity) zero_le_one
        _ = l := by ring)
    (fun r hr t t' htt' => h.injective r hr (Prod.mk.inj htt').1)
    fun r hr t _ => .inr (h.area_ne_zero r hr t)
  -- down to the core
  have hlast : ∀ t, keyFamily η δ 1 t = keyPath η (lateParam δ t) := Skein.keyFamily_one η δ
  have hA : ContDiff ℝ ∞ fun x => (ψ (keyPath η x)).2 :=
    contDiff_snd.comp (hψ.contDiff_comp_keyPath hη0 hη1)
  have hAd : ∀ x, HasDerivAt (fun y => (ψ (keyPath η y)).2)
      (deriv (fun y => (ψ (keyPath η y)).2) x) x := fun x =>
    (hA.differentiable (by simp) x).hasDerivAt
  have hmono := Skein.strictMono_lateParam hδ0 hδ1.le
  have hgt : ∀ t ∈ Ico (0 : ℝ) (1 / 2),
      w * (ψ (keyFamily η δ 1 (1 / 2))).2 < w * (ψ (keyFamily η δ 1 t)).2 := fun t ht => by
    refine mul_lt_mul_of_pos_left ?_ hw0
    rw [hlast, hlast, Skein.lateParam_half]
    refine hkey2 _ ⟨?_, ?_⟩
    · rw [← Skein.lateParam_zero δ]
      exact hmono.monotone ht.1
    · rw [← Skein.lateParam_half δ]
      exact hmono ht.2
  have hle : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      w * (ψ (keyFamily η δ 1 t)).2 ≤ w * (ψ (keyFamily η δ 1 (1 / 2))).2 := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    have ha : StrictAntiOn (fun y => (ψ (keyPath η y)).2) (Icc (1 - δ) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y _ => (hAd y).continuousAt.continuousWithinAt)
        fun y hy => hkey1 y (interior_subset hy)
    have h2 : 1 - δ ≤ lateParam δ t := by
      rw [← Skein.lateParam_half δ]
      exact hmono.monotone ht.1
    have h3 : lateParam δ t ≤ 1 := by
      have := hmono.monotone ht.2
      rwa [Skein.lateParam_one] at this
    rw [hlast, hlast, Skein.lateParam_half]
    exact ha.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h2, h3⟩ h2
  have hγ : ContDiff ℝ ∞ fun t => ψ (keyFamily η δ 1 t) :=
    (isGlideFamily_key hψ hequi hη0 hη1 hδ0 hδ1).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hdn : (deriv (fun t => ((ψ (keyFamily η δ 1 t)).1, w * (ψ (keyFamily η δ 1 t)).2))
      (1 / 2)).2 < 0 := by
    rw [deriv_scale (hγ.differentiable (by simp) _)]
    refine mul_neg_of_pos_of_neg hw0 ?_
    have h2 := (hAd (lateParam δ (1 / 2))).comp (1 / 2 : ℝ) (Skein.hasDerivAt_lateParam δ (1 / 2))
    have h3 := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt (1 / 2 : ℝ)
      (hγ.differentiable (by simp) (1 / 2 : ℝ)).hasDerivAt
    have h4 : (Prod.snd ∘ fun t => ψ (keyFamily η δ 1 t)) =
        (fun y => (ψ (keyPath η y)).2) ∘ lateParam δ := by
      funext t
      simp only [comp_apply, hlast]
    rw [h4] at h3
    refine (h3.unique h2).trans_lt ?_
    rw [Skein.lateParam_half, ← (Skein.hasDerivAt_lateParam δ (1 / 2)).deriv]
    exact mul_neg_of_neg_of_pos (hkey1 _ ⟨le_rfl, by linarith⟩)
      (Skein.deriv_lateParam_pos hδ0 hδ1.le _)
  obtain ⟨σ, hσ, s2⟩ := exists_isBandPath_core hN hglide himm hinj hl
    (h.contDiff.comp (contDiff_const (c := (1 : ℝ)) |>.prodMk contDiff_id))
    (h.contDiff'.comp (contDiff_const (c := (1 : ℝ)) |>.prodMk contDiff_id)) (h.add_one 1)
    (h.add_one' 1) (fun t => (h.abs_le 1 t).trans hwl) (h.injective 1 h1)
    (fun t => ne_zero_of_area_ne_zero (h.area_ne_zero 1 h1 t)) hgt hle hdn (h.area_ne_zero 1 h1)
  refine ⟨σ, hσ, (s1.trans_of_eq s2 fun t => ?_).congr (fun t => ?_) fun t => rfl⟩
  · simp only [one_mul]
    rfl
  · simp only [Skein.keyFamily_zero, zero_mul]

/-- **One Möbius band with two parametrisations.** In an oriented three-manifold the core of the
first with the vectors across the band moves near the band to the core of the second, up to
direction and sign. -/
theorem exists_isBandPath_of_anti (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'}
    (h : band b i = band b' i') (hanti : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u))
    {W : Set M} (hW : IsOpen W) (hbW : band b i ⊆ W) :
    ∃ κ ε : ℝ, (κ = 1 ∨ κ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      IsBandPath W (fun t => pushVector I (b i) (2 * Real.pi * t, 0) (0, 1))
        fun t => pushVector I (b' i') (κ * (2 * Real.pi * t), 0) (0, ε) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the second band is a Möbius band too
  have hanti' : ∀ s u, b' i' (s + 2 * Real.pi, u) = b' i' (s, -u) := by
    rcases hb'.2.1 i' with hper' | hanti'
    · have hper := (hb.periodic_iff_of_band_eq hb' h).2 hper'
      have h1 := hb.windSign_of_anti hanti 1
      simp only [windSign, hper, implies_true, if_true] at h1
      norm_num at h1
    · exact hanti'
  obtain ⟨κ, e, ψ, hκ, he, hψ, hcomp, hequi⟩ := hb.exists_isStripImmersion hb' h
  have hw : windSign b i 1 = -1 := by
    rw [hb.windSign_of_anti hanti]
    norm_num
  rw [hw] at hequi
  have hequi1 : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, -p.2) = ((ψ p).1 + 2 * Real.pi, -(ψ p).2) := by
    simpa only [neg_one_mul] using hequi
  obtain ⟨hf1, hf2, hf3, hf4⟩ := reflect_spec hb' i' (.inr rfl) (hb'.windSign_of_anti hanti') hκ he
  have hbW' : band b' i' ⊆ W := h ▸ hbW
  obtain ⟨l, N, hl, hN, hN0, hglide, himm, hinj⟩ := Skein.MoebiusTube.exists_tube o hE hf1
    (fun s u => by simpa using hf2 s (-u)) (fun s => (hf3 s 0 (by simp)).1)
    (fun s s' hss' => (hf4 s 0 s' 0 (by simp) (by simp) hss').imp fun k hk => hk.1)
    (fun s => hb'.2.2.2.2 i' _ _ (by simp)) hW (fun s => hbW' (hf3 s 0 (by simp)).2)
  set w : ℝ := min l 1 with hwdef
  have hw0 : 0 < w := lt_min hl one_pos
  have hwl : w ≤ l := min_le_left _ _
  have hw1 : w ≤ 1 := min_le_right _ _
  obtain ⟨η, δ, hη0, hη1, hδ0, hδ1, -⟩ := hψ.exists_keyPath
  have s0 := isBandPath_narrow hf1 hf2 (fun s u hu => ⟨(hf3 s u hu).1, hbW' (hf3 s u hu).2⟩) hf4
    (isGlideFamily_key hψ hequi hη0 hη1 hδ0 hδ1) hw0 hw1
  simp only [Skein.keyFamily_zero] at s0
  obtain ⟨σ, hσ, s1⟩ := exists_isBandPath_key hl hN hglide himm hinj hψ hequi hw0 hwl
  -- the band is the middle of the tube
  have hNf : ∀ p v : ℝ × ℝ, pushVector I (fun p : ℝ × ℝ => b' i' (κ * p.1, e * p.2)) p v =
      pushVector I N (p.1, p.2, 0) (v.1, v.2, 0) := fun p v =>
    pushVector_comp hN (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)).hasFDerivAt (x := p))
      (Eventually.of_forall fun q => (hN0 q.1 q.2).symm) v
  refine ⟨κ, e * σ, hκ, ?_, (s0.trans_of_eq s1 fun t => hNf _ _).congr (fun t => ?_) fun t => ?_⟩
  · rcases he with h | h <;> rcases hσ with h' | h' <;> simp [h, h']
  · exact (pushVector_strip hf1 hψ hcomp (by simp) (0, 1)).symm
  · rw [← hNf (2 * Real.pi * t, 0) (0, σ), pushVector_reflect (hb'.1 i'), mul_zero, mul_zero]

/-- **One band with two parametrisations.** In an oriented three-manifold two parametrisations of
one annulus or Möbius band have cores that, with the vectors across the band, are joined near the
band, up to the direction of the second core and the sign of its vectors. -/
theorem exists_isBandPath_of_band_eq (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'}
    (h : band b i = band b' i') {W : Set M} (hW : IsOpen W) (hbW : band b i ⊆ W) :
    ∃ κ ε : ℝ, (κ = 1 ∨ κ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      IsBandPath W (fun t => pushVector I (b i) (2 * Real.pi * t, 0) (0, 1))
        fun t => pushVector I (b' i') (κ * (2 * Real.pi * t), 0) (0, ε) := by
  rcases hb.2.1 i with hper | hanti
  · obtain ⟨κ, ε, hκ, hε, hp⟩ := exists_isBandPath_of_periodic hb hb' h hper
    exact ⟨κ, ε, hκ, hε, hp.mono hbW⟩
  · exact exists_isBandPath_of_anti o hE hb hb' h hanti hW hbW

end Published2.Links.BandLink
