/-
The displacement between the band of a height and that of the height moved by a translation.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedSlice
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BandComposite
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical

/-!
# The displacement between two bands

The band at the height `h` with the translation `δ + τ` and the band at the height `h + δ` with the
translation `τ` read rectangles of one height.  The points of the second follow those of the first
with a velocity that, brought back to the first, is a displacement in the time.  It vanishes near
both punctures and far in the strip.

## Main definitions

* `FloerTheory.RectangleSigns.bandShift`: the displacement.

## Main results

* `FloerTheory.RectangleSigns.contDiff_bandShift`: it is smooth.
* `FloerTheory.RectangleSigns.bandShift_eq_zero`: where it vanishes.
* `FloerTheory.RectangleSigns.exists_bandShiftPath`: **the points and their properties**.
-/

open Set Filter HeegaardFloer FloerAnalysis
open scoped Real Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The displacement at a point of the band at the height `h` with the translation `δ`. -/
def bandShift (h δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (0, (rectangleBandWeight h x.2 -
    rectangleBandWeight (h + δ) (x.2 + δ * rectangleBandWeight h x.2)) / bandSpeed h δ x.2)

variable {h δ : ℝ} {x : ℝ × ℝ}

/-- The translation has a speed. -/
theorem bandSpeed_pos (hh : 0 < h) (hδ : |δ| < bandRadius h) (t : ℝ) : 0 < bandSpeed h δ t :=
  lt_of_lt_of_le (by norm_num) (half_le_bandSpeed hh hδ t)

/-- **It is smooth.** -/
theorem contDiff_bandShift (hh : 0 < h) (hδ : |δ| < bandRadius h) :
    ContDiff ℝ ∞ (bandShift h δ) := by
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ => rectangleBandWeight h x.2 :=
    contDiff_bandWeight.comp contDiff_snd
  have hd : ContDiff ℝ ∞ (deriv (rectangleBandWeight h)) :=
    (contDiff_infty_iff_deriv.1 contDiff_bandWeight).2
  exact contDiff_const.prodMk ((hw.sub (contDiff_bandWeight.comp
    (contDiff_snd.add (contDiff_const.mul hw)))).div
    (contDiff_const.add (contDiff_const.mul (hd.comp contDiff_snd)))
    fun x => (bandSpeed_pos hh hδ x.2).ne')

/-- **Where it vanishes**: below the band, near the height and above both bands. -/
theorem bandShift_eq_zero (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ h + δ)
    (hx : x.2 ≤ 1 / 40 ∨ |x.2 - h| ≤ 1 / 40 ∨ 3 * h + 3 * (h + δ) ≤ x.2) :
    bandShift h δ x = 0 := by
  have h0 : 0 < h := by linarith
  have hH0 : 0 < h + δ := by linarith
  rcases hx with hx | hx | hx
  · have e := bandWeight_eq_zero h0 (Or.inl (by linarith : x.2 ≤ h / 4))
    simp [bandShift, e, bandWeight_eq_zero hH0 (Or.inl (by linarith : x.2 ≤ (h + δ) / 4))]
  · rw [abs_le] at hx
    have e := bandWeight_eq_one h0 (t := x.2) ⟨by linarith, by linarith⟩
    simp [bandShift, e, bandWeight_eq_one hH0 (t := x.2 + δ) ⟨by linarith, by linarith⟩]
  · have e := bandWeight_eq_zero h0 (Or.inr (by linarith : 3 * h ≤ x.2))
    simp [bandShift, e, bandWeight_eq_zero hH0 (Or.inr (by linarith : 3 * (h + δ) ≤ x.2))]

/-- It is tangent to the edges. -/
theorem bandShift_fst (h δ : ℝ) (x : ℝ × ℝ) : (bandShift h δ x).1 = 0 := rfl

/-- The differential of the translation. -/
theorem hasFDerivAt_bandPoint (h δ : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (bandPoint h δ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (bandSpeed h δ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
  hasFDerivAt_fst.prodMk ((((hasDerivAt_id x.2).add
    (((contDiff_bandWeight (h := h)).differentiable (by simp) x.2).hasDerivAt.const_mul δ))
      ).comp_hasFDerivAt x hasFDerivAt_snd)

/-- Over the same heights the translations read the same rectangles. -/
theorem rectanglePoint_eq_of_bandPoint {h H δ τ : ℝ} {x y : ℝ × ℝ} (he : H + τ = h + δ)
    (hp : bandPoint H τ y = bandPoint h δ x) : rectanglePoint H τ y = rectanglePoint h δ x := by
  rw [rectanglePoint, rectanglePoint, he, hp]

/-- **The points of the band at the height `h + δ` that follow the band at `h`.** -/
theorem exists_bandShiftPath (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) (x : ℝ × ℝ) :
    ∃ θ : ℝ × (ℝ × ℝ) → ℝ × ℝ, ContDiffAt ℝ ∞ θ (0, x) ∧
      (∀ᶠ z in 𝓝 x, θ (0, z) = bandPoint h δ z ∧
        HasDerivAt (fun τ => θ (τ, z))
          (fderiv ℝ (bandPoint h δ) z (bandShift h δ z)) 0) ∧
      (∀ᶠ τ in 𝓝 0, IsBandMove (bandSpeed h (δ + τ) x.2)
          (bandSpeed (h + δ) τ (θ (τ, x)).2) 1 (fderiv ℝ (fun z => θ (τ, z)) x)) ∧
      ∀ᶠ τ in 𝓝 0, rectanglePoint (h + δ) τ (θ (τ, x)) = rectanglePoint h (δ + τ) x := by
  set H := h + δ with hH
  set Θ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + q.1 * rectangleBandWeight H q.2) with hΘ
  set y₀ := (bandPoint h δ x).2
  set w₀ := rectangleBandWeight H y₀
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + w₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - w₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun q => by simp) (fun q => by simp)
  have hwd : ∀ t : ℝ, HasDerivAt (rectangleBandWeight H) (deriv (rectangleBandWeight H) t) t :=
    fun t => ((contDiff_bandWeight (h := H)).differentiable (by simp) t).hasDerivAt
  have he : HasFDerivAt Θ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, y₀) := by
    have hc : HasFDerivAt (fun q : ℝ × ℝ => rectangleBandWeight H q.2) _ ((0 : ℝ), y₀) :=
      HasDerivAt.comp_hasFDerivAt (f := Prod.snd) ((0 : ℝ), y₀) (hwd y₀)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), y₀)))
    refine ((hasFDerivAt_fst (p := ((0 : ℝ), y₀))).prodMk ((hasFDerivAt_snd
      (p := ((0 : ℝ), y₀))).add ((hasFDerivAt_fst (p := ((0 : ℝ), y₀))).mul hc))).congr_fderiv ?_
    ext <;> simp [e, w₀]
  have hΘat : ContDiffAt ℝ ∞ Θ (0, y₀) :=
    (contDiff_fst.prodMk (contDiff_snd.add
      (contDiff_fst.mul (contDiff_bandWeight.comp contDiff_snd)))).contDiffAt
  set inv := hΘat.localInverse he (by simp) with hinv
  have hinvc : ContDiffAt ℝ ∞ inv (0, y₀) := by
    simpa [hΘ] using hΘat.to_localInverse he (by simp)
  have hright : ∀ᶠ q in 𝓝 ((0 : ℝ), y₀), Θ (inv q) = q := by
    simpa [hΘ, hinv, ContDiffAt.localInverse] using
      (hΘat.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
  set ι : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (q.1, (bandPoint h (δ + q.1) q.2).2) with hι
  have hι0 : ι (0, x) = (0, y₀) := by simp [hι, y₀]
  have hιc : ContDiffAt ℝ ∞ ι (0, x) :=
    (contDiff_fst.prodMk ((contDiff_bandPoint h).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)).snd).contDiffAt
  set θ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (q.2.1, (inv (ι q)).2) with hθdef
  have hθc : ContDiffAt ℝ ∞ θ (0, x) :=
    contDiffAt_snd.fst.prodMk ((hι0.symm ▸ hinvc).comp ((0 : ℝ), x) hιc).snd
  have hkey : ∀ᶠ q in 𝓝 ((0 : ℝ), x), DifferentiableAt ℝ θ q ∧
      bandPoint H q.1 (θ q) = bandPoint h (δ + q.1) q.2 := by
    filter_upwards [(hθc.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by decide),
      hιc.continuousAt.eventually (hι0.symm ▸ hright)] with q h₂ h₃
    refine ⟨h₂.differentiableAt one_ne_zero, Prod.ext rfl ?_⟩
    have h₄ : (inv (ι q)).1 = q.1 := congrArg Prod.fst h₃
    have h₅ := congrArg Prod.snd h₃
    simp only [hΘ, h₄] at h₅
    exact h₅
  have htoτ : Tendsto (fun τ : ℝ => (τ, x)) (𝓝 0) (𝓝 (0, x)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have htoz : Tendsto (fun z : ℝ × ℝ => ((0 : ℝ), z)) (𝓝 x) (𝓝 (0, x)) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto x
  refine ⟨θ, hθc, ?_, ?_, ?_⟩
  · filter_upwards [htoz.eventually hkey, htoz.eventually hkey.eventually_nhds]
      with z ⟨hd, hb⟩ hev
    have h0 : θ (0, z) = bandPoint h δ z := by simpa using hb
    refine ⟨h0, ?_⟩
    have hdθ : HasDerivAt (fun τ => θ (τ, z)) (fderiv ℝ θ (0, z) ((1 : ℝ), (0 : ℝ × ℝ))) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := θ) (f := fun τ : ℝ => (τ, z)) 0 hd.hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
    set v := fderiv ℝ θ (0, z) ((1 : ℝ), (0 : ℝ × ℝ))
    have h₁ : HasDerivAt (fun τ => (θ (τ, z)).1) v.1 0 :=
      HasFDerivAt.comp_hasDerivAt (l := Prod.fst) 0
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hdθ
    have h₂ : HasDerivAt (fun τ => (θ (τ, z)).2) v.2 0 :=
      HasFDerivAt.comp_hasDerivAt (l := Prod.snd) 0
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hdθ
    have hv₁ : v.1 = 0 := h₁.unique (hasDerivAt_const 0 z.1)
    have hl := h₂.add ((hasDerivAt_id (0 : ℝ)).mul ((hwd _).comp_of_eq 0 h₂ rfl))
    have hr : HasDerivAt (fun τ : ℝ => z.2 + (δ + τ) * rectangleBandWeight h z.2)
        (rectangleBandWeight h z.2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add δ).mul_const
        (rectangleBandWeight h z.2)).const_add z.2
    have hv₂ := hl.unique (hr.congr_of_eventuallyEq
      (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hev |>.mono
        fun τ hτ => congrArg Prod.snd hτ.2))
    refine hdθ.congr_deriv (Prod.ext ?_ ?_) <;> rw [(hasFDerivAt_bandPoint h δ z).fderiv]
    · simpa [bandShift] using hv₁
    · have hs := (bandSpeed_pos (by linarith : 0 < h) hδ z.2).ne'
      simp only [id_eq, one_mul, zero_mul, add_zero, Function.comp_apply, h0, bandPoint, hH] at hv₂
      simp [bandShift, mul_div_cancel₀ _ hs]
      linarith
  · have hs : ∀ᶠ τ in 𝓝 0, bandSpeed H τ (θ (τ, x)).2 ≠ 0 :=
      ((continuousAt_const.add (continuousAt_id.mul (ContinuousAt.comp'
        ((contDiff_bandWeight (h := H)).continuous_deriv (by simp)).continuousAt
        (ContinuousAt.comp (g := θ) (f := fun τ : ℝ => (τ, x)) hθc.continuousAt
          (continuous_id.prodMk continuous_const).continuousAt).snd))) :
        ContinuousAt (fun τ => bandSpeed H τ (θ (τ, x)).2) 0).eventually_ne (by simp [bandSpeed])
    filter_upwards [htoτ.eventually hkey, htoτ.eventually hkey.eventually_nhds, hs]
      with τ ⟨hd, _⟩ hev hsτ
    have hdθ : HasFDerivAt (fun z => θ (τ, z)) (fderiv ℝ (fun z => θ (τ, z)) x) x :=
      (DifferentiableAt.comp (g := θ) (f := fun z : ℝ × ℝ => (τ, z)) x hd
        ((differentiableAt_const τ).prodMk differentiableAt_id)).hasFDerivAt
    set M := fderiv ℝ (fun z => θ (τ, z)) x
    have heq := ((hasFDerivAt_bandPoint H τ (θ (τ, x))).comp x hdθ).unique
      ((hasFDerivAt_bandPoint h (δ + τ) x).congr_of_eventuallyEq
        (((Continuous.prodMk_right τ).tendsto x).eventually hev |>.mono fun z hz => hz.2))
    have hM : ∀ v, ((M v).1, bandSpeed H τ (θ (τ, x)).2 * (M v).2) =
        (v.1, bandSpeed h (δ + τ) x.2 * v.2) := fun v => by
      simpa using congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ => T v) heq
    have h₁ := hM (1, 0)
    have h₂ := hM (0, 1)
    simp only [Prod.mk.injEq, mul_zero, mul_one] at h₁ h₂
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simpa using h₁.1
    · simpa [hsτ] using h₁.2
    · simpa using h₂.1
    · rw [Complex.one_re, mul_one, ← h₂.2]
      field_simp
  · filter_upwards [htoτ.eventually hkey] with τ ⟨_, hb⟩
    exact rectanglePoint_eq_of_bandPoint (by rw [hH]; ring) hb

end FloerTheory.RectangleSigns

end
