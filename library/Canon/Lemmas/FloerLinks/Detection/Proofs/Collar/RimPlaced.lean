/-
Lemmas only: turned and straightened extensions are near the given ones for rims.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimKept
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CircleShift

/-!
# Turned and straightened sheets are near for rims

A small turn multiplies the differential of the imaginary part of a circle valued map by a positive
number where that part is not near one in modulus.  So extensions of a sheet that are turned by a
small angle and then straightened in small tubes round their crossings with lines are near the
given ones in the sense of rims.

## Main results

* `FloerLinks.Lattice.exists_fderiv_im_circleShift`
* `FloerLinks.Lattice.isRimNear_of_straightened`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

/-- **A small turn keeps the rate up to a positive factor.**  On the circle, away from the top and
the bottom, the differential of the imaginary part of a turned map is a positive multiple of that
of the map. -/
theorem exists_fderiv_im_circleShift {s : ℝ} (hs : |s| ≤ 1 / 16) {f : Space → ℂ} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hnorm : ‖f y‖ = 1)
    (htan : fderiv ℝ (fun z => Complex.normSq (f z)) y = 0) (him : |(f y).im| ≤ 3 / 4) :
    ∃ t : ℝ, 0 < t ∧ fderiv ℝ (fun z => (circleShift s (f z)).im) y =
      t • fderiv ℝ (fun z => (f z).im) y := by
  have hsq : (f y).re * (f y).re + (f y).im * (f y).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have him₂ : (f y).im * (f y).im ≤ 9 / 16 := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 him
    nlinarith
  have hre : 5 / 8 < |(f y).re| := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    nlinarith
  have hdre : HasFDerivAt (fun z => (f z).re) (Complex.reCLM.comp (fderiv ℝ f y)) y :=
    Complex.reCLM.hasFDerivAt.comp y hf.hasFDerivAt
  have hdim : HasFDerivAt (fun z => (f z).im) (Complex.imCLM.comp (fderiv ℝ f y)) y :=
    Complex.imCLM.hasFDerivAt.comp y hf.hasFDerivAt
  rcases lt_or_ge (f y).re 0 with hneg | hpos
  · refine ⟨1, one_pos, ?_⟩
    rw [one_smul]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(Complex.continuous_re.continuousAt.comp hf.continuousAt).eventually
      (eventually_le_nhds (show (f y).re < -(1 / 2) by rw [abs_of_neg hneg] at hre; linarith))]
      with z (hz : (f z).re ≤ -(1 / 2))
    rw [circleShift, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  rw [abs_of_nonneg hpos] at hre
  set t := Real.cos s + Real.sin s * (f y).im / (f y).re
  have ht : 0 < t := by
    have h₁ : |Real.sin s * (f y).im / (f y).re| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos (lt_trans (by norm_num) hre), div_le_iff₀ (by linarith)]
      have := mul_le_mul ((Real.abs_sin_le_abs (x := s)).trans hs) him (abs_nonneg _) (by norm_num)
      linarith
    have h₂ : 1 / 2 ≤ Real.cos s := by
      have := Real.one_sub_sq_div_two_le_cos (x := s)
      have h₃ : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 (hs.trans (by norm_num))
      linarith
    linarith [(abs_le.1 h₁).1]
  refine ⟨t, ht, ?_⟩
  have he : (fun z => (circleShift s (f z)).im) =ᶠ[𝓝 y]
      fun z => Real.cos s * (f z).im - Real.sin s * (f z).re := by
    filter_upwards [(Complex.continuous_re.continuousAt.comp hf.continuousAt).eventually
      (lt_mem_nhds (show 0 < (f y).re by linarith))] with z (hz : 0 < (f z).re)
    rw [circleShift_of_re_nonneg s hz.le, ← Complex.ofReal_neg, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  rw [he.fderiv_eq, ((hdim.const_mul (Real.cos s)).fun_sub (hdre.const_mul (Real.sin s))).fderiv,
    hdim.fderiv]
  ext w
  have hperp : (f y).re * (fderiv ℝ f y w).re + (f y).im * (fderiv ℝ f y w).im = 0 := by
    have h₁ : HasFDerivAt (fun z => Complex.normSq (f z))
        ((f y).re • Complex.reCLM.comp (fderiv ℝ f y) + (f y).re • Complex.reCLM.comp
            (fderiv ℝ f y) +
          ((f y).im • Complex.imCLM.comp (fderiv ℝ f y) +
            (f y).im • Complex.imCLM.comp (fderiv ℝ f y))) y := by
      simpa only [← Complex.normSq_apply] using (hdre.fun_mul hdre).fun_add (hdim.fun_mul hdim)
    have h₂ : fderiv ℝ (fun z => Complex.normSq (f z)) y w = 0 := by simp [htan]
    rw [h₁.fderiv] at h₂
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply] at h₂
    linarith
  simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, t]
  field_simp
  linear_combination -(Real.sin s) * hperp

variable {N : ℕ} {L : Layout} {c₀ : Vertex}

/-- **Turned and straightened extensions are near.**  If extensions of a sheet turned by a small
angle are changed only in small tubes round their crossings with lines, along which their rates
keep away from zero, then the changed map is near the sheet for rims. -/
theorem isRimNear_of_straightened (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) {g g' : Space → ℂ}
    {s : ℝ} (hs : |s| ≤ 1 / 32) {G₀ G G' : Vertex → Octant → Space → ℂ}
    (h₀ : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
      IsSectorExtension N L c₀ v o g (G₀ v o))
    (hnorm : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
      ∀ y ∈ sectorBox N L.sheets v o, ‖G₀ v o y‖ = 1)
    (h₁ : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
      IsSectorExtension N L c₀ v o (circleShift s ∘ g) (G v o))
    (h' : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
      IsSectorExtension N L c₀ v o g' (G' v o))
    (htube : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ sectorBox N L.sheets v o, (∀ᶠ z' in 𝓝 z, G' v o z' = G v o z') ∨
        ∃ (r : Plane) (y : Space), y ∈ sectorBox N L.sheets v o ∧ G v o y = 1 ∧
          (∀ n : ℤ, z (axisIndex r) * N ≠ n) ∧
          ‖G' v o z - 1‖ ≤ 1 / 32 ∧ ‖G v o z - 1‖ ≤ 1 / 32 ∧
          c ≤ |fderiv ℝ (fun x => (G' v o x).im) z (EuclideanSpace.single (axisIndex r) 1)| ∧
          ∀ q : Plane, |y (axisIndex q) * N - z (axisIndex q) * N| ≤ 1 / 16 ∧
            (q ≠ r → ∃ n : ℤ, y (axisIndex q) * N = n)) :
    IsRimNear N L c₀ g g' := by
  intro v o hc
  obtain ⟨c, hc0, htube⟩ := htube v o hc
  refine ⟨G' v o, G₀ v o, h' v o hc, h₀ v o hc, c, hc0, fun z hz => ?_⟩
  have hs16 : |s| ≤ 1 / 16 := hs.trans (by norm_num)
  have hs1 : |s| ≤ 1 := hs.trans (by norm_num)
  have hd : ∀ x, DifferentiableAt ℝ (G₀ v o) x := (h₀ v o hc).1.differentiable (by simp)
  have htan : ∀ x ∈ sectorBox N L.sheets v o,
      fderiv ℝ (fun z => Complex.normSq (G₀ v o z)) x = 0 := fun x hx => by
    have h₁ : IsSectorExtension N L c₀ v o (fun _ => (1 : ℝ))
        fun z => Complex.normSq (G₀ v o z) := by
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [Complex.normSq_apply]
        exact ((Complex.reCLM.contDiff.comp (h₀ v o hc).1).mul
          (Complex.reCLM.contDiff.comp (h₀ v o hc).1)).add
            ((Complex.imCLM.contDiff.comp (h₀ v o hc).1).mul
              (Complex.imCLM.contDiff.comp (h₀ v o hc).1))
      · show Complex.normSq (G₀ v o z) = 1
        rw [Complex.normSq_eq_norm_sq, hnorm v o hc z hz.1, one_pow]
    rw [(h₁.eqOn_fderiv hN hac hc ⟨contDiff_const, fun _ _ => rfl⟩).2 hx]
    exact fderiv_const_apply _
  have hshift : |(circleShift s (G₀ v o z)).im - (G₀ v o z).im| ≤ 1 / 32 := by
    have h₁ : ‖circleShift s (G₀ v o z) - G₀ v o z‖ ≤ |s| := by
      rw [circleShift, ← mul_sub_one, norm_mul, hnorm v o hc z hz, one_mul, ← Complex.ofReal_neg]
      refine (norm_exp_mul_I_sub_one_le _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one _)
    simpa using ((Complex.abs_im_le_norm _).trans h₁).trans hs
  have hH : IsSectorExtension N L c₀ v o (circleShift s ∘ g) fun x => circleShift s (G₀ v o x) :=
    ⟨contDiff_circleShift.comp (contDiff_const.prodMk (h₀ v o hc).1),
      fun x hx => congrArg (circleShift s) ((h₀ v o hc).2 hx)⟩
  have hval := ((h₁ v o hc).eqOn_fderiv hN hac hc hH).1
  have him : ∀ {k F : Space → ℂ}, IsSectorExtension N L c₀ v o k F →
      IsSectorExtension N L c₀ v o (fun x => (k x).im) fun x => (F x).im := fun h =>
    ⟨Complex.imCLM.contDiff.comp h.1, fun x hx => congrArg Complex.im (h.2 hx)⟩
  have hder := ((him (h₁ v o hc)).eqOn_fderiv hN hac hc (him hH)).2
  rcases htube z hz with he | ⟨r, y, hy, hy1, hint, hz₁, hz₂, hcr, hq⟩
  · have e := he.self_of_nhds.trans (hval hz)
    refine ⟨by rw [e]; linarith, fun h1 => ⟨z, hz, ?_⟩, .inl ?_⟩
    · by_contra hne
      exact circleShift_ne_neg_one hs1 hne (e.symm.trans h1)
    · by_cases him : |(G₀ v o z).im| ≤ 3 / 4
      · obtain ⟨t, ht, hdt⟩ :=
          exists_fderiv_im_circleShift hs16 (hd z) (hnorm v o hc z hz) (htan z hz) him
        exact ⟨t, ht, fun _ =>
          ((Filter.EventuallyEq.fderiv_eq (he.mono fun x hx => congrArg Complex.im hx)).trans
          (hder hz)).trans hdt⟩
      · exact ⟨1, one_pos, fun h => absurd h him⟩
  have hzi : |(G' v o z).im| ≤ 1 / 32 := by
    simpa using (Complex.abs_im_le_norm _).trans hz₁
  rw [hval hz] at hz₂
  rw [hval hy] at hy1
  have hci : |(circleShift s (G₀ v o z)).im| ≤ 1 / 32 := by
    simpa using (Complex.abs_im_le_norm _).trans hz₂
  have hyim : |(G₀ v o y).im| ≤ 1 / 4 := by
    rw [(circleShift_eq_one_iff hs1).1 hy1, Complex.exp_ofReal_mul_I_im]
    exact (Real.abs_sin_le_abs.trans hs).trans (by norm_num)
  refine ⟨?_, fun h1 => ?_, .inr ⟨r, hint, hzi.trans (by norm_num), hcr, y, hyim, hq⟩⟩
  · obtain ⟨a₁, a₂⟩ := abs_le.1 hshift
    obtain ⟨b₁, b₂⟩ := abs_le.1 hzi
    obtain ⟨c₁, c₂⟩ := abs_le.1 hci
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [h1] at hz₁
    norm_num at hz₁

end FloerLinks.Lattice

end
