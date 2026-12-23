/-
The plane as a part of the annulus of a slide of an arc.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.ArcPlane

/-!
# The window of a slide of an arc

A strip about the region between the line and the profile of the model annulus is read as the
plane, the first curve of the slide as the real axis.  Then the second one is the graph of a
function with bounded support below the axis, and the hole of the annulus lies between both.

## Main definitions

* `FurtherProofs.BorderedSlides.slideGate`: the middle of the annulus between both curves.
* `FurtherProofs.BorderedSlides.IsSlideWindow`: a hole and a gate between the axis and a graph.

## Main results

* `FurtherProofs.BorderedSlides.exists_slideWindow`: the coordinates.
-/

open Set Metric
open FloerTheory.BorderedMoves (slideProfile)
open FloerTheory.BorderedUniqueness.Lower (contDiff_slideProfile contDiffOn_mk bentHeight
  bentHeight_sq bentHeight_mem bentHeight_of_ge bentHeight_of_le)
open scoped ContDiff Real

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- The profile is between minus three and two. -/
theorem slideProfile_mem (x : ℝ) : slideProfile x ∈ Icc (-3 : ℝ) 2 := by
  have h := bentHeight_mem 0 (x ^ 2)
  rwa [bentHeight_sq, add_zero, zero_sub, zero_add] at h

/-- Far out the profile is the line. -/
theorem slideProfile_of_le {x : ℝ} (hx : 3 ≤ |x|) : slideProfile x = 2 := by
  have h := bentHeight_of_ge (h := 0) (u := x ^ 2) (by nlinarith [sq_abs x, abs_nonneg x])
  rwa [bentHeight_sq, add_zero, add_zero] at h

/-- In the middle the profile is lowest. -/
theorem slideProfile_of_abs_le {x : ℝ} (hx : |x| ≤ 2) : slideProfile x = -3 := by
  have h := bentHeight_of_le (h := 0) (u := x ^ 2) (by nlinarith [sq_abs x, abs_nonneg x])
  rwa [bentHeight_sq, add_zero, zero_sub] at h

/-- The strip about the region between the profile and the line is in the disc of radius four. -/
theorem norm_lt_four_of_strip {x y : ℝ} (hx : |x| < 16 / 5) (h1 : slideProfile x - 1 / 10 < y)
    (h2 : y < 2 + 1 / 10) : ‖(⟨x, y⟩ : ℂ)‖ < 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [Complex.sq_norm, Complex.normSq_mk]
  have hx2 : x * x = |x| * |x| := (abs_mul_abs_self x).symm
  obtain ⟨h3, -⟩ := slideProfile_mem x
  rcases le_total |x| (5 / 2) with h | h
  · nlinarith [abs_nonneg x]
  · have h5 : slideProfile x = 2 - 5 * Real.smoothTransition (3 - |x|) := by
      have := bentHeight_sq 0 x
      rw [bentHeight, Real.sqrt_sq_eq_abs] at this
      linarith
    have h4 : Real.smoothTransition (3 - |x|) ≤ 1 / 2 :=
      (Real.smoothTransition.monotone (show 3 - |x| ≤ 1 / 2 by linarith)).trans
        (le_of_eq (by
          simp only [Real.smoothTransition]
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul, div_mul_eq_div_div,
            div_right_comm, div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne']))
    nlinarith [abs_nonneg x]

/-- The plane is a strip of the disc of radius four which contains the region
between the profile and the line; one of these is the real axis, the other one a graph below
it. -/
theorem exists_arcWindow (b : Bool) : ∃ (Ψ : OpenPartialHomeomorph ℂ ℂ) (φ : ℝ → ℝ),
    Ψ.source = univ ∧ ContDiff ℝ ∞ Ψ ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧ Ψ.target ⊆ ball 0 4 ∧
    (∀ w : ℂ, |w.re| ≤ 3 → slideProfile w.re ≤ w.im → w.im ≤ 2 → w ∈ Ψ.target) ∧
    ContDiff ℝ ∞ φ ∧ (∀ s, φ s ≤ 0) ∧ (∃ R, ∀ s, R < |s| → φ s = 0) ∧
    ∀ v, ((Ψ v).im = (if b then slideProfile (Ψ v).re else 2) ↔ v.im = 0) ∧
      ((Ψ v).im = (if b then 2 else slideProfile (Ψ v).re) ↔ v.im = φ v.re) ∧
      (slideProfile (Ψ v).re < (Ψ v).im → (Ψ v).im < 2 → φ v.re < v.im ∧ v.im < 0) := by
  have hπ := Real.pi_pos
  set a : ℝ := 32 / 5 / π with ha
  have ha0 : 0 < a := by positivity
  have haπ : a * (π / 2) = 16 / 5 := by rw [ha]; field_simp; norm_num
  set D : ℝ → ℝ := fun x => (2 - slideProfile x) / 2 with hD
  set k : ℝ → ℝ := fun x => 2 / π * (D x + 1 / 10) with hk
  have hD0 : ∀ x, 0 ≤ D x := fun x => by
    have := (slideProfile_mem x).2
    simp only [hD]; linarith
  have hk0 : ∀ x, 0 < k x := fun x => by have := hD0 x; simp only [hk]; positivity
  have hkπ : ∀ x, k x * (π / 2) = D x + 1 / 10 := fun x => by simp only [hk]; field_simp
  have hDk : ∀ x, D x / k x ∈ Ico 0 (π / 2) := fun x =>
    ⟨div_nonneg (hD0 x) (hk0 x).le, by rw [div_lt_iff₀ (hk0 x), mul_comm, hkπ]; linarith⟩
  have hDs : ContDiff ℝ ∞ D := (contDiff_const.sub contDiff_slideProfile).div_const 2
  have hks : ContDiff ℝ ∞ k := contDiff_const.mul (hDs.add contDiff_const)
  set X : ℝ → ℝ := fun s => a * Real.arctan s with hX
  have hXs : ContDiff ℝ ∞ X := contDiff_const.mul Real.contDiff_arctan
  set φ₀ : ℝ → ℝ := fun s => Real.tan (D (X s) / k (X s)) with hφ₀
  have hat : ∀ s, Real.arctan (φ₀ s) = D (X s) / k (X s) := fun s =>
    Real.arctan_tan (by linarith [(hDk (X s)).1]) (hDk (X s)).2
  have hφs : ContDiff ℝ ∞ φ₀ := contDiff_iff_contDiffAt.2 fun s => by
    refine ContDiffAt.comp (g := Real.tan) s (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(hDk (X s)).1], (hDk (X s)).2⟩).ne') ?_
    exact ((hDs.comp hXs).div (hks.comp hXs) fun s => (hk0 _).ne').contDiffAt
  have hφ0 : ∀ s, 0 ≤ φ₀ s := fun s =>
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hDk (X s)).1 (hDk (X s)).2.le
  have hX3 : ∀ s, |X s| < 16 / 5 := fun s => by
    rw [hX, abs_mul, abs_of_pos ha0, ← haπ]
    exact mul_lt_mul_of_pos_left
      (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩) ha0
  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ ε = if b then -1 else 1 :=
    ⟨_, by cases b <;> simp, rfl⟩
  set T : Set ℂ := {w | |w.re| < 16 / 5 ∧ |w.im - (2 - D w.re)| < D w.re + 1 / 10} with hT
  have hTo : IsOpen T := by
    have h1 : Continuous fun w : ℂ => D w.re := hDs.continuous.comp Complex.continuous_re
    exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter (isOpen_lt
      (Complex.continuous_im.sub (continuous_const.sub h1)).abs (h1.add continuous_const))
  set f : ℂ → ℂ := fun v => ⟨X v.re, 2 - D (X v.re) +
    ε * (k (X v.re) * Real.arctan (v.im + φ₀ v.re))⟩ with hf
  set g : ℂ → ℂ := fun w => ⟨Real.tan (w.re / a),
    Real.tan (ε * (w.im - (2 - D w.re)) / k w.re) - φ₀ (Real.tan (w.re / a))⟩ with hg
  have hεabs : |ε| = 1 := by cases b <;> simp [hεb]
  have hangle : ∀ w ∈ T, w.re / a ∈ Ioo (-(π / 2)) (π / 2) ∧
      ε * (w.im - (2 - D w.re)) / k w.re ∈ Ioo (-(π / 2)) (π / 2) := fun w hw => by
    refine ⟨abs_lt.1 ?_, abs_lt.1 ?_⟩
    · rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0, mul_comm, haπ]
      exact hw.1
    · rw [abs_div, abs_of_pos (hk0 _), div_lt_iff₀ (hk0 _), mul_comm (π / 2), hkπ, abs_mul, hεabs,
        one_mul]
      exact hw.2
  have hfT : ∀ v, f v ∈ T := fun v => by
    refine ⟨hX3 v.re, ?_⟩
    simp only [hf, add_sub_cancel_left, abs_mul, hεabs, one_mul, abs_of_pos (hk0 _)]
    rw [← hkπ]
    exact mul_lt_mul_of_pos_left
      (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩) (hk0 _)
  have hgf : ∀ v, g (f v) = v := fun v => by
    have h1 : X v.re / a = Real.arctan v.re := by simp only [hX]; field_simp
    have h2 : ε * (ε * (k (X v.re) * Real.arctan (v.im + φ₀ v.re))) / k (X v.re) =
        Real.arctan (v.im + φ₀ v.re) := by
      rw [← mul_assoc, hε, one_mul, mul_div_cancel_left₀ _ (hk0 _).ne']
    refine Complex.ext ?_ ?_
    · simp only [hg, hf, h1, Real.tan_arctan]
    · simp only [hg, hf, h1, Real.tan_arctan, add_sub_cancel_left, h2, add_sub_cancel_right]
  have hfg : ∀ w ∈ T, f (g w) = w := fun w hw => by
    obtain ⟨h1, h2⟩ := hangle w hw
    have h3 : X (Real.tan (w.re / a)) = w.re := by
      simp only [hX, Real.arctan_tan h1.1 h1.2]; field_simp
    refine Complex.ext h3 ?_
    simp only [hf, hg, h3, sub_add_cancel, Real.arctan_tan h2.1 h2.2]
    rw [mul_div_cancel₀ _ (hk0 _).ne', ← mul_assoc, hε, one_mul, add_sub_cancel]
  have hfs : ContDiff ℝ ∞ f := by
    have hre : ContDiff ℝ ∞ fun v : ℂ => X v.re := hXs.comp Complex.reCLM.contDiff
    refine contDiffOn_univ.1 (contDiffOn_mk hre.contDiffOn (ContDiff.contDiffOn ?_))
    exact (contDiff_const.sub (hDs.comp hre)).add (contDiff_const.mul ((hks.comp hre).mul
      (Real.contDiff_arctan.comp (Complex.imCLM.contDiff.add (hφs.comp Complex.reCLM.contDiff)))))
  have hgs : ContDiffOn ℝ ∞ g T := by
    have htan : ∀ {u : ℂ → ℝ}, ContDiff ℝ ∞ u → (∀ w ∈ T, u w ∈ Ioo (-(π / 2)) (π / 2)) →
        ContDiffOn ℝ ∞ (fun w => Real.tan (u w)) T := fun hu hm w hw =>
      (ContDiffAt.comp (g := Real.tan) w
        (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (hm w hw)).ne')
          hu.contDiffAt).contDiffWithinAt
    have h1 := htan (Complex.reCLM.contDiff.div_const a) fun w hw => (hangle w hw).1
    refine contDiffOn_mk h1 ((htan ?_ fun w hw => (hangle w hw).2).sub (hφs.comp_contDiffOn h1))
    exact (contDiff_const.mul (Complex.imCLM.contDiff.sub (contDiff_const.sub
      (hDs.comp Complex.reCLM.contDiff)))).div (hks.comp Complex.reCLM.contDiff)
        fun w => (hk0 _).ne'
  let Ψ : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := f
      invFun := g
      source := univ
      target := T
      map_source' := fun v _ => hfT v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hgf v
      right_inv' := hfg
      open_source := isOpen_univ
      open_target := hTo
      continuousOn_toFun := hfs.continuous.continuousOn
      continuousOn_invFun := hgs.continuousOn }
  refine ⟨Ψ, fun s => -2 * φ₀ s, rfl, hfs, hgs, fun w hw => ?_, fun w h1 h2 h3 => ?_,
    contDiff_const.mul hφs, fun s => by linarith [hφ0 s], ⟨Real.tan (3 / a), fun s hs => ?_⟩,
    fun v => ?_⟩
  · obtain ⟨h1, h2⟩ := hw
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    simp only [hD] at h3 h4
    exact mem_ball_zero_iff.2 (norm_lt_four_of_strip h1 (by linarith) (by linarith))
  · refine ⟨by linarith, abs_lt.2 ?_⟩
    simp only [hD]
    constructor <;> linarith
  · have h1 : 3 / a < Real.arctan |s| := by
      have h := Real.arctan_strictMono hs
      rwa [Real.arctan_tan] at h
      · have : 0 < 3 / a := by positivity
        linarith
      · rw [div_lt_iff₀ ha0, mul_comm, haπ]; norm_num
    have h2 : 3 ≤ |X s| := by
      have h3 : |X s| = a * Real.arctan |s| := by
        rcases abs_cases s with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h, abs_of_nonneg]
          exact mul_nonneg ha0.le (Real.arctan_nonneg.2 h')
        · rw [h, Real.arctan_neg, abs_of_nonpos]
          · ring
          · exact mul_nonpos_of_nonneg_of_nonpos ha0.le (Real.arctan_lt_zero.2 h').le
      rw [h3]
      rw [div_lt_iff₀ ha0] at h1
      linarith
    simp [hφ₀, hD, slideProfile_of_le h2]
  · have hre : (f v).re = X v.re := rfl
    have him : (f v).im = 2 - D (X v.re) + ε * (k (X v.re) * Real.arctan (v.im + φ₀ v.re)) := rfl
    have hDφ : D (X v.re) = k (X v.re) * Real.arctan (φ₀ v.re) := by
      rw [hat, mul_div_cancel₀ _ (hk0 _).ne']
    have hP : slideProfile (X v.re) = 2 - 2 * D (X v.re) := by simp only [hD]; ring
    have hK := hk0 (X v.re)
    have c1 : ∀ {u w : ℝ}, k (X v.re) * u = k (X v.re) * w ↔ u = w := mul_right_inj' hK.ne'
    have c2 : ∀ {u w : ℝ}, k (X v.re) * u < k (X v.re) * w → u < w :=
      fun h => lt_of_mul_lt_mul_left h hK.le
    have e1 : k (X v.re) * Real.arctan (v.im + φ₀ v.re) = k (X v.re) * Real.arctan (φ₀ v.re) ↔
        v.im = 0 := by
      rw [c1, Real.arctan_injective.eq_iff]
      constructor <;> intro h <;> linarith
    have e2 : k (X v.re) * Real.arctan (v.im + φ₀ v.re) = k (X v.re) * -Real.arctan (φ₀ v.re) ↔
        v.im = -2 * φ₀ v.re := by
      rw [c1, ← Real.arctan_neg, Real.arctan_injective.eq_iff]
      constructor <;> intro h <;> linarith
    have e3 : k (X v.re) * -Real.arctan (φ₀ v.re) < k (X v.re) * Real.arctan (v.im + φ₀ v.re) →
        -2 * φ₀ v.re < v.im := fun h => by
      have h := c2 h
      rw [← Real.arctan_neg, Real.arctan_strictMono.lt_iff_lt] at h
      linarith
    have e4 : k (X v.re) * Real.arctan (v.im + φ₀ v.re) < k (X v.re) * Real.arctan (φ₀ v.re) →
        v.im < 0 := fun h => by
      have h := c2 h
      rw [Real.arctan_strictMono.lt_iff_lt] at h
      linarith
    show ((f v).im = _ ↔ _) ∧ ((f v).im = _ ↔ _) ∧ (_ < (f v).im → (f v).im < 2 → _)
    rw [← e1, ← e2, show (Ψ v).re = X v.re from rfl, him, hP, hDφ]
    cases b
    · simp only [hεb, Bool.false_eq_true, if_false]
      exact ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith,
        fun h h' => ⟨e3 (by linarith), e4 (by linarith)⟩⟩
    · simp only [hεb, if_true]
      exact ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith,
        fun h h' => ⟨e3 (by linarith), e4 (by linarith)⟩⟩

/-- The middle of the annulus of a slide between both curves. -/
def slideGate : Set ℂ := {z | 1 < ‖z‖ ∧ |z.re| < 2 ∧ z.im ∈ Ioo (-3 : ℝ) 2}

/-- A hole `K` with the closed set `A` outside it, and a gate `B` next to the hole.  Both lie
between the real axis and the graph of `φ`, which is below it. -/
structure IsSlideWindow (φ : ℝ → ℝ) (K A B : Set ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  nonpos : ∀ s, φ s ≤ 0
  exists_radius : ∃ R, ∀ s, R < |s| → φ s = 0
  isCompact : IsCompact K
  isPreconnected : IsPreconnected K
  isClosed : IsClosed A
  compl_subset : Kᶜ ⊆ A
  hole : ∀ v ∈ K, φ v.re < v.im ∧ v.im < 0
  disjoint : Disjoint B K
  isBounded : Bornology.IsBounded B
  closure_subset : closure B ⊆ A
  gate : ∀ v ∈ B, φ v.re < v.im ∧ v.im < 0
  edge : ∀ v ∈ closure B, v.im = 0 → φ v.re ≠ 0

/-- **The window of a slide.**  The plane is a strip of the disc of radius four which contains the
region between the profile and the line; one of these is the real axis, the other one a graph below
it, with the unit disc and the gate between them. -/
theorem exists_slideWindow (b : Bool) : ∃ (Ψ : OpenPartialHomeomorph ℂ ℂ) (φ : ℝ → ℝ),
    Ψ.source = univ ∧ ContDiff ℝ ∞ Ψ ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧ Ψ.target ⊆ ball 0 4 ∧
    (∀ w : ℂ, |w.re| ≤ 3 → slideProfile w.re ≤ w.im → w.im ≤ 2 → w ∈ Ψ.target) ∧
    IsSlideWindow φ (Ψ ⁻¹' closedBall 0 1) (Ψ ⁻¹' {z | 1 ≤ ‖z‖}) (Ψ ⁻¹' slideGate) ∧
    ∀ v, ((Ψ v).im = (if b then slideProfile (Ψ v).re else 2) ↔ v.im = 0) ∧
      ((Ψ v).im = (if b then 2 else slideProfile (Ψ v).re) ↔ v.im = φ v.re) := by
  obtain ⟨Ψ, φ, hs, hΨ, hΨ', hball, ht, hφ, hφ0, hφR, h⟩ := exists_arcWindow b
  have hc := hΨ.continuous
  have hpre : ∀ {C : Set ℂ}, C ⊆ Ψ.target → Ψ ⁻¹' C = Ψ.symm '' C := fun {C} hC => by
    refine Subset.antisymm (fun v hv => ⟨Ψ v, hv, Ψ.left_inv (hs ▸ mem_univ v)⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    rwa [mem_preimage, Ψ.right_inv (hC hw)]
  have hdisc : closedBall (0 : ℂ) 1 ⊆ Ψ.target := fun w hw => by
    have hw := mem_closedBall_zero_iff.1 hw
    have h1 := (Complex.abs_re_le_norm w).trans hw
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
    exact ht w (by linarith) (by rw [slideProfile_of_abs_le (by linarith)]; linarith) (by linarith)
  set G : Set ℂ := {z | 1 ≤ ‖z‖ ∧ |z.re| ≤ 2 ∧ z.im ∈ Icc (-3 : ℝ) 2} with hG
  have hGc : IsClosed G := (isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_Icc.preimage Complex.continuous_im))
  have hGt : G ⊆ Ψ.target := fun w hw => ht w (by linarith [hw.2.1])
    (by rw [slideProfile_of_abs_le hw.2.1]; exact hw.2.2.1) hw.2.2.2
  have hsub : slideGate ⊆ G := fun w hw => ⟨hw.1.le, hw.2.1.le, Ioo_subset_Icc_self hw.2.2⟩
  have hcl : closure (Ψ ⁻¹' slideGate) ⊆ Ψ ⁻¹' G :=
    closure_minimal (preimage_mono hsub) (hGc.preimage hc)
  have hGb : IsCompact G := Metric.isCompact_of_isClosed_isBounded hGc
    (isBounded_ball.subset (hGt.trans hball))
  refine ⟨Ψ, φ, hs, hΨ, hΨ', hball, ht, ⟨hφ, hφ0, hφR, ?_, ?_,
    (isClosed_le continuous_const continuous_norm).preimage hc, fun v hv => ?_, fun v hv => ?_,
    ?_, ?_, hcl.trans fun v hv => hv.1, fun v hv => ?_, fun v hv h0 h1 => ?_⟩,
    fun v => ⟨(h v).1, (h v).2.1⟩⟩
  · rw [hpre hdisc]
    exact (isCompact_closedBall 0 1).image_of_continuousOn (hΨ'.continuousOn.mono hdisc)
  · rw [hpre hdisc]
    exact (convex_closedBall 0 1).isPreconnected.image _ (hΨ'.continuousOn.mono hdisc)
  · have hv : ¬ ‖Ψ v‖ ≤ 1 := fun h => hv (mem_closedBall_zero_iff.2 h)
    exact (not_le.1 hv).le
  · have hv := mem_closedBall_zero_iff.1 hv
    have h1 := (Complex.abs_re_le_norm (Ψ v)).trans hv
    have h2 := abs_le.1 ((Complex.abs_im_le_norm (Ψ v)).trans hv)
    exact (h v).2.2 (by rw [slideProfile_of_abs_le (by linarith)]; linarith) (by linarith)
  · exact Set.disjoint_left.2 fun v hv hv' => hv.1.not_ge (mem_closedBall_zero_iff.1 hv')
  · refine Bornology.IsBounded.subset ?_ (subset_closure.trans hcl)
    rw [hpre hGt]
    exact (hGb.image_of_continuousOn (hΨ'.continuousOn.mono hGt)).isBounded
  · exact (h v).2.2 (by rw [slideProfile_of_abs_le hv.2.1.le]; exact hv.2.2.1) hv.2.2.2
  · have h2 := (h v).1.2 h0
    have h3 := (h v).2.1.2 (h0.trans h1.symm)
    have h4 := slideProfile_of_abs_le (hcl hv).2.1
    rw [h2, h4] at h3
    cases b <;> norm_num at h3

end FurtherProofs.BorderedSlides
