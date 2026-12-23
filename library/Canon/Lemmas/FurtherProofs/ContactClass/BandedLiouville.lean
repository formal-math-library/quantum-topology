/-
The Liouville form of the disc with bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedPlane
import Canon.Lemmas.FurtherProofs.ContactClass.SurfaceForm

/-!
# The Liouville form of the disc with bands

The form is a sum of forms with compact support in the charts of the disc and of the bands.  Its
differential does not vanish on the compact part of the surface, and its Liouville field points out
of that part.

* `ContactClass.BandedPlane.exists_isLiouville`: the form exists.
* `ContactClass.BandedPlane.exists_eq_of_nonneg`: the compact part lies well inside the charts.
* `ContactClass.BandedPlane.IsLiouville.extDeriv_ne_zero`: its differential does not vanish.
* `ContactClass.BandedPlane.IsLiouville.apply_pos`: it is positive on the boundary.
-/

open Set Function Filter Complex FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ContactClass

/-- Near the ends of a band the profile does not change. -/
theorem deriv_saddleProfile_of_le {t : ℝ} (h : 1 / 2 ≤ |t|) : deriv saddleProfile t = 0 := by
  have h1 : ∀ t, saddleProfile t ≤ 1 := fun t => by
    have := Real.smoothTransition.le_one (t + 1 / 2)
    rw [saddleProfile]
    exact sub_le_iff_le_add.2 ((two_mul _).trans_le (add_le_add this this))
  rcases le_abs'.1 h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => ?_)
    rw [← neg_neg t, ← neg_neg r, saddleProfile_neg, saddleProfile_neg (-r),
      saddleProfile_of_le (by linarith)]
    exact neg_le_neg (h1 _)
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun r => ?_)
    rw [saddleProfile_of_le h]
    exact h1 r

/-- The profile does not fall. -/
theorem deriv_saddleProfile_nonneg (t : ℝ) : 0 ≤ deriv saddleProfile t :=
  monotone_saddleProfile.deriv_nonneg

/-- In the middle of a band the profile rises at least as fast as the height. -/
theorem one_le_deriv_saddleProfile_zero : 1 ≤ deriv saddleProfile 0 := by
  have h0 : saddleProfile 0 = 0 := by
    have := saddleProfile_neg 0
    rw [neg_zero] at this
    linarith
  have hs := (contDiff_saddleProfile.differentiable (by simp) 0).hasDerivAt
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hs).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => (mem_Ioi.1 ht).ne'))) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [slope_def_field, h0, sub_zero, sub_zero, one_le_div ht.1]
  exact le_saddleProfile ht.1.le ht.2.le

/-- A smooth step from zero to one between heights. -/
def heightStep (t : ℝ) : ℝ := Real.smoothTransition ((t - 1 / 10) * (5 / 2))

/-- The step is smooth. -/
theorem contDiff_heightStep : ContDiff ℝ ∞ heightStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

/-- The step is zero at small heights. -/
theorem heightStep_of_le {t : ℝ} (h : t ≤ 1 / 10) : heightStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by norm_num))

/-- The step is one from the height `1 / 2` on. -/
theorem heightStep_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : heightStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The coefficient of the angle in a band, less that of the part of the form in the disc. -/
def bandCoefficient (t : ℝ) : ℝ :=
  5 * saddleProfile t - t - ((5 - t) * heightStep t - (5 + t) * heightStep (-t))

/-- The coefficient is smooth. -/
theorem contDiff_bandCoefficient : ContDiff ℝ ∞ bandCoefficient :=
  ((contDiff_const.mul contDiff_saddleProfile).sub contDiff_id).sub
    (((contDiff_const.sub contDiff_id).mul contDiff_heightStep).sub
      ((contDiff_const.add contDiff_id).mul (contDiff_heightStep.comp contDiff_neg)))

/-- The coefficient vanishes near the ends of a band. -/
theorem bandCoefficient_of_le {t : ℝ} (h : 1 / 2 ≤ |t|) : bandCoefficient t = 0 := by
  rcases le_abs'.1 h with h | h
  · have h1 := saddleProfile_neg t
    rw [saddleProfile_of_le (by linarith)] at h1
    rw [bandCoefficient, show saddleProfile t = -1 by linarith, heightStep_of_ge (t := -t)
      (by linarith),
      heightStep_of_le (t := t) (by linarith)]
    ring
  · rw [bandCoefficient, saddleProfile_of_le h, heightStep_of_ge h,
      heightStep_of_le (t := -t) (by linarith)]
    ring

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}

/-- The form `r² dφ` of the disc in the coordinates of a band. -/
theorem exists_hasFDerivAt_gluePoint_apply (i : Fin d) {z : ℂ} (hz : z ∈ band d) (h0 : z.im ≠ 0) :
    normSq (gluePoint e i z) = 5 - |z.im| ∧ ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (gluePoint e i) L z ∧
      ∀ v, heightStep |z.im| *
        ((gluePoint e i z).re * (L v).im - (gluePoint e i z).im * (L v).re) =
          ((5 - z.im) * heightStep z.im - (5 + z.im) * heightStep (-z.im)) * v.re := by
  have h1 := abs_lt.1 hz.2
  have key : ∀ {j : ℕ} {w : ℂ}, w.im < 5 → ∀ (r : ℝ) (v : ℂ),
      (endMap d j w).re * (endMap d j w * ((r * v.im : ℝ) + I * (v.re : ℝ))).im -
        (endMap d j w).im * (endMap d j w * ((r * v.im : ℝ) + I * (v.re : ℝ))).re =
          (5 - w.im) * v.re := fun {j w} hw r v => by
    rw [← normSq_endMap (d := d) (j := j) hw, normSq_apply]
    simp
    ring
  have hL : ∀ (E : ℂ) (r : ℝ) (v : ℂ), (E • (r • ofRealCLM.comp imCLM + I • ofRealCLM.comp reCLM) :
      ℂ →L[ℝ] ℂ) v = E * ((r * v.im : ℝ) + I * (v.re : ℝ)) := fun E r v => by simp [mul_add]
  rcases h0.lt_or_gt with h | h
  · have hev : gluePoint e i =ᶠ[𝓝 z] fun w => endMap d (e (i, false)) (-w) := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
      exact if_neg (not_lt.2 (le_of_lt hw))
    have hlt : (-z).im < 5 := by simp only [neg_im]; linarith
    rw [hev.self_of_nhds, abs_of_neg h]
    refine ⟨normSq_endMap hlt, _, ((hasFDerivAt_endMap hlt).comp z
      (hasFDerivAt_id z).neg).congr_of_eventuallyEq hev, fun v => ?_⟩
    rw [heightStep_of_le (t := z.im) (by linarith)]
    rw [ContinuousLinearMap.comp_apply, hL, show (-ContinuousLinearMap.id ℝ ℂ) v = -v from rfl,
      key hlt, neg_im, neg_re]
    ring
  · have hev : gluePoint e i =ᶠ[𝓝 z] endMap d (e (i, true)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
      exact if_pos hw
    have hlt : z.im < 5 := by linarith
    rw [hev.self_of_nhds, abs_of_pos h]
    refine ⟨normSq_endMap hlt, _, (hasFDerivAt_endMap hlt).congr_of_eventuallyEq hev, fun v => ?_⟩
    rw [heightStep_of_le (t := -z.im) (by linarith)]
    rw [hL, key hlt]
    ring

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- The Liouville form of the disc with bands exists. -/
theorem BandedPlane.exists_isLiouville (B : BandedPlane e Y) : ∃ lam, B.IsLiouville lam := by
  have hsq : ContDiff ℝ ∞ fun ζ : ℂ => heightStep (5 - normSq ζ) :=
    contDiff_heightStep.comp (contDiff_const.sub contDiff_normSq)
  obtain ⟨lam, hl, hlc, hl0⟩ := exists_isSmoothForm_apply_eq (c := B.disc)
    (U := {ζ | normSq ζ < 5}) (K := {ζ | normSq ζ ≤ 49 / 10})
    (isOpen_lt continuous_normSq continuous_const) B.injOn_disc B.isLocalDiffeomorphAt_disc
    ((isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      (isClosed_le continuous_normSq continuous_const) fun ζ hζ => by
        rw [mem_ofPred_eq, normSq_eq_norm_sq] at hζ
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg ζ])
    (fun ζ hζ => lt_of_le_of_lt (mem_ofPred.1 hζ) (by norm_num))
    (a := fun ζ => -(heightStep (5 - normSq ζ) * ζ.im))
    (b := fun ζ => heightStep (5 - normSq ζ) * ζ.re)
    (hsq.mul imCLM.contDiff).neg.contDiffOn (hsq.mul reCLM.contDiff).contDiffOn fun ζ _ hζ => by
      rw [mem_ofPred_eq, not_le] at hζ
      rw [heightStep_of_le (by linarith)]
      simp
  let η : ℂ → ℝ := fun z => Real.smoothTransition (4 * Real.cos (2 * d * z.re) + 3)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff))).add contDiff_const)
  have hs' : ContDiff ℝ ∞ (deriv saddleProfile) :=
    (contDiff_infty_iff_deriv.1 contDiff_saddleProfile).2
  have hband : ∀ i : Fin d, ∃ μ : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 2) μ ∧ (∀ z ∈ band d, ∀ v : ℂ,
        μ (B.strip i z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i) z v] =
          η z * bandCoefficient z.im * v.re + η z * (5 * deriv saddleProfile z.im * z.re) * v.im) ∧
      ∀ y ∉ B.strip i '' band d, μ y = 0 := fun i => by
    have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
    refine exists_isSmoothForm_apply_eq (isOpen_band d)
      (fun z hz w hw h => (B.eq_of_strip_eq i i z hz w hw h).2) (B.isLocalDiffeomorphAt_strip i)
      (K := {z | |z.re| ≤ π / (2 * d) ∧ -3 / 4 ≤ Real.cos (2 * d * z.re) ∧ |z.im| ≤ 1 / 2}) ?_ ?_
      (hη.mul (contDiff_bandCoefficient.comp imCLM.contDiff)).contDiffOn
      (hη.mul ((contDiff_const.mul (hs'.comp imCLM.contDiff)).mul reCLM.contDiff)).contDiffOn
      fun z hz h => ?_
    · refine (isCompact_closedBall (0 : ℂ) (π / (2 * d) + 1 / 2)).of_isClosed_subset
        ((isClosed_le continuous_re.abs continuous_const).inter ((isClosed_le continuous_const
          (Real.continuous_cos.comp (continuous_const.mul continuous_re))).inter
            (isClosed_le continuous_im.abs continuous_const))) fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      exact (norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 hz.2.2)
    · refine fun z hz => ⟨hz.1.lt_of_ne fun h => ?_, hz.2.2.trans_lt (by norm_num)⟩
      have h1 : Real.cos (2 * d * z.re) = -1 := by
        rw [← Real.cos_abs, abs_mul, h, abs_of_pos (by positivity),
          mul_div_cancel₀ _ (by positivity), Real.cos_pi]
      exact hz.2.1.not_gt (h1.trans_lt (by norm_num))
    · by_cases h1 : -3 / 4 ≤ Real.cos (2 * d * z.re)
      · have h2 : 1 / 2 ≤ |z.im| := (not_le.1 fun h2 => h ⟨hz.1.le, h1, h2⟩).le
        rw [bandCoefficient_of_le h2, deriv_saddleProfile_of_le h2]
        simp
      · rw [show η z = 0 from Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h1])]
        simp
  choose μ hμ hμc hμ0 using hband
  have hadd : ∀ (y : Y) (w : TangentSpace (𝓡 2) y),
      (lam + ∑ i, μ i) y ![w] = lam y ![w] + ∑ i, μ i y ![w] := fun y w => by
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, Finset.sum_apply,
      ContinuousAlternatingMap.sum_apply]
  have hpoint : ∀ (β : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) {y y' : Y}, y = y' →
      ∀ w : EuclideanSpace ℝ (Fin 2), β y ![w] = β y' ![w] := by
    rintro β y _ rfl w
    rfl
  refine ⟨lam + ∑ i, μ i, hl.add (Finset.sum_induction _ (Manifold.IsSmoothForm (𝓡 2))
    (fun _ _ => Manifold.IsSmoothForm.add) Manifold.isSmoothForm_zero fun i _ => hμ i), ?_, ?_⟩
  · intro ζ hζ v
    have hζ5 : normSq ζ < 5 := hζ.trans_lt (by norm_num)
    have hsum : ∀ i, μ i (B.disc ζ) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc ζ v] = 0 := fun i => by
      by_cases h : B.disc ζ ∈ B.strip i '' band d
      · obtain ⟨z, hz, hzζ⟩ := h
        obtain ⟨h0, hg⟩ := (B.disc_eq_strip_iff ζ hζ5 i z hz).1 hzζ.symm
        have him : 1 / 2 ≤ |z.im| := by
          have := (exists_hasFDerivAt_gluePoint_apply (e := e) i hz h0).1
          rw [hg] at this
          linarith
        obtain ⟨w, hw⟩ := (B.isLocalDiffeomorphAt_strip i z hz).bijective_mfderiv (by simp) |>.2
          (show TangentSpace (𝓡 2) (B.strip i z) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc ζ v)
        have h1 := hμc i z hz w
        rw [bandCoefficient_of_le him, deriv_saddleProfile_of_le him, hw] at h1
        refine (hpoint (μ i) hzζ.symm _).trans (h1.trans ?_)
        ring
      · rw [hμ0 i _ h]
        rfl
    rw [hadd, hlc ζ hζ5, heightStep_of_ge (by linarith), Finset.sum_eq_zero fun i _ => hsum i]
    ring
  · intro i z hz hcos v
    have hη1 : η z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hdisc : lam (B.strip i z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i) z v] =
        ((5 - z.im) * heightStep z.im - (5 + z.im) * heightStep (-z.im)) * v.re := by
      by_cases h0 : z.im = 0
      · rw [hl0, h0, neg_zero, heightStep_of_le (by norm_num)]
        · simp
        · rintro ⟨ζ, hζ, h⟩
          exact ((B.disc_eq_strip_iff ζ hζ i z hz).1 h).1 h0
      · obtain ⟨hn, L, hL, hLv⟩ := exists_hasFDerivAt_gluePoint_apply (e := e) i hz h0
        have hg5 : ∀ w ∈ band d, w.im ≠ 0 → normSq (gluePoint e i w) < 5 := fun w hw h =>
          normSq_gluePoint_lt e i hw h
        have hev : B.strip i =ᶠ[𝓝 z] B.disc ∘ gluePoint e i := by
          filter_upwards [(isOpen_band d).mem_nhds hz, (isOpen_ne_fun continuous_im
            continuous_const).mem_nhds h0] with w hw hw0
          exact ((B.disc_eq_strip_iff _ (hg5 w hw hw0) i w hw).2 ⟨hw0, rfl⟩).symm
        have h1 := mfderiv_comp_apply z ((B.isLocalDiffeomorphAt_disc _ (hg5 z hz
          h0)).contMDiffAt.mdifferentiableAt (by simp)) hL.differentiableAt.mdifferentiableAt v
        rw [← hev.mfderiv_eq, mfderiv_eq_fderiv, hL.fderiv] at h1
        rw [← hLv v]
        refine (congrArg (fun w => lam (B.strip i z) ![w]) h1).trans
          ((hpoint lam hev.self_of_nhds _).trans ((hlc _ (hg5 z hz h0) (L v)).trans ?_))
        rw [hn, sub_sub_cancel]
        ring
    rw [hadd, hdisc, Finset.sum_eq_single i, hμc i z hz, hη1, bandCoefficient]
    · ring
    · intro j _ hj
      rw [hμ0 j]
      · rfl
      · rintro ⟨w, hw, h⟩
        exact hj (B.eq_of_strip_eq j i w hw z hz h).1
    · exact fun h => absurd (Finset.mem_univ i) h

omit [T2Space Y] [IsManifold (𝓡 2) ∞ Y] in
/-- The ends of the bands lie in different directions. -/
theorem BandedPlane.injective (B : BandedPlane e Y) : Injective e := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
  let w : Bool → ℂ := fun b => if b then ⟨0, 1 / 2⟩ else -⟨0, 1 / 2⟩
  have hw : ∀ b, w b ∈ band d ∧ (w b).im ≠ 0 := fun b => by
    have : 0 < π / (2 * d) := by positivity
    cases b <;> simp [w, band, this, abs_of_pos] <;> norm_num
  have hg : ∀ i b, gluePoint e i (w b) = endMap d (e (i, b)) ⟨0, 1 / 2⟩ := fun i b => by
    cases b <;> simp [w, gluePoint]
  have h1 : ∀ i b, B.disc (endMap d (e (i, b)) ⟨0, 1 / 2⟩) = B.strip i (w b) := fun i b =>
    (B.disc_eq_strip_iff _ (by rw [← hg]; exact normSq_gluePoint_lt e i (hw b).1 (hw b).2) i _
      (hw b).1).2 ⟨(hw b).2, hg i b⟩
  obtain ⟨rfl, h2⟩ := B.eq_of_strip_eq i j (w b) (hw b).1 (w b') (hw b').1
    ((h1 i b).symm.trans (h ▸ h1 j b'))
  cases b <;> cases b' <;> simp [w, Complex.ext_iff] at h2 ⊢ <;> norm_num at h2

omit [T2Space Y] [IsManifold (𝓡 2) ∞ Y] in
/-- The points of the compact part lie well inside the charts. -/
theorem BandedPlane.exists_eq_of_nonneg (B : BandedPlane e Y) {y : Y} (hy : 0 ≤ B.height y) :
    (∃ ζ, normSq ζ < 9 / 2 ∧ B.disc ζ = y) ∨
      ∃ i, ∃ z ∈ band d, -1 / 2 < Real.cos (2 * d * z.re) ∧ B.strip i z = y := by
  rcases B.exists_eq y with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, rfl⟩
  · rcases lt_or_ge (normSq ζ) (9 / 2) with h | h
    · exact Or.inl ⟨ζ, h, rfl⟩
    right
    rw [B.height_disc ζ hζ, profile, denom_of_four_le (le_trans (by norm_num) h)] at hy
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lobes] at hy
      nlinarith
    have hn : 0 < normSq ζ ^ d := by positivity
    have hlobes : -(normSq ζ ^ d) < lobes d ζ := by
      have h1 : -1 < lobes d ζ / normSq ζ ^ d := by nlinarith
      rw [lt_div_iff₀ hn] at h1
      linarith
    have hslit : ζ ^ (2 * d) ∈ slitPlane := by
      rw [lobes, if_neg hd.ne', sub_zero] at hlobes
      by_contra h1
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h1
      have h2 : normSq (ζ ^ (2 * d)) = (normSq ζ ^ d) ^ 2 := by
        rw [map_pow, mul_comm, pow_mul]
      rw [normSq_apply, h1.2, mul_zero, add_zero] at h2
      nlinarith [h1.1]
    obtain ⟨j, hj, z, hre, him, hz⟩ := exists_endMap_eq hd hslit
    obtain ⟨⟨i, b⟩, hib⟩ := ((Fintype.bijective_iff_injective_and_card e).2
      ⟨B.injective, by simp [mul_comm]⟩).2 ⟨j, hj⟩
    have hzb : z ∈ band d := ⟨hre, by rw [him, abs_of_pos (sub_pos.2 hζ)]; linarith⟩
    have hcos : -1 / 2 < Real.cos (2 * d * z.re) := by
      have h1 := lobes_endMap (j := j) hd (z := z)
          (him.trans_lt (sub_lt_self _ (lt_of_lt_of_le (by norm_num) h)))
      rw [hz, him, sub_sub_cancel] at h1
      rw [h1, mul_div_cancel_left₀ _ hn.ne'] at hy
      nlinarith
    have him0 : 0 < z.im := (sub_pos.2 hζ).trans_eq him.symm
    cases b
    · refine ⟨i, -z, neg_mem_band hzb, by rwa [neg_re, mul_neg, Real.cos_neg], ?_⟩
      refine ((B.disc_eq_strip_iff ζ hζ i (-z) (neg_mem_band hzb)).2 ⟨?_, ?_⟩).symm
      · simpa using him0.ne'
      · rw [gluePoint, if_neg (by rw [neg_im]; exact
          (neg_nonpos.2 ((sub_nonneg.2 hζ.le).trans_eq him.symm)).not_gt), neg_neg, hib, hz]
    · refine ⟨i, z, hzb, hcos, ((B.disc_eq_strip_iff ζ hζ i z hzb).2 ⟨him0.ne', ?_⟩).symm⟩
      rw [gluePoint, if_pos him0, hib, hz]
  · refine Or.inr ⟨i, z, hz, ?_, rfl⟩
    rw [B.height_strip i z hz, bandProfile] at hy
    have := abs_lt.1 hz.2
    nlinarith

namespace BandedPlane.IsLiouville

variable {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  (h : B.IsLiouville lam)

omit [T2Space Y] in
include h in
/-- The differential of the Liouville form in the disc. -/
theorem extDeriv_disc {ζ : ℂ} (hζ : normSq ζ < 9 / 2) (u v : ℂ) :
    Manifold.extDeriv (𝓡 2) lam (B.disc ζ) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc ζ u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc ζ v] = 2 * (u.re * v.im - u.im * v.re) := by
  have hev : ∀ᶠ w in 𝓝 ζ, normSq w < 9 / 2 :=
    (isOpen_lt continuous_normSq continuous_const).mem_nhds hζ
  have h1 := extDeriv_apply_of_eventually (a := fun w => -w.im) (b := fun w => w.re)
    (hev.mono fun w hw => (B.isLocalDiffeomorphAt_disc w (hw.trans_le (by norm_num))).contMDiffAt)
        h.isSmoothForm
    imCLM.contDiff.neg reCLM.contDiff (hev.mono fun w hw v => by
      rw [h.apply_disc w hw.le]
      ring) u v
  have h2 : fderiv ℝ (fun w : ℂ => w.re) ζ = reCLM := reCLM.fderiv
  have h3 : fderiv ℝ (fun w : ℂ => -w.im) ζ = -imCLM := (-imCLM).fderiv
  rw [h1, h2, h3, neg_apply, reCLM_apply, imCLM_apply, one_re, I_im]
  norm_num

omit [T2Space Y] in
include h in
/-- The differential of the Liouville form in the bands. -/
theorem extDeriv_strip (i : Fin d) {z : ℂ} (hz : z ∈ band d)
    (hcos : -1 / 2 < Real.cos (2 * d * z.re)) (u v : ℂ) :
    Manifold.extDeriv (𝓡 2) lam (B.strip i z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i) z u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i) z v] = u.re * v.im - u.im * v.re := by
  have hev : ∀ᶠ w in 𝓝 z, w ∈ band d ∧ -1 / 2 < Real.cos (2 * d * w.re) :=
    ((isOpen_band d).inter (isOpen_lt continuous_const
      (Real.continuous_cos.comp (continuous_const.mul continuous_re)))).mem_nhds ⟨hz, hcos⟩
  have hs' : ContDiff ℝ ∞ (deriv saddleProfile) :=
    (contDiff_infty_iff_deriv.1 contDiff_saddleProfile).2
  have hs : HasDerivAt saddleProfile (deriv saddleProfile z.im) z.im :=
    (contDiff_saddleProfile.differentiable (by simp) _).hasDerivAt
  have hs2 : HasDerivAt (deriv saddleProfile) (deriv (deriv saddleProfile) z.im) z.im :=
    (hs'.differentiable (by simp) _).hasDerivAt
  have h1 := extDeriv_apply_of_eventually (a := fun w => 5 * saddleProfile w.im - w.im)
    (b := fun w => 5 * deriv saddleProfile w.im * w.re)
    (hev.mono fun w hw => (B.isLocalDiffeomorphAt_strip i w hw.1).contMDiffAt) h.isSmoothForm
    ((contDiff_const.mul (contDiff_saddleProfile.comp imCLM.contDiff)).sub imCLM.contDiff)
    ((contDiff_const.mul (hs'.comp imCLM.contDiff)).mul reCLM.contDiff)
    (hev.mono fun w hw v => h.apply_strip i w hw.1 hw.2 v) u v
  have h2 := (((hs2.comp_hasFDerivAt z (imCLM.hasFDerivAt (x := z))).const_mul 5).mul
    (reCLM.hasFDerivAt (x := z))).fderiv
  have h3 := (((hs.comp_hasFDerivAt z (imCLM.hasFDerivAt (x := z))).const_mul 5).sub
    (imCLM.hasFDerivAt (x := z))).fderiv
  refine h1.trans ?_
  have h4 : fderiv ℝ (fun w : ℂ => 5 * deriv saddleProfile w.im * w.re) z 1 =
      5 * deriv saddleProfile z.im := by
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h2).trans ?_
    simp
  have h5 : fderiv ℝ (fun w : ℂ => 5 * saddleProfile w.im - w.im) z I =
      5 * deriv saddleProfile z.im - 1 := by
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3).trans ?_
    simp
  rw [h4, h5]
  ring

omit [T2Space Y] in
include h in
/-- The differential of the Liouville form does not vanish on the compact part. -/
theorem extDeriv_ne_zero {y : Y} (hy : 0 ≤ B.height y) : Manifold.extDeriv (𝓡 2) lam y ≠ 0 := by
  intro h0
  rcases B.exists_eq_of_nonneg hy with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, hcos, rfl⟩
  · have h1 := h.extDeriv_disc hζ 1 I
    rw [h0] at h1
    simp at h1
  · have h1 := h.extDeriv_strip i hz hcos 1 I
    rw [h0] at h1
    simp at h1

omit [T2Space Y] in
include h in
/-- The Liouville form is positive on the boundary of the compact part: its Liouville field points
outward there. -/
theorem apply_pos {y : Y} (hy : B.height y = 0) {n τ : TangentSpace (𝓡 2) y}
    (hn : (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) B.height y n) < 0)
    (hτ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) B.height y τ = 0)
    (hnτ : 0 < Manifold.extDeriv (𝓡 2) lam y ![n, τ]) : 0 < lam y ![τ] := by
  have hH : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) B.height y :=
    B.contMDiff_height.mdifferentiable (by simp) y
  rcases B.exists_eq_of_nonneg hy.ge with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, hcos, rfl⟩
  · rw [B.height_disc ζ (hζ.trans_le (by norm_num))] at hy
    refine apply_pos_of_field (X := (1 / 2 : ℝ) • ζ) (g := profile d)
      (B.isLocalDiffeomorphAt_disc ζ (by linarith)) hH ?_ ?_ two_pos (fun v => ?_)
      (h.extDeriv_disc hζ) hn hτ hnτ
    · exact eventually_of_mem ((isOpen_lt continuous_normSq continuous_const).mem_nhds
        (show normSq ζ < 5 from hζ.trans_le (by norm_num))) B.height_disc
    · rw [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (by norm_num) (exists_deriv_profile_neg
          (hζ.trans_le (by norm_num)) hy).2
    · rw [h.apply_disc ζ hζ.le, real_smul, re_ofReal_mul, im_ofReal_mul]
      ring
  · rw [B.height_strip i z hz] at hy
    refine apply_pos_of_field (g := bandProfile d)
      (X := ⟨5 * deriv saddleProfile z.im * z.re, z.im - 5 * saddleProfile z.im⟩)
      (B.isLocalDiffeomorphAt_strip i z hz) hH ?_ ?_ one_pos (fun v => ?_)
      (fun u v => (h.extDeriv_strip i hz hcos u v).trans (one_mul _).symm) hn hτ hnτ
    · exact eventually_of_mem ((isOpen_band d).mem_nhds hz) (B.height_strip i)
    · have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
      have h1 : HasFDerivAt (bandProfile d)
          ((-Real.sin (2 * d * z.re)) • ((2 * d : ℝ) • reCLM) + ((1 / 2 : ℝ) * (2 * z.im)) • imCLM)
          z := by
        refine (((reCLM.hasFDerivAt (x := z)).const_mul (2 * d : ℝ)).cos.add
          (((imCLM.hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [bandProfile]; ring)
        ext v
        simp
        ring
      have hz1 := abs_lt.1 hz.1
      have hz2 := abs_lt.1 hz.2
      rw [lt_div_iff₀ (by positivity), ← neg_div, div_lt_iff₀ (by positivity)] at hz1
      have h2 : 0 < Real.sin (2 * d * z.re) * z.re := by
        rcases lt_trichotomy z.re 0 with h | h | h
        · exact mul_pos_of_neg_of_neg
            (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by linarith)) h
        · rw [bandProfile, h, mul_zero, Real.cos_zero] at hy
          nlinarith [sq_nonneg z.im]
        · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) h
      have h3 : z.im * (z.im - 5 * saddleProfile z.im) ≤ -4 * z.im ^ 2 := by
        rcases le_total 0 z.im with h | h
        · nlinarith [le_saddleProfile h hz2.2.le]
        · have h4 := le_saddleProfile (neg_nonneg.2 h) (neg_le.2 hz2.1.le)
          rw [saddleProfile_neg] at h4
          nlinarith
      have h4 : 0 < deriv saddleProfile z.im ∨ 0 < z.im ^ 2 := by
        rcases eq_or_ne z.im 0 with h | h
        · rw [h]
          exact Or.inl (zero_lt_one.trans_le one_le_deriv_saddleProfile_zero)
        · exact Or.inr (by positivity)
      have h5 := mul_nonneg (mul_nonneg hd.le h2.le) (deriv_saddleProfile_nonneg z.im)
      rw [h1.fderiv]
      change -Real.sin (2 * d * z.re) * (2 * d * (5 * deriv saddleProfile z.im * z.re)) +
        1 / 2 * (2 * z.im) * (z.im - 5 * saddleProfile z.im) < 0
      rcases h4 with h4 | h4
      · nlinarith [mul_pos (mul_pos hd h2) h4, sq_nonneg z.im]
      · nlinarith
    · rw [h.apply_strip i z hz hcos]
      ring

end BandedPlane.IsLiouville

end ContactClass
