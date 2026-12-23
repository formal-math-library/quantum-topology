/-
Discs move along cylinders near their ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderExponent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NearJets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTarget

/-!
# Dilations about the punctures of discs

Near a puncture a disc tends to a cylinder, and at the scale of the distance its derivatives do so
too.  If the velocity of scaling solves the linearised equation, it is there a combination of the
velocity of translation and that of the scaling of covectors, up to exponentially small terms.  The
limits of these velocities determine the coefficients.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.exists_tendsto`: discs and their derivatives near a
  puncture.
* `KnotContact.FramedTarget.IsTame.exists_tendsto_inverse`: frames at short and at long covectors.
* `KnotContact.Compactness.IsEndDisc.isExpDecaying_dilation`: the velocities of dilations.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {T : Target}
  {c : ν} {w : ℂ → Phase} {κ : ℝ} {F : FramedTarget} {k : ℕ} {b : Fin k → ℝ} {r : Vec}

/-- **Discs near a puncture.**  At small scales and with scaled covectors a disc tends to the
cylinder at the puncture, with its derivative. -/
theorem Compactness.HasCylinderEnds.exists_tendsto {Z : Finset ℝ} {e : ℝ → ν}
    (hw : HasCylinderEnds T L R V Z c e w) (hV : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {a : ℝ}
    (ha : a ∈ Z) (hκ : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e a) (t * z) = scaleFibre (t ^ κ) (V.map (e a) z)) :
    ∃ y₀ : Phase, y₀.2 ≠ 0 ∧ ∀ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n => scaleFibre (ρ n ^ κ)⁻¹ (w (a + ρ n))) atTop (𝓝 y₀) ∧
        Tendsto (fun n => scaleFibre (ρ n ^ κ)⁻¹ (ρ n • fderivWithin ℝ w upperHalf (a + ρ n) 1))
          atTop (𝓝 (0, κ • y₀.2)) := by
  obtain ⟨s, hs, hlim⟩ := hw.ends a ha
  obtain ⟨T₀, -, hV₀, -⟩ := hV.isBoundedCurve (e a)
  set W : ℂ → Phase := fun z => scaleFibre s (V.map (e a) z)
  have hsub : ball (1 : ℂ) 1 ⊆ {0}ᶜ := fun z hz h0 => by
    rw [mem_singleton_iff.1 h0] at hz
    simp at hz
  have hWs : ContDiffOn ℝ ∞ W (ball 1 1 ∩ upperHalf) := (fibreScaling s).contDiff.comp_contDiffOn
    (hV₀.contDiffOn.mono (inter_subset_inter_left _ hsub))
  have hW0 : MapsTo W (ball 1 1 ∩ upperHalf) punctured := fun z hz =>
    smul_ne_zero hs.ne' (hV₀.mapsTo ⟨hsub hz.1, hz.2⟩)
  have h1 : (1 : ℂ) ∈ ball (1 : ℂ) 1 ∩ upperHalf := ⟨mem_ball_self one_pos, by simp [upperHalf]⟩
  refine ⟨W 1, hW0 h1, fun ρ hρ hρ0 => ?_⟩
  have hρκ : ∀ n, 0 < (ρ n ^ κ)⁻¹ := fun n => inv_pos.2 (Real.rpow_pos_of_pos (hρ n) κ)
  have him : ∀ n, ∀ ζ ∈ upperHalf, (a + ρ n * ζ : ℂ) ∈ upperHalf := fun n ζ hζ =>
    (mul_nonneg (hρ n).le hζ).trans_eq (im_affine a _ _).symm
  have hne : ∀ n, ∀ ζ ∈ ball (1 : ℂ) 1, (a + ρ n * ζ : ℂ) ≠ a := fun n ζ hζ h => hsub hζ
    ((mul_eq_zero.1 (add_eq_left.1 h)).resolve_left (Complex.ofReal_ne_zero.2 (hρ n).ne'))
  -- near the puncture there is no other one
  have hZ : ∀ᶠ n in atTop, ∀ ζ ∈ ball (1 : ℂ) 1, ∀ a' ∈ Z, (a + ρ n * ζ : ℂ) ≠ a' := by
    have h2 : ∀ᶠ z : ℂ in 𝓝 (a : ℂ), ∀ a' ∈ Z, a' ≠ a → z ≠ (a' : ℂ) := (Finset.eventually_all Z).2
      fun a' _ => eventually_imp_distrib_left.2 fun h =>
        isOpen_ne.mem_nhds (Complex.ofReal_injective.ne h.symm)
    obtain ⟨t, ht, h2⟩ := Metric.eventually_nhds_iff_ball.1 h2
    filter_upwards [hρ0.eventually_lt_const (half_pos ht)] with n hn ζ hζ a' ha' h3
    rcases eq_or_ne a' a with rfl | h4
    · exact hne n ζ hζ h3
    · refine h2 _ ?_ a' ha' h4 h3
      have h5 := norm_sub_norm_le ζ 1
      rw [norm_one] at h5
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (hρ n).le]
      nlinarith [mem_ball_iff_norm.1 hζ, hρ n]
  -- the disc in coordinates of the scale `ρ n`
  set u : ℕ → ℂ → Phase := fun n ζ => scaleFibre (ρ n ^ κ)⁻¹ (w (a + ρ n * ζ))
  have hcurve : ∀ n, IsCurve (T.scale ((ρ n ^ κ)⁻¹)⁻¹).acs L upperHalf
      ((fun z : ℂ => a + ρ n * z) ⁻¹' {z | ∀ a' ∈ Z, z ≠ (a' : ℂ)}) (u n) := fun n =>
    (hw.toIsBoundedCurve.comp_affine hV.isFamily hV.isLagrangianCone hT (hρ n) a (hρκ n)).toIsCurve
  have hsm : TendstoSmoothlyOn upperHalf (ball 1 1) u W := by
    refine hV.isFamily.tendstoSmoothlyOn hV.isLagrangianCone (.inr rfl) isOpen_ball
      (T := fun n => T.scale ((ρ n ^ κ)⁻¹)⁻¹)
      (fun n => hV.isFamily.scale_mem T hT _ (inv_pos.2 (hρκ n))) (fun z hz => ?_)
      hWs.continuousOn hW0 (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => ?_)
    · obtain ⟨t, ht, htb⟩ := Metric.isOpen_iff.1 isOpen_ball z hz.1
      exact ⟨t, ht, hZ.mono fun n hn => (hcurve n).mono isOpen_ball fun y hy => hn y (htb hy)⟩
    · have h2 : Tendsto (fun p : ℕ × ℂ => W p.2) (atTop ×ˢ 𝓝[ball 1 1 ∩ upperHalf] z) (𝓝 (W z)) :=
        (hWs.continuousOn z hz).tendsto.comp tendsto_snd
      have h3 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝[ball 1 1 ∩ upperHalf] z, p.2 ∈ ball 1 1 ∩ upperHalf :=
        tendsto_snd.eventually self_mem_nhdsWithin
      have h4 : Tendsto (fun p : ℕ × ℂ => (a + ρ p.1 * p.2 : ℂ))
          (atTop ×ˢ 𝓝[ball 1 1 ∩ upperHalf] z) (𝓝[upperHalf \ {(a : ℂ)}] a) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, h3.mono fun p hp => ⟨him _ _ hp.2, hne _ _ hp.1⟩⟩
        have h5 := (((Complex.continuous_ofReal.tendsto 0).comp hρ0).comp
          (tendsto_fst (g := 𝓝[ball 1 1 ∩ upperHalf] z))).mul
            ((tendsto_snd (f := atTop (α := ℕ))).mono_right
              (nhdsWithin_le_nhds (a := z) (s := ball 1 1 ∩ upperHalf)))
        simpa using h5.const_add (a : ℂ)
      refine (h2.prodMk_nhds (tendsto_of_tendsto_relDist (hW0 hz) h2 ((hlim.comp h4).congr' ?_))
        ).mono_right (nhds_le_uniformity _)
      filter_upwards [h3] with p hp
      have h5 : scaleFibre s (V.map (e a) (ρ p.1 * p.2)) = scaleFibre (ρ p.1 ^ κ) (W p.2) := by
        rw [hκ _ (hρ _) _ hp.2 (hsub hp.1), scaleFibre_scaleFibre, mul_comm,
          ← scaleFibre_scaleFibre]
      rw [Function.comp_apply, add_sub_cancel_left, h5, ← relDist_scaleFibre (hρκ p.1),
        scaleFibre_inv_scaleFibre (inv_pos.1 (hρκ _)).ne']
  have hd : ∀ {D : Set ℂ} {v : ℂ → Phase} {z : ℂ}, IsOpen D → ContDiffOn ℝ ∞ v (D ∩ upperHalf) →
      z ∈ D ∩ upperHalf → DifferentiableWithinAt ℝ v upperHalf z := fun {D v z} hD hv hz => by
    have h2 := hv.differentiableOn (by simp) z hz
    rwa [inter_comm, differentiableWithinAt_inter (hD.mem_nhds hz.1)] at h2
  obtain ⟨h3, h4⟩ := hsm.tendsto_prod hWs isOpen_ball uniqueDiffOn_upperHalf h1
  refine ⟨by simpa [u, Function.comp_def] using h3.comp (tendsto_const_prod h1), ?_⟩
  have h5 : fderivWithin ℝ W upperHalf 1 1 = (0, κ • (W 1).2) := by
    refine fderivWithin_self (fun t ht => ?_) (hd isOpen_ball hWs h1) h1.2
    simp only [W]
    rw [hκ t ht 1 h1.2 one_ne_zero, scaleFibre_scaleFibre, mul_comm, ← scaleFibre_scaleFibre]
  rw [← h5]
  refine (((continuous_id.clm_apply (continuous_const (y := (1 : ℂ)))).tendsto _).comp
    (h4.comp (tendsto_const_prod h1))).congr' ?_
  filter_upwards [hZ] with n hn
  refine (congrArg (· (1 : ℂ)) (fderivWithin_scaleFibre_comp_affine (hρ n) (hρκ n) h1.2
    (hd hw.isOpen hw.contDiffOn ⟨hn 1 h1.1, him n 1 h1.2⟩))).trans ?_
  rw [mul_one]
  exact (map_smul (fibreScaling (ρ n ^ κ)⁻¹) (ρ n) _).symm

/-- **Frames at short and at long covectors.**  Where covectors get short, or long, and converge
after they are scaled, the coordinates of vectors in the frame of a tame target converge. -/
theorem FramedTarget.IsTame.exists_tendsto_inverse (hF : F.IsTame L) {l : ℕ → ℝ}
    (hl : ∀ n, 0 < l n) (h : Tendsto l atTop atTop ∨ Tendsto l atTop (𝓝 0)) {y : ℕ → Phase}
    {y₀ : Phase} (h0 : y₀.2 ≠ 0) (hy : Tendsto (fun n => scaleFibre (l n) (y n)) atTop (𝓝 y₀)) :
    ∃ Φ : Phase →L[ℝ] Vec, Function.Injective Φ ∧ ∀ (v : ℕ → Phase) (v₀ : Phase),
      Tendsto (fun n => scaleFibre (l n) (v n)) atTop (𝓝 v₀) →
        Tendsto (fun n => (F.frame (y n)).inverse (v n)) atTop (𝓝 (Φ v₀)) := by
  obtain ⟨B, -, -, ρ, hρ, hi⟩ := hF.exists_boundary
  have ha : 0 < ‖y₀.2‖ := norm_pos_iff.2 h0
  have hn : Tendsto (fun n => l n * ‖(y n).2‖) atTop (𝓝 ‖y₀.2‖) :=
    hy.snd_nhds.norm.congr fun n => by rw [scaleFibre, norm_smul, Real.norm_of_nonneg (hl n).le]
  have hn' : ∀ n, (l n)⁻¹ * (l n * ‖(y n).2‖) = ‖(y n).2‖ := fun n =>
    inv_mul_cancel_left₀ (hl n).ne' _
  -- a factor that keeps the covectors short, or long
  obtain ⟨m, hm, hfar⟩ : ∃ m > 0, ∀ᶠ n in atTop, ‖(y n).2‖ < ρ ∧ m * l n * ‖(y n).2‖ < ρ ∨
      ρ⁻¹ < ‖(y n).2‖ ∧ ρ⁻¹ < m * l n * ‖(y n).2‖ := by
    simp only [mul_assoc]
    rcases h with h | h
    · have h1 := h.inv_tendsto_atTop.mul hn
      rw [zero_mul] at h1
      have h2 : ρ / (2 * ‖y₀.2‖) * ‖y₀.2‖ < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      refine ⟨ρ / (2 * ‖y₀.2‖), by positivity, ?_⟩
      filter_upwards [(h1.congr hn').eventually_lt_const hρ,
        (hn.const_mul _).eventually_lt_const h2] with n h3 h4 using .inl ⟨h3, h4⟩
    · have h1 := (tendsto_nhdsWithin_iff.2
        ⟨h, .of_forall hl⟩).inv_tendsto_nhdsGT_zero.atTop_mul_pos ha hn
      have h2 : ρ⁻¹ < 2 * ρ⁻¹ / ‖y₀.2‖ * ‖y₀.2‖ := by
        rw [div_mul_cancel₀ _ ha.ne']
        linarith [inv_pos.2 hρ]
      refine ⟨2 * ρ⁻¹ / ‖y₀.2‖, by positivity, ?_⟩
      filter_upwards [(h1.congr hn').eventually_gt_atTop ρ⁻¹,
        (hn.const_mul _).eventually_const_lt h2] with n h3 h4 using .inr ⟨h3, h4⟩
  have h1 : ((fibreScaling m y₀).2 : Space) ≠ 0 := smul_ne_zero hm.ne' h0
  have hs : ∀ n (v : Phase), fibreScaling m (scaleFibre (l n) v) = scaleFibre (m * l n) v :=
    fun n v => scaleFibre_scaleFibre m (l n) v
  refine ⟨(F.frame (fibreScaling m y₀)).inverse.comp (fibreScaling m), ?_, fun v v₀ hv => ?_⟩
  · refine (hF.isInvertible h1).inverse.bijective.injective.comp fun x x' hx => ?_
    exact Prod.ext (congrArg (·.1) hx :) (smul_right_injective _ hm.ne' (congrArg (·.2) hx :))
  · have h2 : ContinuousAt (fun x => (F.frame x).inverse) (fibreScaling m y₀) :=
      (hF.contDiffOn_inverse contDiffOn_id fun _ h => h).continuousOn.continuousAt
        ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds h1)
    refine (((continuous_fst.clm_apply continuous_snd).tendsto _).comp
      ((h2.tendsto.comp (((fibreScaling m).continuous.tendsto _).comp hy)).prodMk_nhds
        (((fibreScaling m).continuous.tendsto _).comp hv))).congr' ?_
    filter_upwards [hfar, hy.snd_nhds.eventually_ne h0] with n h3 h4
    have h5 : (y n).2 ≠ 0 := fun h => h4 (by simp [scaleFibre, h])
    have h6 := mul_pos hm (hl n)
    simp only [Function.comp_apply, hs]
    refine (hF.isInvertible (smul_ne_zero h6.ne' h5)).inverse_apply_eq.2 ?_
    rw [(hi _ _ h6 h5 h3).2.1, (hF.isInvertible h5).self_apply_inverse]

/-- Near a puncture a solution is a combination of the velocities of translation and of the scaling
of covectors, up to exponentially small terms. -/
theorem FramedTarget.IsSolution.exists_isExpDecaying {v : ℂ → Vec} (hs : F.IsSolution b w r v)
    (hb : Function.Injective b) (i : Fin k) : ∃ p q : ℝ, IsExpDecaying (-1) fun z =>
      v (b i + Complex.exp z) - (p • F.radialField b w (b i + Complex.exp z) +
        q • F.translationField b w (b i + Complex.exp z)) := by
  obtain ⟨-, γ, -, -, -, hγ, -⟩ := hs
  refine ⟨γ (finProdFinEquiv (i, 0)), γ (finProdFinEquiv (i, 1)),
    (hγ i).congr (R := -Real.log (cutoffRadius b)) fun z _ hz => ?_⟩
  have h1 : ‖(b i + Complex.exp z : ℂ) - b i‖ ≤ cutoffRadius b := by
    rw [add_sub_cancel_left, Complex.norm_exp, ← Real.le_log_iff_exp_le (cutoffRadius_pos hb)]
    linarith
  rw [← FramedTarget.sum_endVariation hb (fun i => γ (finProdFinEquiv (i, 0)))
    (fun i => γ (finProdFinEquiv (i, 1))) h1]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_)
  have h2 : γ j = γ (finProdFinEquiv (j.divNat, j.modNat)) :=
    congrArg γ (finProdFinEquiv.apply_symm_apply j).symm
  split_ifs with h3
  · rw [h2, Fin.ext (a := j.modNat) (b := 0) h3]
  · rw [h2, Fin.eq_one_of_ne_zero j.modNat fun h => h3 (by rw [h]; rfl)]

/-- **Discs move along cylinders near their punctures**: if the velocity of scaling solves the
linearised equation, that of the dilations about a puncture is a multiple of that of the scalings of
covectors, up to exponentially small terms. -/
theorem Compactness.IsEndDisc.isExpDecaying_dilation {e : Fin k → ν} (hV : IsSetting 𝒯 L R V)
    (hT : T ∈ 𝒯) (hF : F.IsTame L) (hw : IsEndDisc T L R V b c e w)
    (hs : F.IsSolution b w r (F.scalingField b w)) {i : Fin k}
    (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e i) (a * z) = scaleFibre (a ^ κ) (V.map (e i) z)) (h0 : κ ≠ 0) :
    IsExpDecaying (-1) fun z =>
      F.field b w (fun z => fderivWithin ℝ w upperHalf z (z - b i)) (b i + Complex.exp z) -
        κ • F.radialField b w (b i + Complex.exp z) := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  obtain ⟨p, q, hpq⟩ := hs.exists_isExpDecaying hb i
  obtain ⟨y₀, hy₀, hy⟩ := hw.exists_tendsto hV hT (κ := κ)
    (Finset.mem_coe.1 (hZ ▸ mem_range_self i)) (by rwa [he])
  -- points at which the fields are compared
  set ρ : ℕ → ℝ := fun n => Real.exp (-n) with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => Real.exp_pos _
  have hρt : Tendsto ρ atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hρκ : (fun n => (ρ n ^ κ)⁻¹) = fun n : ℕ => Real.exp (κ * n) := funext fun n => by
    rw [hρ, ← Real.exp_mul, ← Real.exp_neg]
    ring_nf
  obtain ⟨h1, h2⟩ := hy ρ hρ0 hρt
  obtain ⟨Φ, hΦ, h3⟩ := hF.exists_tendsto_inverse (l := fun n => (ρ n ^ κ)⁻¹)
    (fun n => inv_pos.2 (Real.rpow_pos_of_pos (hρ0 n) κ)) (by
      rw [hρκ]
      exact h0.lt_or_gt.symm.imp
        (fun h => Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h))
        fun h => Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg h)) hy₀ h1
  set A : ℕ → Vec := fun n =>
    (F.frame (w (b i + ρ n))).inverse (ρ n • fderivWithin ℝ w upperHalf (b i + ρ n) 1)
  set B : ℕ → Vec := fun n => (F.frame (w (b i + ρ n))).inverse (0, (w (b i + ρ n)).2)
  set D : ℕ → Vec := fun n => F.scalingField b w (b i + ρ n) -
    (p • F.radialField b w (b i + ρ n) + q • F.translationField b w (b i + ρ n))
  have hA : Tendsto A atTop (𝓝 (κ • Φ (0, y₀.2))) := by
    have h4 := h3 _ _ h2
    rwa [← smul_zero κ, ← Prod.smul_mk, map_smul] at h4
  have hB : Tendsto B atTop (𝓝 (Φ (0, y₀.2))) :=
    h3 _ (0, y₀.2) (tendsto_const_nhds.prodMk_nhds h1.snd_nhds)
  have hD : Tendsto D atTop (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hpq.exists_norm_lt hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N] with n hn
    have h4 := hN ((-n : ℝ) : ℂ) (by simp [endStrip, Real.pi_pos.le]) (by simpa using hn)
    rwa [← Complex.ofReal_exp] at h4
  have hE : ∀ᶠ n in atTop, ρ n • D n = (b i - q + ρ n) • A n - (ρ n * p) • B n := by
    have h4 : ∀ᶠ n in atTop, ∀ j, b i + ρ n ≠ b j := eventually_all.2 fun j => by
      rcases eq_or_ne (b j) (b i) with h | h
      · exact .of_forall fun n => h ▸ (lt_add_of_pos_right _ (hρ0 n)).ne'
      · have h5 := hρt.const_add (b i)
        rw [add_zero] at h5
        exact h5.eventually_ne h.symm
    filter_upwards [h4] with n hn
    have h5 : (b i + ρ n : ℂ) ∈ puncturedHalf b := ⟨by simp, fun j h => hn j (by exact_mod_cast h)⟩
    have h6 : fderivWithin ℝ w upperHalf (b i + ρ n) (b i + ρ n) =
        (b i + ρ n) • fderivWithin ℝ w upperHalf (b i + ρ n) 1 := by
      rw [← map_smul]
      simp
    simp only [A, B, D, FramedTarget.scalingField, FramedTarget.radialField,
      FramedTarget.translationField, FramedTarget.field, if_pos h5, map_smul, h6]
    module
  have hΦ0 : Φ (0, y₀.2) ≠ 0 := fun h => hy₀ (congrArg Prod.snd (hΦ (h.trans (map_zero Φ).symm)))
  have hq : q = b i := by
    have h4 := tendsto_nhds_unique ((((hρt.const_add (b i - q)).smul hA).sub
      ((hρt.mul_const p).smul hB)).congr' (hE.mono fun _ => Eq.symm)) (hρt.smul hD)
    rw [add_zero, zero_mul, zero_smul, sub_zero, zero_smul, smul_smul] at h4
    exact (sub_eq_zero.1 ((mul_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hΦ0)).resolve_right
      h0)).symm
  have hp : p = κ := by
    have h4 := tendsto_nhds_unique ((hA.sub (hB.const_smul p)).congr' (hE.mono fun n hn =>
      smul_right_injective _ (hρ0 n).ne' (hn.trans (by
        rw [hq, sub_self, zero_add, mul_smul, ← smul_sub])).symm)) hD
    rw [← sub_smul] at h4
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hΦ0)).symm
  refine hpq.congr (R := 0) fun z _ _ => ?_
  have h4 (ζ : ℂ) : F.field b w (fun z => fderivWithin ℝ w upperHalf z (z - b i)) ζ =
      F.scalingField b w ζ - b i • F.translationField b w ζ := by
    have h5 : (b i : ℂ) = b i • (1 : ℂ) := by simp
    simp only [FramedTarget.scalingField, FramedTarget.translationField, FramedTarget.field]
    split_ifs
    · rw [map_sub, map_sub, ← map_smul, ← map_smul, ← h5]
    · simp
  rw [h4, hp, hq]
  abel

end KnotContact

end
