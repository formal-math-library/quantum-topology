/-
A closed curve next to a seam of the double of a map to the circle, as a level of two maps.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.DegreeHomotopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubleLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.NormalForm
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCurves

/-!
# A dual curve next to a seam

Next to a seam the fibres of the angle of the double are copies of the surface.  Let a map `G` be
there a crossing map times an odd power of the angle.  On a fibre where the power is `1` the level
of `G` at `-1` is the curve of the crossing map, and a map that turns once next to this fibre cuts
this curve out of the level of `G`.

## Main results

* `FurtherProofs.PropertyP.IsCollar.exists_fibre`: fibres of the angle next to a seam.
* `FurtherProofs.PropertyP.exists_dual_double`
-/

noncomputable section

open Set Filter Function Topology Complex Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} {r ρ : ℝ}

/-- Off the seams the angle of the double turns where the map does. -/
theorem IsFold.exists_turnRate_angle_ne_zero (H : IsFold 3 E r) {y : H.Double}
    {v : EuclideanSpace ℝ (Fin 3)} (hy : H.height y ≠ 0)
    (hv : turnRate (fun _ => v) E (H.proj y) ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => w) H.angle y ≠ 0 := by
  obtain ⟨w, hw, hτ⟩ := H.exists_vector y (v := v)
    (τ := -(arg (-E (H.proj y)) * turnRate (fun _ => v) E (H.proj y) / H.height y)) (by
      rw [H.mvfderiv_arg_neg (H.abs_arg_le y)]
      field_simp
      ring)
  refine ⟨w, ?_⟩
  rw [H.turnRate_angle hw hτ]
  have hr := H.mem_Ioo.1.ne'
  have h1 : (H.height y * turnRate (fun _ => v) E (H.proj y) - arg (-E (H.proj y)) *
      -(arg (-E (H.proj y)) * turnRate (fun _ => v) E (H.proj y) / H.height y)) / r ^ 2 =
      turnRate (fun _ => v) E (H.proj y) / H.height y := by
    field_simp
    linear_combination H.height_sq y
  rw [h1]
  exact div_ne_zero hv hy

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {J : S × ℝ → N}

/-- **Fibres next to a seam.** Next to a seam the fibres of the angle of the double are copies of
the surface. -/
theorem IsCollar.exists_fibre (hJ : IsCollar E J ρ) (H : IsFold 3 E r) {φ : ℝ}
    (h1 : -(Real.pi / 2) < φ) (h2 : φ < Real.arcsin ((min ρ Real.pi - Real.pi) / r)) :
    ∃ t ∈ Ioo 0 (min ρ Real.pi), ∃ P : S → H.Double, ContMDiff (𝓡 2) (𝓡 3) ∞ P ∧ Injective P ∧
      (∀ s, H.proj (P s) = J (s, t)) ∧ (∀ s, 0 < H.height (P s)) ∧
      range P = {y | H.angle y = exp (φ * I)} := by
  have hr := H.mem_Ioo.1
  have h3 : φ < Real.pi / 2 := h2.trans_le (Real.arcsin_le_pi_div_two _)
  have h4 := (Real.lt_arcsin_iff_sin_lt' ⟨h1.le, h3⟩).1 h2
  rw [lt_div_iff₀ hr] at h4
  have h5 := Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl h3.le h1
  rw [Real.sin_neg, Real.sin_pi_div_two] at h5
  set t : ℝ := Real.pi + r * Real.sin φ
  have ht : t ∈ Ioo 0 (min ρ Real.pi) := ⟨by nlinarith [H.mem_Ioo.2], by linarith⟩
  have htρ : t ∈ Ioo (-ρ) ρ := ⟨by linarith [hJ.pos, ht.1], ht.2.trans_le (min_le_left _ _)⟩
  have htπ := ht.2.trans_le (min_le_right _ _)
  have harg : ∀ s, arg (-E (J (s, t))) = r * Real.sin φ := fun s => by
    rw [hJ.apply_eq s _ htρ, ← neg_one_mul, ← exp_neg_pi_mul_I, ← exp_add,
      show (-(Real.pi * I) + (t : ℝ) * I : ℂ) = (r * Real.sin φ : ℝ) * I by
        simp only [t]; push_cast; ring, arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [ht.1], by linarith⟩
  have hlift : ∀ s, (r * Real.cos φ) ^ 2 + arg (-E (J (s, t))) ^ 2 = r ^ 2 := fun s => by
    rw [harg]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  refine ⟨t, ht, fun s => H.pointOf (J (s, t)) (r * Real.cos φ) (hlift s), ?_, fun s s' h => ?_,
    fun _ => rfl, fun _ => mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨h1, h3⟩),
    Subset.antisymm (range_subset_iff.2 fun s => ?_) fun y hy => ?_⟩
  · exact contMDiffOn_univ.1 (H.regularZero.contMDiffOn_iff_comp.2
      ⟨(hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffOn, contMDiffOn_const⟩)
  · exact congrArg Prod.fst (hJ.injOn ⟨mem_univ _, htρ⟩ ⟨mem_univ _, htρ⟩ (congrArg H.proj h))
  · exact Complex.ext ((mul_div_cancel_left₀ _ hr.ne').trans (exp_ofReal_mul_I_re _).symm)
      ((congrArg (· / r) (harg s)).trans
        ((mul_div_cancel_left₀ _ hr.ne').trans (exp_ofReal_mul_I_im _).symm))
  · have h6 : arg (E (H.proj y)) = t := by
      rw [H.apply_proj, show H.angle y = exp (φ * I) from hy, exp_ofReal_mul_I_im, ← neg_one_mul,
        ← exp_pi_mul_I, ← exp_add, show (Real.pi * I + r * Real.sin φ * I : ℂ) = (t : ℝ) * I by
          simp only [t]; push_cast; ring, arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩
    obtain ⟨s, hs⟩ := hJ.exists_eq (H.proj y) (by rw [h6]; exact abs_lt.2 htρ)
    rw [h6] at hs
    have h7 : H.height y / r = Real.cos φ :=
      (congrArg re (show H.angle y = exp (φ * I) from hy)).trans (exp_ofReal_mul_I_re _)
    exact ⟨s, H.regularZero.ext_double hs
      ((mul_comm _ _).trans ((div_eq_iff hr.ne').1 h7).symm)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The map of a collar turns along its lines. -/
theorem IsCollar.turnRate_eq_one (hJ : IsCollar E J ρ) (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (s : S)
    {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ) :
    ∃ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) E (J (s, t)) = 1 := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (t * I) * I) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => J (s, t)) t :=
    (hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, t)) := hE.mdifferentiableAt (by simp)
  let v : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => J (s, t)) t (1 : ℝ)
  have h2 : complexRate (fun _ => v) E (J (s, t)) = exp (t * I) * I := by
    have h3 := (hd.hasMFDerivAt.comp t hs.hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := fun t : ℝ => exp (t * I)) (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        exact (hJ.apply_eq s u hu).symm)
    exact (DFunLike.congr_fun (hasMFDerivAt_unique h3 h1.hasFDerivAt.hasMFDerivAt) (1 : ℝ)).trans
      (one_smul ℝ (exp (t * I) * I))
  refine ⟨v, ?_⟩
  rw [turnRate_eq_im hd, h2, hJ.apply_eq s t ht, ← mul_assoc, mul_comm (conj _), mul_conj,
    normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  simp

variable [CompactSpace N]

/-- **A dual curve next to a seam.** Let a map `G` of the double be next to a seam a crossing map
times a large odd power of the angle.  Then there is a closed curve next to this seam, of degree one
under `b`, that is cut out of the level of `G` at `-1` by a map that is `1` off the collar. -/
theorem exists_dual_double (H : IsFold 3 E r) (hr : Real.pi - ρ < r) (hJ : IsCollar E J ρ)
    {b : N → ℂ} (hb : Continuous b) (hb1 : ∀ x, ‖b x‖ = 1) {g : S → ℂ}
    (hg : IsCrossing g fun s => b (J (s, 0))) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ G : H.Double → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G → (∀ y, ‖G y‖ = 1) →
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
      ∃ (c : H.Double → ℂ) (β : ℝ → H.Double), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c ∧ (∀ y, ‖c y‖ = 1) ∧
        (∀ y, ρ ≤ |arg (E (H.proj y))| → ∀ᶠ z in 𝓝 y, c z = 1) ∧
        (∀ y, G y = -1 → c y = -1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun z => ((G z).im, (c z).im)) y)) ∧
        IsClosedCurve {y | G y = -1 ∧ c y = -1} β ∧ InjOn β (Ico 0 1) ∧
        range β = {y | G y = -1 ∧ c y = -1} ∧ HasDegree (b ∘ H.proj) β 1 := by
  have hr0 := H.mem_Ioo.1
  have hρ : -1 < (min ρ Real.pi - Real.pi) / r := by
    rw [lt_div_iff₀ hr0]
    rcases min_cases ρ Real.pi with h | h <;> rw [h.1] <;> linarith
  obtain ⟨K, hK⟩ := exists_levels (Real.neg_pi_div_two_lt_arcsin.2 hρ) 0
  refine ⟨K, fun k hk G hG hG1 hGJ => ?_⟩
  obtain ⟨hn, h0⟩ := hK (2 * k + 1) (by omega)
  obtain ⟨m, hm, hm'⟩ := h0 0
  rw [sub_zero] at hm hm'
  have hn1 : (0 : ℝ) < (2 * k + 1 : ℕ) := Nat.cast_pos.2 hn
  have hπn : 0 < Real.pi / (2 * k + 1 : ℕ) := div_pos Real.pi_pos hn1
  set φ : ℝ := 2 * Real.pi * m / (2 * k + 1 : ℕ)
  have hexp : exp (φ * I) ^ (2 * k + 1) = 1 := by
    have h1 : ((2 * k + 1 : ℕ) : ℂ) * (φ * I) = m * (2 * Real.pi * I) := by
      have h2 : ((2 * k + 1 : ℕ) : ℝ) * φ = m * (2 * Real.pi) := by
        simp only [φ]
        field_simp
      have h3 : ((2 * k + 1 : ℕ) : ℂ) * φ = m * (2 * Real.pi) := by
        exact_mod_cast congrArg ofReal h2
      linear_combination I * h3
    rw [← exp_nat_mul, h1, exp_int_mul_two_pi_mul_I]
  obtain ⟨t, ht, P, hP, hPi, hPJ, hP0, hPr⟩ := hJ.exists_fibre H (φ := φ) (by linarith) (by
    rw [Nat.cast_zero, add_zero] at hm'
    linarith)
  have htρ := ht.2.trans_le (min_le_left _ _)
  have hPa : ∀ s, H.angle (P s) = exp (φ * I) := fun s => hPr.subset (mem_range_self s)
  have hGP : ∀ s, G (P s) = g s := fun s => by
    rw [hGJ (P s) s t ⟨ht.1, htρ⟩ (hPJ s), hPa, hexp, mul_one]
  -- the angle from the fibre
  have hF : exp (φ * I) * conj (exp (φ * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    norm_num
  let w : H.Double → ℂ := fun y => H.angle y * conj (exp (φ * I))
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w :=
    (contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun z => z * conj (exp (φ * I))).contMDiff.comp
      H.contMDiff_angle
  have hw1 : ∀ y, ‖w y‖ = 1 := fun y => by
    rw [norm_mul, H.norm_angle, RCLike.norm_conj, norm_exp_ofReal_mul_I, one_mul]
  have hwP : ∀ y, w y = 1 ↔ y ∈ range P := fun y => by
    rw [hPr]
    refine ⟨fun h => ?_, fun h => (congrArg (· * _) h).trans hF⟩
    show H.angle y = exp (φ * I)
    linear_combination exp (φ * I) * h - H.angle y * hF
  -- off the collar the angle is away from the fibre
  have habs : ∀ x, |arg (E x)| = Real.arccos (E x).re := fun x => by
    have h1 := cos_arg (norm_pos_iff.1 (H.norm_eq_one x ▸ one_pos) : E x ≠ 0)
    rw [H.norm_eq_one, div_one, ← Real.cos_abs] at h1
    rw [← h1, Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _)]
  have hcl : IsClosed {y | ρ ≤ |arg (E (H.proj y))|} := by
    simp only [habs]
    exact isClosed_le continuous_const (Real.continuous_arccos.comp (continuous_re.comp
      (H.contMDiff.continuous.comp H.regularZero.contMDiff_proj.continuous)))
  have hwre : Continuous fun y => 1 - (w y).re :=
    continuous_const.sub (continuous_re.comp hw.continuous)
  obtain ⟨δ, hδ, hδw⟩ := hcl.isCompact.exists_forall_le' hwre.continuousOn (a := 0) fun y hy => by
    refine sub_pos.2 (re_lt_one (hw1 y) fun h => ?_)
    obtain ⟨s, rfl⟩ := (hwP y).1 h
    rw [mem_ofPred_eq, habs, hPJ, hJ.apply_eq s t ⟨by linarith [ht.1], htρ⟩, exp_ofReal_mul_I_re,
      Real.arccos_cos ht.1.le (ht.2.trans_le (min_le_right _ _)).le] at hy
    exact hy.not_gt htρ
  have hC : 1 ≤ 2 / δ + 1 := by linarith [div_pos two_pos hδ]
  let c : H.Double → ℂ := fun y => -narrow (2 / δ + 1) (w y)
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c := contDiff_narrow.neg.contMDiff.comp hw
  have hc1 : ∀ y, ‖c y‖ = 1 := fun y => by rw [norm_neg, norm_narrow, hw1]
  have hcw : ∀ y, c y = -1 ↔ w y = 1 := fun y => by
    refine neg_inj.trans ⟨fun h => eq_one_of_exp_narrowAngle (c := 2 / δ + 1) (t := 1) (hw1 y)
      ⟨zero_le_one, le_rfl⟩ (by rw [ofReal_one, one_mul]; exact h), fun h => ?_⟩
    have h1 := (narrowAngle_eventuallyEq (c := 2 / δ + 1) (z := 1) (by simp) (by simp)).self_of_nhds
    rw [h, narrow, h1]
    simp
  have hset : {y | G y = -1 ∧ c y = -1} = P '' {s | g s = -1} := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, rfl⟩ := (hwP y).1 ((hcw y).1 h2)
      exact ⟨s, (hGP s).symm.trans h1, rfl⟩
    · rintro ⟨s, h1, rfl⟩
      exact ⟨(hGP s).trans h1, (hcw _).2 ((hwP _).2 (mem_range_self s))⟩
  obtain ⟨γ, hγ, hγi, hγr, hγd⟩ := hg.exists_curve
  refine ⟨c, fun u => P (γ u), hc, hc1, fun y hy => ?_, fun y hGy hcy => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · filter_upwards [hwre.continuousAt.eventually_const_lt ((half_lt_self hδ).trans_le (hδw y hy))]
      with z hz
    have h1 : 1 ≤ 2 / δ * (1 - (w z).re) := by
      rw [div_mul_eq_mul_div, one_le_div hδ]
      linarith
    show -narrow _ (w z) = 1
    rw [narrow_eq_neg_one (hw1 z) (by linarith [half_pos hδ]), neg_neg]
  · obtain ⟨s, rfl⟩ := (hwP y).1 ((hcw y).1 hcy)
    have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) G (P s) := hG.mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) c (P s) := hc.mdifferentiableAt (by simp)
    have hPd : MDifferentiableAt (𝓡 2) (𝓡 3) P s := hP.mdifferentiableAt (by simp)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((G z).im, (c z).im)) (P s)
    have hA : ∀ v, A v = ((complexRate (fun _ => v) G (P s)).im,
        (complexRate (fun _ => v) c (P s)).im) := fun v =>
      DFunLike.congr_fun (hasMFDerivAt_pair (imCLM.hasFDerivAt.hasMFDerivAt.comp _ hGd.hasMFDerivAt)
        (imCLM.hasFDerivAt.hasMFDerivAt.comp _ hcd.hasMFDerivAt)).mfderiv v
    -- a vector along the fibre
    have hgs : g s = -1 := (hGP s).symm.trans hGy
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s u : ℂ).im ≠ 0 := by
      by_contra! h
      refine hg.mfderiv_ne_zero s (by rw [hgs]; norm_num) (ContinuousLinearMap.ext fun u => ?_)
      have h1 := re_conj_mul_eq_zero hg.norm_eq_one
        (hg.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ g s).hasMFDerivAt u
      rw [hgs, map_neg, map_one, neg_one_mul, neg_re, neg_eq_zero] at h1
      exact Complex.ext h1 (h u)
    let v₁ : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) P s u
    have h1 : complexRate (fun _ => v₁) G (P s) = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s u := by
      have h := mfderiv_comp s hGd hPd
      rw [show G ∘ P = g from funext hGP] at h
      exact (DFunLike.congr_fun h u).symm
    have h2 : complexRate (fun _ => v₁) c (P s) = 0 := by
      have h := mfderiv_comp s hcd hPd
      rw [show c ∘ P = fun _ => -1 from
        funext fun s => (hcw _).2 ((hwP _).2 (mem_range_self s)), mfderiv_const] at h
      exact (DFunLike.congr_fun h u).symm
    -- a vector across the fibre
    obtain ⟨v₀, hv₀⟩ := hJ.turnRate_eq_one H.contMDiff s (t := t) ⟨by linarith [ht.1], htρ⟩
    obtain ⟨v₂, hv₂⟩ := H.exists_turnRate_angle_ne_zero (v := v₀) (hP0 s).ne' (by
      rw [hPJ, hv₀]
      exact one_ne_zero)
    have h3 : (complexRate (fun _ => v₂) c (P s)).im ≠ 0 := by
      obtain ⟨κ, -, hκ, hκw⟩ := exists_turnRate_narrow (hw (P s)) (.of_forall hw1) hC
      have h4 : narrow (2 / δ + 1) (w (P s)) = 1 := neg_inj.1 hcy
      have h5 : turnRate (fun _ => v₂) w (P s) = turnRate (fun _ => v₂) H.angle (P s) := by
        refine (turnRate_mul (H.contMDiff_angle.mdifferentiableAt (by simp)) mdifferentiableAt_const
          (H.norm_angle _) (by rw [RCLike.norm_conj, norm_exp_ofReal_mul_I])).trans ?_
        rw [add_eq_left, turnRate_eq_im mdifferentiableAt_const, complexRate, mfderiv_const]
        exact congrArg im (mul_zero (conj (conj (exp (φ * I)))))
      rw [complexRate_eq hcd (.of_forall hc1), hcy, turnRate_neg, hκw, h5]
      simpa using ⟨(hκ (by rw [h4]; norm_num)).ne', hv₂⟩
    rintro ⟨a, b⟩
    refine ⟨((a - b / (A v₂).2 * (A v₂).1) / (A v₁).1) • v₁ + (b / (A v₂).2) • v₂, ?_⟩
    show A _ = _
    rw [map_add, map_smul, map_smul, hA v₁, h1, h2, hA v₂]
    ext
    · simp
      field_simp
      ring
    · simp
      field_simp
  · exact hP.continuous.comp hγ.continuous
  · exact fun u => congrArg P (hγ.periodic u)
  · exact fun u => hset ▸ ⟨γ u, hγ.mem u, rfl⟩
  · exact hPi.comp_injOn hγi
  · rw [hset, ← hγr, ← range_comp]
    rfl
  · obtain ⟨θ, h1, h2, h3⟩ := HasDegree.of_homotopy (f := b) (C := fun u v => J (γ v, u))
      (hb.comp (hJ.contMDiff.continuous.comp ((hγ.continuous.comp continuous_snd).prodMk
        continuous_fst))) (fun _ _ => hb1 _)
      (fun u v => congrArg (fun s => J (s, u)) (hγ.periodic v)) hγd t
    exact ⟨θ, h1, h2, fun u => (congrArg b (hPJ _)).trans (h3 u)⟩

end FurtherProofs.PropertyP

end
