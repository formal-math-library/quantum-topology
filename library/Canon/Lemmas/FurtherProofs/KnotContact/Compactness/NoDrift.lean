/-
Curves that are near translates of a cylinder on short pieces are near one translate.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfCircles
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Isoperimetric

/-!
# No drift

The energy of a bounded curve bounds the differences of the actions of its half circles from the
length of a nondegenerate chord, if the half circles are near the chord.  These differences are the
derivatives of the translations; so the translations of short pieces are nearly one.

## Main results

* `KnotContact.Compactness.exists_abs_halfAction_sub_le`: the actions of half circles near a chord.
* `KnotContact.Compactness.exists_isNearTranslate_of_forall`: no drift.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ}

/-- The action of a half circle near a nondegenerate chord differs from that of the cylinder by at
most a constant times the energy density, integrated over the half circle. -/
theorem exists_abs_halfAction_sub_le {C ε c : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) :
    ∃ C' η : ℝ, 0 ≤ C' ∧ 0 < η ∧ ∀ (J : Phase → Phase →L[ℝ] Phase) (L : Set Phase) (R : ℝ),
      IsCylindrical J → IsContactBound J R c → IsLagrangianCone L →
      ∀ i : Chord L × Bool, i.1.IsControlled C ε →
      ∀ T ∈ cylindricalTargets J, ∀ (D : Set ℂ) (u : ℂ → Phase) (x ρ : ℝ),
      0 < ρ → IsBoundedCurve T L R upperHalf D u → (∀ z ∈ upperHalf, ‖z - x‖ = ρ → z ∈ D) →
      IsNearTranslate ((chordCylinders L).map i) η u x ρ ρ →
        |T.halfAction u x ρ - (chordCylinders L).action i| ≤ C' * ∫ t in (0 : ℝ)..Real.pi,
          ρ ^ 2 * T.density upperHalf u (x + ρ * Complex.exp (t * Complex.I)) := by
  obtain ⟨C', η, hC', hη, hi⟩ := exists_abs_action_sub_le hC hε
  refine ⟨C' * c⁻¹, η, by positivity, hη, fun J L R hJ hcp hL i hic T hT D u x ρ hρ hu hD
    ⟨s, hs, hnear⟩ => ?_⟩
  have hC := hi L hL.scale_mem i.1 hic
  have hπ := Real.pi_pos
  -- the half circle in the direction of the chord
  set g : ℝ → ℝ := fun t => bif i.2 then Real.pi - t else t with hg
  set ε : ℝ := bif i.2 then -1 else 1 with hε
  have hε2 : ε * ε = 1 := by
    rcases i with ⟨c, _ | _⟩ <;> simp [hε]
  have hgd (t : ℝ) : HasDerivAt g ε t := by
    rcases i with ⟨c, _ | _⟩
    · exact hasDerivAt_id t
    · exact (hasDerivAt_id t).const_sub Real.pi
  have hgm : MapsTo g (Ioo 0 Real.pi) (Ioo 0 Real.pi) := by
    rcases i with ⟨c, _ | _⟩
    · exact mapsTo_id _
    · exact fun t ht => ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  have hgint (f : ℝ → ℝ) : ∫ t in (0 : ℝ)..Real.pi, f (g t) = ∫ t in (0 : ℝ)..Real.pi, f t := by
    rcases i with ⟨c, _ | _⟩
    · rfl
    · simp [hg]
  have hgI : MapsTo g (Icc 0 Real.pi) (Icc 0 Real.pi) := by
    rcases i with ⟨c, _ | _⟩
    · exact mapsTo_id _
    · exact fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hcyl {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
      (chordCylinders L).map i (ρ * Complex.exp (g t * Complex.I)) =
        scaleFibre (Real.exp ((chordCylinders L).action i / Real.pi * Real.log ρ))
          (flowCylinder i.1.start i.1.length (t * Complex.I)) := by
    have h1 : halfLog (ρ * Complex.exp (g t * Complex.I)) = Real.log ρ + g t * Complex.I := by
      rw [← halfLog_exp (w := Real.log ρ + g t * Complex.I) (by simpa using (hgI ht).1)
        (by simpa using (hgI ht).2), Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    simp only [chordCylinders, h1]
    rcases i with ⟨c, _ | _⟩ <;> simp [flowCylinder, scaleFibre, hg, neg_div]
  set P : ℝ → ℂ := fun t => x + ρ * Complex.exp (t * Complex.I) with hP
  have hm {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : P t ∈ D ∩ upperHalf ∧ ‖P t - x‖ = ρ := by
    have h1 := halfCircle_mem hρ.le ht x
    have h2 : ‖P t - x‖ = ρ := by simpa [hP, Complex.norm_exp_ofReal_mul_I] using hρ.le
    exact ⟨⟨hD _ h1 h2, h1⟩, h2⟩
  have hPc : ContDiff ℝ 1 P :=
    contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  have hgc : ContDiff ℝ 1 g := by
    rcases i with ⟨c, _ | _⟩
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hedge {t : ℝ} (ht : t ∈ Icc 0 Real.pi) (h : Real.sin (g t) = 0) : u (P (g t)) ∈ L := by
    refine hu.boundary ⟨(hm (hgI ht)).1.1, ?_⟩
    rw [frontier_upperHalf]
    simp [hP, Complex.exp_ofReal_mul_I_im, h]
  have key := hC (fun t => u (P (g t)))
    (s * Real.exp ((chordCylinders L).action i / Real.pi * Real.log ρ)) (by positivity)
    ((hu.contDiffOn.of_le (by simp)).comp (hPc.comp hgc).contDiffOn fun t ht => (hm (hgI ht)).1)
    (hedge (left_mem_Icc.2 hπ.le) (by rcases i with ⟨c, _ | _⟩ <;> simp [hg]))
    (hedge (right_mem_Icc.2 hπ.le) (by rcases i with ⟨c, _ | _⟩ <;> simp [hg])) fun t ht => by
      have h1 := hm (hgI ht)
      have h2 := hnear _ h1.1.2 h1.2.ge h1.2.le
      rwa [add_sub_cancel_left, hcyl ht, scaleFibre_scaleFibre] at h2
  set v : ℝ → Phase := fun t => fderivWithin ℝ u upperHalf (P t)
    (ρ * Complex.exp (t * Complex.I) * Complex.I) with hv
  have hd {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : deriv (fun t => u (P (g t))) t = ε • v (g t) := by
    have h1 : 0 < (P (g t)).im := by
      simpa [hP, Complex.exp_ofReal_mul_I_im] using
        mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (hgm ht).1 (hgm ht).2)
    have h2 : HasDerivAt P (ρ * Complex.exp (g t * Complex.I) * Complex.I) (g t) :=
      ((((hasDerivAt_id (g t)).ofReal_comp.mul_const Complex.I).cexp.const_mul (ρ : ℂ)).const_add
        (x : ℂ)).congr_deriv (by simp [mul_assoc])
    have h3 := (hu.hasFDerivAt (hm (hgI (Ioo_subset_Icc_self ht))).1.1 h1).comp_hasDerivAt t
      (h2.scomp t (hgd t))
    rw [map_smul] at h3
    exact h3.deriv
  have h1 : ∫ t in (0 : ℝ)..Real.pi, ⟪‖(u (P (g t))).2‖⁻¹ • (u (P (g t))).2,
      (deriv (fun t => u (P (g t))) t).1⟫ = ε * T.halfAction u x ρ := by
    have h2 : T.halfAction u x ρ = ∫ t in (0 : ℝ)..Real.pi, T.form (u (P t)) (v t) := rfl
    rw [h2, ← hgint fun t => T.form (u (P t)) (v t), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hπ.le fun t ht => ?_
    have h3 : u (P (g t)) ∈ punctured := hu.mapsTo (hm (hgI (Ioo_subset_Icc_self ht))).1
    beta_reduce
    rw [hd ht, Target.form, hT.2 h3, Prod.smul_fst, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ∫ t in (0 : ℝ)..Real.pi,
      ‖contactPart (u (P (g t))) (deriv (fun t => u (P (g t))) t)‖ ^ 2 =
        ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (u (P t)) (v t)‖ ^ 2 := by
    rw [← hgint fun t => ‖contactPart (u (P t)) (v t)‖ ^ 2]
    refine intervalIntegral.integral_congr_Ioo_of_le hπ.le fun t ht => ?_
    beta_reduce
    rw [hd ht, contactPart_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hε2, one_mul]
  have h3 : (chordCylinders L).action i = ε * i.1.length := by
    rcases i with ⟨c, _ | _⟩ <;> simp [hε, chordCylinders]
  rw [h1, h2] at key
  have h4 : |T.halfAction u x ρ - (chordCylinders L).action i| =
      |ε * T.halfAction u x ρ - i.1.length| := by
    have h5 : |ε| = 1 := by rcases i with ⟨c, _ | _⟩ <;> simp [hε]
    have h6 : ε * T.halfAction u x ρ - i.1.length =
        ε * (T.halfAction u x ρ - (chordCylinders L).action i) := by
      rw [h3]
      linear_combination i.1.length * hε2
    rw [h6, abs_mul, h5, one_mul]
  rw [h4]
  have hS : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  have hPm : MapsTo P (Icc 0 Real.pi) (D ∩ upperHalf) := fun t ht => (hm ht).1
  have hvc : ContinuousOn v (Icc 0 Real.pi) := ((continuousOn_fderivWithin hu.contDiffOn hu.isOpen
    hS).comp hPc.continuous.continuousOn hPm).clm_apply (by fun_prop)
  have h5 : ContinuousOn (fun t => ‖contactPart (u (P t)) (v t)‖ ^ 2) (Icc 0 Real.pi) :=
    (continuousOn_contactPart (hu.contDiffOn.continuousOn.comp hPc.continuous.continuousOn hPm) hvc
      fun t ht => hu.mapsTo (hPm ht)).norm.pow 2
  have h6 : ContinuousOn (fun t => ρ ^ 2 * T.density upperHalf u (P t)) (Icc 0 Real.pi) :=
    continuousOn_const.mul ((Target.continuousOn_density
      ((isFamily_cylindricalTargets hJ).contDiffOn_weight T hT) hu.contDiffOn hu.isOpen hS
        hu.mapsTo).comp hPc.continuous.continuousOn hPm)
  have h7 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (u (P t)) (v t)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hπ.le fun t _ => sq_nonneg _
  refine key.trans ?_
  rw [mul_assoc, ← intervalIntegral.integral_const_mul c⁻¹]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (μ := volume) hπ.le
    (h5.intervalIntegrable_of_Icc hπ.le) ((h6.intervalIntegrable_of_Icc hπ.le).const_mul _)
      fun t ht => ?_) hC'
  have h8 := hJ.contactPart_le_density hT hcp hu (hPm ht) (ρ * Complex.exp (t * Complex.I))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h8
  rw [← div_eq_inv_mul, le_div_iff₀' hc]
  exact h8

/-- A function whose changes in short intervals are small, with an almost monotone derivative. -/
private theorem abs_sub_le_of_windows {A q : ℝ → ℝ} {ℓ C δ r r' : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hrr' : 2 * r ≤ r') (hA : MonotoneOn A (Icc r r'))
    (hq : ∀ a b, r ≤ a → a ≤ b → b ≤ r' → q b - q a = ∫ ρ in a..b, ρ⁻¹ * (A ρ - ℓ))
    (hqA : ∀ a b, r ≤ a → a ≤ b → b ≤ r' → |q b - q a| ≤ C * (A b - A a))
    (hwin : ∀ t, r ≤ t → 2 * t ≤ r' → ∀ ρ ∈ Icc t (2 * t), ∀ σ ∈ Icc t (2 * t), |q ρ - q σ| ≤ δ)
    {ρ : ℝ} (hρ : ρ ∈ Icc r r') : |q ρ - q (2 * r)| ≤ (1 + 2 * C / Real.log 2) * δ := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint {a : ℝ} (ha : 0 < a) (y : ℝ) : ∫ ρ in a..2 * a, ρ⁻¹ * y = Real.log 2 * y := by
    rw [intervalIntegral.integral_mul_const, integral_inv_of_pos ha (by positivity),
      mul_div_cancel_right₀ _ ha.ne']
  have hinv {a b : ℝ} (h1 : r ≤ a) (h2 : a ≤ b) : ContinuousOn (fun ρ : ℝ => ρ⁻¹) (uIcc a b) :=
    continuousOn_id.inv₀ fun ρ hρ => by
      rw [uIcc_of_le h2] at hρ
      exact (hr.trans_le (h1.trans hρ.1)).ne'
  have hi {a b : ℝ} (h1 : r ≤ a) (h2 : a ≤ b) (h3 : b ≤ r') :
      IntervalIntegrable (fun ρ => ρ⁻¹ * (A ρ - ℓ)) volume a b := by
    refine IntervalIntegrable.continuousOn_mul (.sub (MonotoneOn.intervalIntegrable ?_)
      intervalIntegrable_const) (hinv h1 h2)
    rw [uIcc_of_le h2]
    exact hA.mono (Icc_subset_Icc h1 h3)
  have hi' {a b : ℝ} (h1 : r ≤ a) (h2 : a ≤ b) (y : ℝ) :
      IntervalIntegrable (fun ρ => ρ⁻¹ * y) volume a b :=
    intervalIntegrable_const.continuousOn_mul (hinv h1 h2)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hwin r le_rfl hrr' r ⟨le_rfl, by linarith⟩ r
    ⟨le_rfl, by linarith⟩)
  -- the derivative is small away from the ends
  have hup {a : ℝ} (h1 : r ≤ a) (h2 : 2 * a ≤ r') : A a - ℓ ≤ δ / Real.log 2 := by
    have ha := hr.trans_le h1
    have h3 : Real.log 2 * (A a - ℓ) ≤ q (2 * a) - q a := by
      rw [← hint ha, hq a (2 * a) h1 (by linarith) h2]
      refine intervalIntegral.integral_mono_on (by linarith) (hi' h1 (by linarith) _)
        (hi h1 (by linarith) h2) fun σ hσ => ?_
      have h4 := hA ⟨h1, by linarith⟩ ⟨h1.trans hσ.1, hσ.2.trans h2⟩ hσ.1
      have h5 : 0 < σ := ha.trans_le hσ.1
      gcongr
    rw [le_div_iff₀' hlog]
    exact h3.trans ((le_abs_self _).trans (hwin a h1 h2 _ ⟨by linarith, le_rfl⟩ _
      ⟨le_rfl, by linarith⟩))
  have hlow {a : ℝ} (h1 : r ≤ a) (h2 : 2 * a ≤ r') : -(δ / Real.log 2) ≤ A (2 * a) - ℓ := by
    have ha := hr.trans_le h1
    have h3 : q (2 * a) - q a ≤ Real.log 2 * (A (2 * a) - ℓ) := by
      rw [← hint ha, hq a (2 * a) h1 (by linarith) h2]
      refine intervalIntegral.integral_mono_on (by linarith) (hi h1 (by linarith) h2)
        (hi' h1 (by linarith) _) fun σ hσ => ?_
      have h4 := hA ⟨h1.trans hσ.1, hσ.2.trans h2⟩ ⟨by linarith, h2⟩ hσ.2
      have h5 : 0 < σ := ha.trans_le hσ.1
      gcongr
    rw [← neg_div, div_le_iff₀' hlog]
    exact (neg_le_of_abs_le (hwin a h1 h2 _ ⟨by linarith, le_rfl⟩ _ ⟨le_rfl, by linarith⟩)).trans h3
  have hmid {a : ℝ} (h1 : 2 * r ≤ a) (h2 : 2 * a ≤ r') :
      |q a - q (2 * r)| ≤ 2 * C / Real.log 2 * δ := by
    refine (hqA (2 * r) a (by linarith) h1 (by linarith)).trans ?_
    have h3 : A a - A (2 * r) ≤ 2 * (δ / Real.log 2) := by
      linarith [hup (by linarith) h2, hlow le_rfl hrr']
    refine (mul_le_mul_of_nonneg_left h3 hC).trans_eq ?_
    ring
  have hC' : 0 ≤ 2 * C / Real.log 2 * δ := by positivity
  rw [add_mul, one_mul]
  rcases le_total ρ (2 * r) with h | h
  · linarith [hwin r le_rfl hrr' ρ ⟨hρ.1, h⟩ (2 * r) ⟨by linarith, le_rfl⟩]
  rcases le_total (2 * ρ) r' with h' | h'
  · linarith [hmid h h']
  have h1 : 2 * (r' / 2) = r' := by ring
  have h2 : ρ ∈ Icc (r' / 2) (2 * (r' / 2)) := ⟨by linarith, hρ.2.trans_eq h1.symm⟩
  rcases le_total (2 * r) (r' / 2) with h'' | h''
  · have h3 := hwin (r' / 2) (by linarith) h1.le ρ h2 (r' / 2) ⟨le_rfl, by linarith⟩
    have h4 := hmid h'' h1.le
    linarith [abs_sub_le (q ρ) (q (r' / 2)) (q (2 * r))]
  · linarith [hwin (r' / 2) (by linarith) h1.le ρ h2 (2 * r) ⟨h'', by linarith⟩]

private theorem abs_log_sub_le {y v : Phase} {η : ℝ} (hv : v.2 ≠ 0) (hη : η ≤ 1 / 2)
    (h : relDist y v ≤ η) : |Real.log ‖y.2‖ - Real.log ‖v.2‖| ≤ 2 * η := by
  have hv0 : 0 < ‖v.2‖ := norm_pos_iff.2 hv
  have h1 := (norm_snd_sub_le hv y).trans (mul_le_mul_of_nonneg_right h hv0.le)
  have h2 := abs_le.1 ((abs_norm_sub_norm_le y.2 v.2).trans h1)
  have h3 : 0 ≤ η := (relDist_nonneg y v).trans h
  have hy0 : 0 < ‖y.2‖ := by nlinarith
  have h4 := Real.log_le_sub_one_of_pos (div_pos hy0 hv0)
  have h5 := Real.log_le_sub_one_of_pos (div_pos hv0 hy0)
  rw [Real.log_div hy0.ne' hv0.ne', div_sub_one hv0.ne'] at h4
  rw [Real.log_div hv0.ne' hy0.ne', div_sub_one hy0.ne'] at h5
  have h6 : (‖y.2‖ - ‖v.2‖) / ‖v.2‖ ≤ η := (div_le_iff₀ hv0).2 h2.2
  have h7 : (‖v.2‖ - ‖y.2‖) / ‖y.2‖ ≤ 2 * η := (div_le_iff₀ hy0).2 (by nlinarith)
  rw [abs_le]
  constructor <;> linarith

/-- The length of the covectors of a cylinder over a chord. -/
theorem norm_chordCylinders_map (i : Chord L × Bool) (z : ℂ) : ‖((chordCylinders L).map i z).2‖ =
    Real.exp ((chordCylinders L).action i / Real.pi * Real.log ‖z‖) := by
  have h1 : (halfLog z).re = Real.log ‖z‖ := by simp [halfLog, Complex.log_re]
  have h2 : ‖(cylinderStart i).2‖ = 1 := i.1.norm_start
  rw [chordCylinders_map]
  simp [flowStrip, flowLine, norm_smul, h1, h2]

/-- **No drift.**  A bounded curve that is near translates of the cylinder over a nondegenerate
chord on short pieces is near one translate.  How near the short pieces must be depends on the
constants of the chord and of the structure only. -/
theorem exists_isNearTranslate {C ε c : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) {η : ℝ}
    (hη : 0 < η) :
    ∃ η' > 0, ∀ (J : Phase → Phase →L[ℝ] Phase) (L : Set Phase) (R : ℝ),
      IsCylindrical J → IsContactBound J R c → IsLagrangianCone L →
      ∀ i : Chord L × Bool, i.1.IsControlled C ε →
      ∀ T ∈ cylindricalTargets J, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → 2 * r ≤ r' →
      IsBoundedCurve T L R upperHalf {z | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} u →
      (∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate ((chordCylinders L).map i) η' u x t (2 * t)) →
        IsNearTranslate ((chordCylinders L).map i) η u x r r' := by
  obtain ⟨C, η₀, hC, hη₀, hA⟩ := exists_abs_halfAction_sub_le hC hε hc
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hπ := Real.pi_pos
  set K := 8 + 8 * C / Real.log 2 with hK
  have hK0 : 0 < K := by positivity
  set η' := min (min η₀ (1 / 2)) (min K⁻¹ (η / (3 + 2 * K))) with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη'2 : η' ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη'3 : K * η' ≤ 1 := by
    rw [← le_inv_mul_iff₀ hK0, mul_one]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη'4 : (3 + 2 * K) * η' ≤ η := by
    rw [← le_div_iff₀' (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η', hη'0, fun J L R hJ hcp hL i hi T hT u x r r' hr hrr' hu hwin => ?_⟩
  have hF := isFamily_cylindricalTargets hJ
  set V := (chordCylinders L).map i with hV
  set ℓ := (chordCylinders L).action i with hℓ
  have hwin' : ∀ t, r ≤ t → 2 * t ≤ r' → ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, t ≤ ‖z - x‖ →
    ‖z - x‖ ≤ 2 * t → relDist (u z) (scaleFibre s (V (z - x))) ≤ η' := hwin
  choose! s hs hnear using hwin'
  have hD {a b : ℝ} (ha : r ≤ a) (hb : b ≤ r') (z : ℂ) (_ : z ∈ upperHalf) (h1 : a ≤ ‖z - x‖)
      (h2 : ‖z - x‖ ≤ b) : z ∈ {z : ℂ | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} :=
    ⟨by linarith, by linarith⟩
  set q : ℝ → ℝ := fun ρ => (∫ t in (0 : ℝ)..Real.pi,
    Real.log ‖(u (x + ρ * Complex.exp (t * Complex.I))).2‖) - ℓ * Real.log ρ with hq
  have hVn {w : ℂ} : (V w).2 ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_chordCylinders_map]
    exact (Real.exp_pos _).ne')
  have hcov {ρ : ℝ} (h1 : r ≤ ρ) (h2 : ρ ≤ r') : ∃ t, r ≤ t ∧ 2 * t ≤ r' ∧ ρ ∈ Icc t (2 * t) := by
    rcases le_total (2 * ρ) r' with h | h
    · exact ⟨ρ, h1, h, le_rfl, by linarith⟩
    · exact ⟨r' / 2, by linarith, by linarith, by linarith, by linarith⟩
  have hqs {t ρ : ℝ} (h1 : r ≤ t) (h2 : 2 * t ≤ r') (hρ : ρ ∈ Icc t (2 * t)) :
      |q ρ - Real.pi * Real.log (s t)| ≤ 2 * Real.pi * η' := by
    have hρ0 : 0 < ρ := hr.trans_le (h1.trans hρ.1)
    have hm {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : ‖x + ρ * Complex.exp (θ * Complex.I) - x‖ = ρ := by
      simpa [Complex.norm_exp_ofReal_mul_I] using hρ0.le
    have hc : ContinuousOn (fun θ : ℝ => Real.log ‖(u (x + ρ * Complex.exp (θ * Complex.I))).2‖)
        (Icc 0 Real.pi) := by
      have h3 : MapsTo (fun θ : ℝ => (x : ℂ) + ρ * Complex.exp (θ * Complex.I)) (Icc 0 Real.pi)
          ({z : ℂ | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} ∩ upperHalf) := fun θ hθ =>
        ⟨hD (h1.trans hρ.1) (hρ.2.trans h2) _ (halfCircle_mem hρ0.le hθ x) (hm hθ).ge (hm hθ).le,
          halfCircle_mem hρ0.le hθ x⟩
      exact (hu.contDiffOn.continuousOn.comp (by fun_prop) h3).snd.norm.log
        fun θ hθ => norm_ne_zero_iff.2 (hu.mapsTo (h3 hθ))
    have h3 : q ρ - Real.pi * Real.log (s t) = ∫ θ in (0 : ℝ)..Real.pi,
        (Real.log ‖(u (x + ρ * Complex.exp (θ * Complex.I))).2‖ -
          (Real.log (s t) + ℓ / Real.pi * Real.log ρ)) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hπ.le)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, hq, sub_sub,
        sub_zero, sub_right_inj]
      field_simp
      ring
    rw [h3, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * η')
      fun θ hθ => ?_).trans_eq (by rw [sub_zero, abs_of_pos hπ]; ring)
    rw [uIoc_of_le hπ.le] at hθ
    have hθ := Ioc_subset_Icc_self hθ
    have h4 := abs_log_sub_le (smul_ne_zero (hs t h1 h2).ne' hVn) hη'2
      (hnear t h1 h2 _ (halfCircle_mem hρ0.le hθ x) (hρ.1.trans_eq (hm hθ).symm)
        ((hm hθ).trans_le hρ.2))
    have h5 : Real.log ‖(scaleFibre (s t) (V (x + ρ * Complex.exp (θ * Complex.I) - x))).2‖ =
        Real.log (s t) + ℓ / Real.pi * Real.log ρ := by
      rw [scaleFibre, norm_smul, Real.norm_of_nonneg (hs t h1 h2).le, norm_chordCylinders_map,
        Real.log_mul (hs t h1 h2).ne' (Real.exp_pos _).ne', Real.log_exp, hm hθ]
    rwa [h5] at h4
  have hmono : MonotoneOn (T.halfAction u x) (Icc r r') := fun a ha b hb hab =>
    hF.halfAction_le hL hT hu.toIsCurve (hr.trans_le ha.1) (hD ha.1 hb.2) hab
  have hqd (a b : ℝ) (h1 : r ≤ a) (h2 : a ≤ b) (h3 : b ≤ r') :
      q b - q a = ∫ ρ in a..b, ρ⁻¹ * (T.halfAction u x ρ - ℓ) := by
    have ha := hr.trans_le h1
    have h4 := hJ.integral_log_sub hT hu.toIsCurve ha h2 (hD h1 h3)
    have h5 : ContinuousOn (fun ρ : ℝ => ρ⁻¹) (uIcc a b) := continuousOn_id.inv₀ fun ρ hρ => by
      rw [uIcc_of_le h2] at hρ
      exact (ha.trans_le hρ.1).ne'
    have h6 : MonotoneOn (T.halfAction u x) (uIcc a b) := by
      rw [uIcc_of_le h2]
      exact hmono.mono (Icc_subset_Icc h1 h3)
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (h6.intervalIntegrable.continuousOn_mul h5)
      (intervalIntegrable_const.continuousOn_mul h5), ← h4, intervalIntegral.integral_mul_const,
      integral_inv_of_pos ha (ha.trans_le h2), Real.log_div (ha.trans_le h2).ne' ha.ne']
    simp only [hq]
    ring
  have hqA (a b : ℝ) (h1 : r ≤ a) (h2 : a ≤ b) (h3 : b ≤ r') :
      |q b - q a| ≤ C * (T.halfAction u x b - T.halfAction u x a) := by
    rcases h2.eq_or_lt with rfl | h2'
    · simp
    have ha := hr.trans_le h1
    obtain ⟨h4, h5⟩ := hF.integral_density hL hT hu.toIsCurve ha h2' (hD h1 h3)
    rw [hqd a b h1 h2 h3, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le h2 (ae_of_all _ fun ρ hρ => ?_)
      (h4.const_mul C)).trans ?_
    · have hρ0 := ha.trans hρ.1
      have hρ1 := h1.trans hρ.1.le
      have hρ2 := hρ.2.trans h3
      obtain ⟨t, ht, ht', htρ⟩ := hcov hρ1 hρ2
      have h6 := hA J L R hJ hcp hL i hi T hT _ u x ρ hρ0 hu
        (fun z hz h => hD hρ1 hρ2 z hz h.ge h.le) ⟨s t, hs t ht ht', fun z hz h6 h7 =>
          (hnear t ht ht' z hz (htρ.1.trans h6) (h7.trans htρ.2)).trans hη'1⟩
      simp only [sq, mul_assoc] at h6
      rw [intervalIntegral.integral_const_mul] at h6
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_le_iff₀ hρ0, Real.norm_eq_abs]
      exact h6.trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul]
      gcongr
  have key {ρ : ℝ} := abs_sub_le_of_windows hr hC hrr' (A := T.halfAction u x) (q := q) (ℓ := ℓ)
    (δ := 4 * Real.pi * η') hmono hqd hqA (fun t h1 h2 ρ hρ σ hσ => by
      have h3 := hqs h1 h2 hρ
      have h4 := hqs h1 h2 hσ
      rw [abs_sub_comm] at h4
      linarith [abs_sub_le (q ρ) (Real.pi * Real.log (s t)) (q σ)]) (ρ := ρ)
  refine ⟨s r, hs r le_rfl hrr', fun z hz h1 h2 => ?_⟩
  obtain ⟨t, ht, ht', htz⟩ := hcov h1 h2
  have h3 : |Real.log (s t) - Real.log (s r)| ≤ K * η' := by
    have h4 := abs_le.1 (hqs ht ht' htz)
    have h5 := abs_le.1 (key ⟨h1, h2⟩)
    have h6 := abs_le.1 (hqs le_rfl hrr' (ρ := 2 * r) ⟨by linarith, le_rfl⟩)
    have h7 : Real.pi * (K * η') = 2 * Real.pi * η' + (1 + 2 * C / Real.log 2) *
        (4 * Real.pi * η') + 2 * Real.pi * η' := by
      rw [hK]
      ring
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hπ <;> linarith
  have h4 : relDist (scaleFibre (s t) (V (z - x))) (scaleFibre (s r) (V (z - x))) ≤
      2 * (K * η') := by
    rw [relDist_scaleFibre_self hVn _ (hs r le_rfl hrr'), ← Real.exp_log (hs t ht ht'),
      ← Real.exp_log (hs r le_rfl hrr'), ← Real.exp_sub]
    exact (Real.abs_exp_sub_one_le (h3.trans hη'3)).trans (by linarith)
  have h5 := hnear t ht ht' z hz htz.1 htz.2
  refine (relDist_le (y := scaleFibre (s t) (V (z - x))) (smul_ne_zero (hs t ht ht').ne' hVn)
    (smul_ne_zero (hs r le_rfl hrr').ne' hVn) (u z)).trans ?_
  refine (add_le_add (mul_le_mul h5 (add_le_add_right h4 1) ?_ hη'0.le) h4).trans ?_
  · exact add_nonneg zero_le_one (relDist_nonneg _ _)
  · nlinarith

/-- There is no drift for one cylindrical structure and one chord. -/
theorem exists_isNearTranslate_of_forall (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    {i : Chord L × Bool} (hi : i.1.IsNondegenerate) {η : ℝ} (hη : 0 < η) :
    ∃ η' > 0, ∀ T ∈ cylindricalTargets J, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → 2 * r ≤ r' →
      IsBoundedCurve T L R upperHalf {z | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} u →
      (∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate ((chordCylinders L).map i) η' u x t (2 * t)) →
        IsNearTranslate ((chordCylinders L).map i) η u x r r' := by
  obtain ⟨C, ε, hε, h⟩ := hi.exists_isControlled hL
  obtain ⟨c, hc, hcp⟩ := hJ.exists_le_liouvillePairing_contactPart R
  obtain ⟨η', hη', h'⟩ := exists_isNearTranslate h.nonneg hε hc hη
  exact ⟨η', hη', h' J L R hJ hcp hL i h⟩

end KnotContact.Compactness
