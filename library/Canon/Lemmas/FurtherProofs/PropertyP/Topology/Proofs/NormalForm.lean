/-
A side outside which a map to the circle turns is made ready to be cut along a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Narrow
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubledSide
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Saturation

/-!
# The normal form of a side before it is cut

Let a map `E` to the circle turn outside a side and let `φ` be a sheet in the side.  Next to the
edge `E` is exchanged for a map that depends on the height alone except near its level `-1`, and the
sheet is narrowed.  Then there are fields that turn the one and keep the other, so the side is ready
to be cut.

## Main results

* `FurtherProofs.PropertyP.exists_turnRate_narrow`
* `FurtherProofs.PropertyP.isSheet_exp_narrowAngle`
* `FurtherProofs.PropertyP.IsSideSheet.exists_isReady`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {φ : N → ℂ} {c : ℝ} {x : N}

/-- The rate of the imaginary part of a map to the circle. -/
theorem rateAlong_im (X : N → EuclideanSpace ℝ (Fin 3)) (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) φ x)
    (hn : ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1) :
    rateAlong X (fun y => (φ y).im) x = turnRate X φ x * (φ x).re := by
  rw [(rateAlong_re_im hφ).2, complexRate_eq hφ hn]
  simp

/-- **Turn rates of narrowed maps.** -/
theorem exists_turnRate_narrow (hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ x)
    (hn : ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1) (hc : 1 ≤ c) :
    ∃ k : ℝ, (narrow c (φ x) = -1 → k = 0) ∧ (narrow c (φ x) ≠ -1 → 0 < k) ∧
      ∀ X, turnRate X (fun y => narrow c (φ y)) x = k * turnRate X φ x := by
  obtain ⟨k, hk, hk0, hk1⟩ := exists_narrow_speed hc hn.self_of_nhds
  refine ⟨k, hk0, hk1, fun X => ?_⟩
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) φ x := hφ.mdifferentiableAt (by simp)
  have hα : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => narrowAngle c (φ y)) x :=
    (contDiff_narrowAngle.contMDiff.contMDiffAt.comp x hφ).mdifferentiableAt (by simp)
  have h1 : rateAlong X (fun y => narrowAngle c (φ y)) x = (k - 1) * turnRate X φ x := by
    have h2 : rateAlong X (fun y => narrowAngle c (φ y)) x =
        fderiv ℝ (narrowAngle c) (φ x) (complexRate X φ x) := by
      rw [rateAlong, show (fun y => narrowAngle c (φ y)) = narrowAngle c ∘ φ from rfl,
        mfderiv_comp x (contDiff_narrowAngle.contMDiff.mdifferentiableAt (by simp)) hd,
        mfderiv_eq_fderiv]
      rfl
    rw [h2, complexRate_eq hd hn, mul_assoc, ← real_smul, map_smul, hk, smul_eq_mul, mul_comm]
  have h2 := turnRate_mul (X := X) (E := fun y => exp (narrowAngle c (φ y) * I)) (F := φ)
    ?_ hd (norm_exp_ofReal_mul_I _) hn.self_of_nhds
  · rw [turnRate_exp hα, h1] at h2
    exact h2.trans (by ring)
  · have h3 : HasDerivAt (fun t : ℝ => exp (t * I)) _ (narrowAngle c (φ x)) :=
      ((hasDerivAt_id _).ofReal_comp.mul_const I).cexp
    exact MDifferentiableAt.comp (g := fun t : ℝ => exp (t * I)) x
      h3.differentiableAt.mdifferentiableAt hα

/-- **The way to a narrow sheet.** While a sheet of a piece is narrowed, it stays a sheet. -/
theorem isSheet_exp_narrowAngle {P : Piece N} (H : P.IsSheet φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.IsSheet fun x => exp (t * narrowAngle c (φ x) * I) * φ x := by
  set Φ : N → ℂ := fun x => exp (t * narrowAngle c (φ x) * I) * φ x
  have h1 : ∀ x, 0 ≤ P.height x → Φ x = 1 → φ x = 1 :=
    fun x hx => eq_one_of_exp_narrowAngle (H.norm_eq_one x hx) ht
  have h2 : ∀ x, φ x = 1 → ∀ᶠ y in 𝓝 x, Φ y = φ y := fun x hx => by
    filter_upwards [H.contMDiff.continuous.continuousAt.eventually
      (narrowAngle_eventuallyEq (c := c) (z := φ x) (by simp [hx]) (by simp [hx]))] with y hy
    simp [Φ, hy]
  refine ⟨?_, fun x hx => ?_, fun x hx h3 => ?_, fun x hx h3 => ?_, fun x hx hs h3 => ?_,
    fun x hx h3 => H.ne_one_of_filled x hx (h1 x (P.filled_subset hx).1.ge h3)⟩
  · have h3 : ContDiff ℝ ∞ fun z : ℂ => exp (t * narrowAngle c z * I) * z :=
      (((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_narrowAngle)).mul
        contDiff_const).cexp).mul contDiff_id
    exact h3.contMDiff.comp H.contMDiff
  · show ‖exp (t * narrowAngle c (φ x) * I) * φ x‖ = 1
    rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, H.norm_eq_one x hx]
  · have h4 := h1 x hx h3
    rw [EventuallyEq.mfderiv_eq ((h2 x h4).mono fun y hy => congrArg im hy)]
    exact H.regular x hx h4
  · have h4 := h1 x hx.ge h3
    rw [EventuallyEq.mfderiv_eq ((h2 x h4).mono fun y hy =>
      congrArg (fun z : ℂ => (P.height y, z.im)) hy)]
    exact H.transverse x hx h4
  · have h4 := h1 x hx.ge h3
    rw [EventuallyEq.mfderiv_eq ((h2 x h4).mono fun y hy =>
      congrArg (fun z : ℂ => (P.height y, P.sign y, z.im)) hy)]
    exact H.transverse_sutures x hx hs h4

variable {h : N → ℝ} {E : N → ℂ}

/-- **The normal form of a side.**  A map `E` that turns outside a side is changed in a given
neighbourhood of the side, where its imaginary part keeps its sign, and a sheet is narrowed, so that
the side is ready to be cut. -/
theorem IsSideSheet.exists_isReady [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (Hφ : IsSideSheet h E φ) (H : TurnsOutside h E) {O : Set N} (hO : O ∈ 𝓝ˢ {x | 0 ≤ h x})
    (C : ℝ) :
    ∃ (E₁ : N → ℂ) (X Z : N → EuclideanSpace ℝ (Fin 3)) (c d : ℝ), C ≤ c ∧ 1 ≤ c ∧
      IsReady h E₁ (fun x => narrow c (φ x)) X Z d ∧
      (∀ x, x ∉ O ∨ 0 ≤ (E₁ x).re → E₁ =ᶠ[𝓝 x] E) ∧ (∀ x, E₁ x = -1 ↔ E x = -1) ∧
      ∀ x, ∃ r > 0, (E₁ x).im = r * (E x).im := by
  have hh := H.isCompactSide.contMDiff
  have hφi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    imCLM.contDiff.contMDiff.comp Hφ.contMDiff
  have hφr : Continuous fun y => (φ y).re := continuous_re.comp Hφ.contMDiff.continuous
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  obtain ⟨u, η₀, hη₀, hu, -, hu1⟩ := H.exists_halfAngle
  obtain ⟨r, hr, hr1, hrn, hrv⟩ := Hφ.exists_bound H hu fun x hx => (hu1 x (by linarith)).2
  obtain ⟨b, hb, hbk, hb0, hbr⟩ := exists_saturation hr
  -- the new tangent of half the angle
  set q : N → ℝ := fun x => Real.exp (-h x) * b (u x)
  have hexp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => Real.exp (-h x) :=
    (Real.contDiff_exp.comp contDiff_neg).contMDiff.comp hh
  have hbu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => b (u x) := hb.contMDiff.comp hu
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := hexp.mul hbu
  have hqr : ∀ (X : N → EuclideanSpace ℝ (Fin 3)) x, rateAlong X q x =
      Real.exp (-h x) * (deriv b (u x) * rateAlong X u x) - rateAlong X h x * q x := fun X x => by
    have h1 : deriv (fun t => Real.exp (-t)) (h x) = Real.exp (-h x) * -1 :=
      ((Real.hasDerivAt_exp (-h x)).comp (h x) (hasDerivAt_neg (h x))).deriv
    rw [rateAlong_mul X (hmd hexp x) (hmd hbu x),
      rateAlong_real_comp X (hb.differentiable (by simp) (u x)) (hmd hu x),
      rateAlong_real_comp X (f := fun t => Real.exp (-t)) (by fun_prop) (hmd hh x), h1]
    ring
  -- fields with given rates
  have hfield : ∀ c : Fin 3 → N → ℝ, (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c i)) →
      ∃ X : N → EuclideanSpace ℝ (Fin 3),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) ∧
        (∀ x, |h x| ≤ r → rateAlong X h x = c 0 x) ∧
        (∀ x, |h x| ≤ r → |u x| ≤ r → rateAlong X u x = c 1 x) ∧
        ∀ x, -r ≤ h x → 1 - r ≤ (φ x).re → rateAlong X (fun y => (φ y).im) x = c 2 x :=
    fun c hc => by
      obtain ⟨X, hX, h1⟩ := exists_field_of_rates (f := ![h, u, fun y => (φ y).im]) (c := c)
        (A := ![{x | |h x| ≤ r}, {x | |h x| ≤ r ∧ |u x| ≤ r}, {x | -r ≤ h x ∧ 1 - r ≤ (φ x).re}])
        (fun i => by fin_cases i <;> [exact hh; exact hu; exact hφi]) hc
        (fun i => by
          fin_cases i
          · exact isClosed_le hh.continuous.abs continuous_const
          · exact (isClosed_le hh.continuous.abs continuous_const).inter
              (isClosed_le hu.continuous.abs continuous_const)
          · exact (isClosed_le continuous_const hh.continuous).inter
              (isClosed_le continuous_const hφr))
        fun x w => by
          obtain ⟨v, h0, h1, h2⟩ := hrv x w
          exact ⟨v, fun i hi => by
            fin_cases i <;> [exact h0 hi; exact h1 hi.1 hi.2; exact h2 hi.1 hi.2]⟩
      exact ⟨X, hX, fun x hx => h1 0 x hx, fun x hx hx' => h1 1 x ⟨hx, hx'⟩,
        fun x hx hx' => h1 2 x ⟨hx, hx'⟩⟩
  obtain ⟨V, hV, hVh, hVu, hVφ⟩ := hfield ![fun x => -q x, fun x => deriv b (u x), fun _ => 0]
    (fun i => by
      fin_cases i
      · exact hq.neg
      · exact (contDiff_infty_iff_deriv.1 hb).2.contMDiff.comp hu
      · exact contMDiff_const)
  obtain ⟨Z, hZ, hZh, hZu, hZφ⟩ := hfield ![fun _ => 0, fun _ => 0, fun _ => 1]
    (fun i => by fin_cases i <;> exact contMDiff_const)
  have hVq : ∀ x, |h x| ≤ r → 0 < rateAlong V q x := fun x hx => by
    have h1 : deriv b (u x) * rateAlong V u x = deriv b (u x) ^ 2 := by
      rcases le_total |u x| r with h2 | h2
      · rw [hVu x hx h2, sq]
        rfl
      · rw [hbr _ h2, zero_mul, sq, zero_mul]
    have h2 : rateAlong V q x = Real.exp (-h x) * deriv b (u x) ^ 2 + q x ^ 2 := by
      rw [hqr, h1, hVh x hx]
      show _ - -q x * q x = _
      ring
    rw [h2]
    rcases eq_or_ne (u x) 0 with h3 | h3
    · rw [h3]
      positivity
    · obtain ⟨k, hk, hbk⟩ := hbk (u x)
      have h4 : q x ≠ 0 := by
        simp only [q, hbk]
        exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hk.ne' h3)
      positivity
  have hqE : ∀ x, -η₀ ≤ h x → ∃ r > 0, q x = r * -(E x).im := fun x hx => by
    obtain ⟨k, hk, hbk⟩ := hbk (u x)
    have h1 : 0 < 1 - (E x).re := by linarith [(hu1 x hx).1]
    refine ⟨Real.exp (-h x) * k / (1 - (E x).re), by positivity, ?_⟩
    simp only [q, hbk]
    rw [show u x = halfAngle (E x) from (hu1 x hx).2.self_of_nhds, halfAngle]
    ring
  obtain ⟨E₁, W, κ, η, δ, hκ, hη, hδ, hE₁, hn₁, hW, hold, hO₁, hre, hturn, hin, hsign⟩ :=
    H.exists_exchange hq hV (fun x hx => hVh x (by rw [hx, abs_zero]; exact hr.le))
      (fun x hx => hVq x (by rw [hx, abs_zero]; exact hr.le))
      (fun x hx => by
        obtain ⟨k, hk, h1⟩ := hqE x (by rw [hx]; linarith)
        rw [h1, mul_pos_iff_of_pos_left hk, neg_pos]
        exact ⟨Iff.rfl, by simp [hk.ne']⟩) (O := O ∩ {x | -η₀ < h x})
      (inter_mem (nhdsSet_mono (fun x (hx : h x = 0) => hx.ge) hO)
        ((isOpen_lt continuous_const hh.continuous).mem_nhdsSet.2
          fun x hx => (by rw [show h x = 0 from hx]; linarith : -η₀ < h x)))
  -- the new map next to the edge
  have hmap : ∀ x, -δ < h x → E₁ =ᶠ[𝓝 x] fun y => ofHalfAngle (κ * q y) := fun x hx => by
    filter_upwards [hh.continuous.continuousAt.eventually_const_lt hx] with y hy
    exact (hin y hy.le).1
  have hκq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => κ * q y := contMDiff_const.mul hq
  have hturn₁ : ∀ (Y : N → EuclideanSpace ℝ (Fin 3)) x, -δ < h x →
      turnRate Y E₁ x = 2 * (κ * rateAlong Y q x) / (1 + (κ * q x) ^ 2) := fun Y x hx => by
    rw [turnRate_congr (hmap x hx), turnRate_ofHalfAngle (hmd hκq x),
      rateAlong_mul Y (u := fun _ => κ) mdifferentiableAt_const (hmd hq x), rateAlong_const,
      mul_zero, add_zero]
  have hsgn : ∀ x, ∃ r > 0, (E₁ x).im = r * (E x).im := fun x => by
    rcases le_total (h x) (-η) with h1 | h1
    · exact ⟨1, one_pos, by rw [hold x h1, one_mul]⟩
    · refine hsign x (hqE x ?_)
      rcases le_total (h x) 0 with h2 | h2
      · exact le_of_lt (hO₁ x h1 h2).2
      · linarith
  set m : N → ℝ := fun x => 2 * κ / (1 + (κ * q x) ^ 2)
  have hm : ∀ x, 0 < m x := fun x => by positivity
  have hms : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ m := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => 2 * κ / (1 + t ^ 2) :=
      contDiff_const.div (by fun_prop) fun t => by positivity
    exact h1.contMDiff.comp hκq
  have hWV : ∀ x, -δ < h x → (∀ g, rateAlong (fun x => m x • W x) g x = m x * rateAlong V g x) ∧
      ∀ F, turnRate (fun x => m x • W x) F x = m x * turnRate V F x := fun x hx =>
    rates_of_eq_smul (by rw [(hin x hx.le).2])
  set d := min r (min η δ) / 2
  have hd : 0 < d := by positivity
  have hdm : d < min r (min η δ) := half_lt_self (by positivity)
  have hdr : d < r := hdm.trans_le (min_le_left _ _)
  have hdη : d < η := hdm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdδ : d < δ := hdm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set c := max C (max 1 r⁻¹)
  have hc : 1 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcr : ∀ x, -r ≤ h x → narrow c (φ x) ≠ -1 → 1 - r ≤ (φ x).re := fun x hx h1 => by
    by_contra! h2
    refine h1 (narrow_eq_neg_one (hrn x hx).self_of_nhds ?_)
    calc 1 = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
      _ ≤ c * (1 - (φ x).re) := by
        gcongr
        · exact (le_max_right _ _).trans (le_max_right _ _)
        · linarith
  refine ⟨E₁, fun x => m x • W x, Z, c, d, le_max_left _ _, hc, {
    isCompactSide := H.isCompactSide
    contMDiff_map := hE₁
    norm_map := hn₁
    re_map := fun x hx => (hre x (by linarith)).2
    contMDiff_sheet := contDiff_narrow.contMDiff.comp Hφ.contMDiff
    norm_sheet := fun x hx => norm_narrow.trans (hrn x (by linarith)).self_of_nhds
    contMDiff_along := hms.smul_section hW
    contMDiff_across := hZ
    pos := hd
    turn_along := fun x hx => ?_
    height_along := fun x hx => ?_
    sheet_along := fun x hx => ?_
    sheet_across := fun x hx h1 => ?_
    edge_across := fun x hx h1 => ?_ }, fun x hx => ?_, fun x => ?_, hsgn⟩
  · have h1 := rates_of_eq_smul (X := fun x => m x • W x) (Y := W) (x := x) rfl
    rw [h1.2]
    refine mul_pos (hm x) ?_
    rcases le_or_gt (h x) 0 with h2 | h2
    · exact hturn x h2
    · rw [hturn₁ W x (by linarith)]
      have h3 : rateAlong W q x = rateAlong V q x := by
        rw [rateAlong, (hin x (by linarith)).2]
        rfl
      have h4 := hVq x (by rw [abs_of_pos h2]; linarith)
      rw [h3]
      positivity
  · have h1 : -δ < h x := by linarith [(abs_le.1 hx).1]
    rw [(hWV x h1).1, hVh x (by linarith), (hin x h1.le).1]
    show m x * -q x = -(2 * (κ * q x)) / (1 + (κ * q x) ^ 2)
    ring
  · have h1 := (abs_le.1 hx).1
    rw [(hWV x (by linarith)).2]
    obtain ⟨k, hk0, -, hk⟩ := exists_turnRate_narrow (Hφ.contMDiff x) (hrn x (by linarith)) hc
    rw [hk]
    by_cases h2 : narrow c (φ x) = -1
    · rw [hk0 h2, zero_mul, mul_zero]
    · have h3 := hcr x (by linarith) h2
      have h4 := rateAlong_im V ((Hφ.contMDiff x).mdifferentiableAt (by simp)) (hrn x (by linarith))
      rw [hVφ x (by linarith) h3] at h4
      have h5 : turnRate V φ x = 0 := (mul_eq_zero.1 h4.symm).resolve_right (by linarith)
      rw [h5, mul_zero, mul_zero]
  · obtain ⟨k, -, hk1, hk⟩ := exists_turnRate_narrow (Hφ.contMDiff x) (hrn x (by linarith)) hc
    rw [hk]
    have h3 := hcr x (by linarith) h1
    have h4 : 1 = turnRate Z φ x * (φ x).re := (hZφ x (by linarith) h3).symm.trans
      (rateAlong_im Z ((Hφ.contMDiff x).mdifferentiableAt (by simp)) (hrn x (by linarith)))
    exact mul_pos (hk1 h1) (pos_of_mul_pos_left (one_pos.trans_eq h4) (by linarith))
  · have h2 := (abs_le.1 hx).1
    have h3 : rateAlong Z h x = 0 := hZh x (by linarith)
    refine ⟨h3, ?_⟩
    have h4 : deriv b (u x) * rateAlong Z u x = 0 := by
      rcases le_total |u x| r with h5 | h5
      · rw [hZu x (by linarith) h5]
        exact mul_zero _
      · rw [hbr _ h5, zero_mul]
    rw [hturn₁ Z x (by linarith), hqr, h4, h3]
    simp
  · have h1 : h x < -η := by
      by_contra! h1
      rcases hx with hx | hx
      · rcases le_total (h x) 0 with h2 | h2
        · exact hx (hO₁ x h1 h2).1
        · exact hx (subset_of_mem_nhdsSet hO h2)
      · exact hx.not_gt (hre x h1).2
    filter_upwards [hh.continuous.continuousAt.eventually_lt_const h1] with y hy
    exact hold y hy.le
  · rcases le_total (h x) (-η) with h1 | h1
    · rw [hold x h1]
    · obtain ⟨k, hk, hk1⟩ := hsgn x
      rw [eq_neg_one_iff (hn₁ x) (hre x h1).2, eq_neg_one_iff (H.norm_eq_one x) (hre x h1).1, hk1]
      simp [hk.ne']

end FurtherProofs.PropertyP

end
