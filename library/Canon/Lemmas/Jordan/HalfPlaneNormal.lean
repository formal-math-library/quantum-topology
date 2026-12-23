/-
Homeomorphisms of the plane that are the identity below a horizontal line: the Alexander trick
towards the end `im → +∞`, and the extension of an embedding of a closed upper half plane onto
a closed upper half plane to a homeomorphism of the plane.
-/
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# Normal forms in a half plane

The end `im → +∞` of the upper half plane is the model of a cusp of a surface in the
coordinates of its universal cover.  This file has the two elementary steps of the
normalisation of a homeomorphism near a cusp.

## Main results

* `Jordan.exists_isotopy_of_forall_im_le`: the Alexander trick towards the cusp.  A
  homeomorphism of the plane which is the identity on a lower half plane is the end of a
  continuous family starting at the identity whose members are conjugates of it by vertical
  translations.
* `Jordan.exists_homeomorph_of_halfPlane`: a continuous injective map of the closed half plane
  `R₀ ≤ im` onto the closed half plane `ρ ≤ im` which moves the boundary line monotonically
  extends to a homeomorphism of the plane which is the identity on the half plane `im ≤ ε`,
  with an explicit formula on the band between.
-/

open Set Metric Topology Complex

namespace Jordan

/-! ### The Alexander trick towards the cusp -/

/-- **The Alexander trick towards a cusp.**  A homeomorphism `B` of the plane which is the
identity on the half plane `im ≤ ε` is the end of a continuous family of maps starting at the
identity, each member of which is the identity or the conjugate `w ↦ B (w - c i) + c i` of `B`
by an upward translation. -/
theorem exists_isotopy_of_forall_im_le (B : ℂ ≃ₜ ℂ) {ε : ℝ} (hB : ∀ w : ℂ, w.im ≤ ε → B w = w) :
    ∃ F : C(unitInterval × ℂ, ℂ), (∀ w, F (0, w) = w) ∧ (∀ w, F (1, w) = B w) ∧
      ∀ t : unitInterval, (∀ w, F (t, w) = w) ∨
        ∃ c : ℝ, 0 ≤ c ∧ ∀ w, F (t, w) = B (w - c * I) + c * I := by
  classical
  let c : unitInterval → ℝ := fun t => 1 / (t : ℝ) - 1
  let f : unitInterval × ℂ → ℂ := fun p =>
    if (p.1 : ℝ) = 0 then p.2 else B (p.2 - c p.1 * I) + c p.1 * I
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, w⟩
    by_cases ht : (t : ℝ) = 0
    · have hopen : IsOpen {p : unitInterval × ℂ | (p.1 : ℝ) * (p.2.im - ε + 1) < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      have hmem : (t, w) ∈ {p : unitInterval × ℂ | (p.1 : ℝ) * (p.2.im - ε + 1) < 1} := by
        simp [ht]
      have heq : ∀ p ∈ {p : unitInterval × ℂ | (p.1 : ℝ) * (p.2.im - ε + 1) < 1}, f p = p.2 := by
        rintro ⟨s, z⟩ hp
        by_cases hs : (s : ℝ) = 0
        · exact if_pos hs
        · have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
          have hp' : (s : ℝ) * (z.im - ε + 1) < 1 := hp
          have h1 : z.im - ε + 1 < 1 / (s : ℝ) := by
            rw [lt_div_iff₀ hs0]
            linarith
          have him : (z - c s * I).im ≤ ε := by
            simp only [c, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero]
            linarith
          have hfp : f (s, z) = B (z - c s * I) + c s * I := if_neg hs
          rw [hfp, hB _ him]
          ring
      exact continuousAt_snd.congr
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq).symm
    · have hopen : IsOpen {p : unitInterval × ℂ | (p.1 : ℝ) ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      have hc : ContinuousOn (fun p : unitInterval × ℂ => ((c p.1 : ℝ) : ℂ))
          {p : unitInterval × ℂ | (p.1 : ℝ) ≠ 0} :=
        continuous_ofReal.comp_continuousOn
          ((continuousOn_const.div (by fun_prop) fun p hp => hp).sub continuousOn_const)
      have hcont : ContinuousOn (fun p : unitInterval × ℂ => B (p.2 - c p.1 * I) + c p.1 * I)
          {p : unitInterval × ℂ | (p.1 : ℝ) ≠ 0} :=
        (B.continuous.comp_continuousOn
          (continuous_snd.continuousOn.sub (hc.mul continuousOn_const))).add
          (hc.mul continuousOn_const)
      have heq : ∀ p ∈ {p : unitInterval × ℂ | (p.1 : ℝ) ≠ 0},
          f p = B (p.2 - c p.1 * I) + c p.1 * I := fun p hp => if_neg hp
      exact (hcont.continuousAt (hopen.mem_nhds ht)).congr
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds ht) heq).symm
  refine ⟨⟨f, hf⟩, fun w => ?_, fun w => ?_, fun t => ?_⟩
  · exact if_pos Set.Icc.coe_zero
  · have h1 : f (1, w) = B (w - c 1 * I) + c 1 * I :=
      if_neg (by
        show ((1 : unitInterval) : ℝ) ≠ 0
        rw [Set.Icc.coe_one]
        exact one_ne_zero)
    have hc1 : c 1 = 0 := by simp [c]
    show f (1, w) = B w
    rw [h1, hc1]
    simp
  · by_cases ht : (t : ℝ) = 0
    · exact Or.inl fun w => if_pos ht
    · refine Or.inr ⟨c t, ?_, fun w => if_neg ht⟩
      have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have h1 : 1 ≤ 1 / (t : ℝ) := by
        rw [le_div_iff₀ ht0]
        linarith [t.2.2]
      simp only [c]
      linarith

/-! ### Extending an embedding of a half plane -/

section Extend

variable {m : ℂ → ℂ} {R₀ ρ ε : ℝ}

/-- **Extension of an embedding of a half plane.**  Let `m` map the closed half plane
`R₀ ≤ im` continuously and injectively onto the closed half plane `ρ ≤ im`, the line
`im = R₀` going to the line `im = ρ` by an increasing function `h` of the real part.  For
`ε` below `R₀` and `ρ` there is a homeomorphism of the plane which is `m` on the half plane
`R₀ ≤ im`, the identity on the half plane `im ≤ ε`, and on the band between, where
`s = (im w - ε) / (R₀ - ε)`, the map `x + i y ↦ ((1 - s) x + s h(x)) + i (ε + s (ρ - ε))`. -/
theorem exists_homeomorph_of_halfPlane (hε : ε < R₀) (hρ : ε < ρ)
    (hc : ContinuousOn m {w | R₀ ≤ w.im}) (hinj : InjOn m {w | R₀ ≤ w.im})
    (himg : m '' {w | R₀ ≤ w.im} = {w | ρ ≤ w.im})
    (hline : ∀ w : ℂ, R₀ ≤ w.im → ((m w).im = ρ ↔ w.im = R₀))
    (hmono : StrictMono fun x : ℝ => (m (x + R₀ * I)).re) :
    ∃ C : ℂ ≃ₜ ℂ, (∀ w : ℂ, R₀ ≤ w.im → C w = m w) ∧ (∀ w : ℂ, w.im ≤ ε → C w = w) ∧
      ∀ w : ℂ, ε ≤ w.im → w.im ≤ R₀ → C w =
        (((1 - (w.im - ε) / (R₀ - ε)) * w.re +
            (w.im - ε) / (R₀ - ε) * (m (w.re + R₀ * I)).re : ℝ) : ℂ) +
          ((ε + (w.im - ε) / (R₀ - ε) * (ρ - ε) : ℝ) : ℂ) * I := by
  classical
  have hRε : 0 < R₀ - ε := sub_pos.2 hε
  have hρε : 0 < ρ - ε := sub_pos.2 hρ
  set h : ℝ → ℝ := fun x => (m (x + R₀ * I)).re with hh_def
  have hh : Continuous h :=
    continuous_re.comp (hc.comp_continuous (by fun_prop) fun x => by
      show R₀ ≤ ((x : ℂ) + R₀ * I).im
      simp)
  set g : ℂ → ℂ := fun w =>
    (((1 - (w.im - ε) / (R₀ - ε)) * w.re + (w.im - ε) / (R₀ - ε) * h w.re : ℝ) : ℂ) +
      ((ε + (w.im - ε) / (R₀ - ε) * (ρ - ε) : ℝ) : ℂ) * I with hg_def
  have hg : Continuous g :=
    (continuous_ofReal.comp (((continuous_const.sub
      ((continuous_im.sub continuous_const).div_const _)).mul continuous_re).add
        (((continuous_im.sub continuous_const).div_const _).mul (hh.comp continuous_re)))).add
      ((continuous_ofReal.comp (continuous_const.add
        (((continuous_im.sub continuous_const).div_const _).mul continuous_const))).mul
          continuous_const)
  have hgre : ∀ w : ℂ, (g w).re =
      (1 - (w.im - ε) / (R₀ - ε)) * w.re + (w.im - ε) / (R₀ - ε) * h w.re := fun w => by
    simp only [hg_def, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hgim : ∀ w : ℂ, (g w).im = ε + (w.im - ε) / (R₀ - ε) * (ρ - ε) := fun w => by
    simp only [hg_def, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  have hgtop : ∀ w : ℂ, w.im = R₀ → g w = m w := by
    intro w hw
    have hw' : (w.re : ℂ) + R₀ * I = w := by
      apply Complex.ext <;> simp [hw]
    have h1 : (w.im - ε) / (R₀ - ε) = 1 := by
      rw [hw]
      exact div_self hRε.ne'
    apply Complex.ext
    · rw [hgre, h1, hh_def]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      rw [hw']
    · rw [hgim, h1, (hline w hw.ge).2 hw]
      ring
  have hgbot : ∀ w : ℂ, w.im = ε → g w = w := by
    intro w hw
    apply Complex.ext
    · rw [hgre, hw]
      simp
    · rw [hgim, hw]
      simp
  set k : ℂ → ℂ := fun w => if R₀ ≤ w.im then m w else if ε ≤ w.im then g w else w with hk_def
  have hk1 : ∀ w : ℂ, R₀ ≤ w.im → k w = m w := fun w hw => if_pos hw
  have hk2 : ∀ w : ℂ, ε ≤ w.im → w.im ≤ R₀ → k w = g w := by
    intro w hw hw'
    by_cases hR : R₀ ≤ w.im
    · rw [hk1 w hR, hgtop w (le_antisymm hw' hR)]
    · rw [hk_def]
      simp only [if_neg hR, if_pos hw]
  have hk3 : ∀ w : ℂ, w.im ≤ ε → k w = w := by
    intro w hw
    rcases hw.lt_or_eq with hlt | heq
    · rw [hk_def]
      simp only [if_neg (not_le.2 (hlt.trans hε)), if_neg (not_le.2 hlt)]
    · rw [hk2 w heq.ge (heq.le.trans hε.le), hgbot w heq]
  have hkc : Continuous k := by
    have c1 : IsClosed {w : ℂ | R₀ ≤ w.im} := isClosed_le continuous_const continuous_im
    have c2 : IsClosed {w : ℂ | ε ≤ w.im ∧ w.im ≤ R₀} :=
      (isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_im continuous_const)
    have c3 : IsClosed {w : ℂ | w.im ≤ ε} := isClosed_le continuous_im continuous_const
    have e1 : ContinuousOn k {w : ℂ | R₀ ≤ w.im} := hc.congr fun w hw => hk1 w hw
    have e2 : ContinuousOn k {w : ℂ | ε ≤ w.im ∧ w.im ≤ R₀} :=
      hg.continuousOn.congr fun w hw => hk2 w hw.1 hw.2
    have e3 : ContinuousOn k {w : ℂ | w.im ≤ ε} :=
      continuousOn_id.congr fun w hw => hk3 w hw
    have hcov : ({w : ℂ | R₀ ≤ w.im} ∪ {w : ℂ | ε ≤ w.im ∧ w.im ≤ R₀}) ∪ {w : ℂ | w.im ≤ ε} =
        univ := by
      ext w
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases le_total R₀ w.im with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_total ε w.im with h2 | h2
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
        · exact Or.inr h2
    have := (e1.union_of_isClosed e2 c1 c2).union_of_isClosed e3 (c1.union c2) c3
    rw [hcov] at this
    exact continuousOn_univ.1 this
  -- the three regions are recognised by the height of the value
  have hval1 : ∀ w : ℂ, R₀ ≤ w.im → ρ ≤ (k w).im := by
    intro w hw
    rw [hk1 w hw]
    have : m w ∈ m '' {w : ℂ | R₀ ≤ w.im} := mem_image_of_mem m hw
    rw [himg] at this
    exact this
  have hs : ∀ w : ℂ, ε ≤ w.im → w.im < R₀ →
      0 ≤ (w.im - ε) / (R₀ - ε) ∧ (w.im - ε) / (R₀ - ε) < 1 := fun w hw hw' =>
    ⟨div_nonneg (sub_nonneg.2 hw) hRε.le, (div_lt_one hRε).2 (by linarith)⟩
  have hval2 : ∀ w : ℂ, ε ≤ w.im → w.im < R₀ → ε ≤ (k w).im ∧ (k w).im < ρ := by
    intro w hw hw'
    rw [hk2 w hw hw'.le, hgim]
    obtain ⟨h0, h1⟩ := hs w hw hw'
    constructor
    · nlinarith
    · nlinarith
  have hreg1 : ∀ w : ℂ, ρ ≤ (k w).im → R₀ ≤ w.im := by
    intro w hw
    by_contra hcon
    rw [not_le] at hcon
    rcases le_or_gt ε w.im with h2 | h2
    · exact absurd hw (not_le.2 (hval2 w h2 hcon).2)
    · rw [hk3 w h2.le] at hw
      linarith
  have hreg3 : ∀ w : ℂ, (k w).im < ε → w.im < ε := by
    intro w hw
    by_contra hcon
    rw [not_lt] at hcon
    rcases le_or_gt R₀ w.im with h2 | h2
    · linarith [hval1 w h2]
    · linarith [(hval2 w hcon h2).1]
  have hkinj : Function.Injective k := by
    intro w w' hww
    rcases le_or_gt ρ (k w).im with h1 | h1
    · have hw := hreg1 w h1
      have hw' := hreg1 w' (hww ▸ h1)
      rw [hk1 w hw, hk1 w' hw'] at hww
      exact hinj hw hw' hww
    · rcases lt_or_ge (k w).im ε with h2 | h2
      · have hw := hreg3 w h2
        have hw' := hreg3 w' (hww ▸ h2)
        rwa [hk3 w hw.le, hk3 w' hw'.le] at hww
      · have hband : ∀ z : ℂ, ε ≤ (k z).im → (k z).im < ρ → ε ≤ z.im ∧ z.im < R₀ := by
          intro z hz1 hz2
          constructor
          · by_contra hcon
            rw [not_le] at hcon
            rw [hk3 z hcon.le] at hz1
            linarith
          · by_contra hcon
            rw [not_lt] at hcon
            linarith [hval1 z hcon]
        obtain ⟨hw1, hw2⟩ := hband w h2 h1
        obtain ⟨hw1', hw2'⟩ := hband w' (hww ▸ h2) (hww ▸ h1)
        rw [hk2 w hw1 hw2.le, hk2 w' hw1' hw2'.le] at hww
        have him := congrArg Complex.im hww
        rw [hgim, hgim] at him
        have hs_eq : (w.im - ε) / (R₀ - ε) = (w'.im - ε) / (R₀ - ε) :=
          mul_right_cancel₀ hρε.ne' (add_left_cancel him)
        have him_eq : w.im = w'.im := by
          have := (div_left_inj' hRε.ne').1 hs_eq
          linarith
        have hre := congrArg Complex.re hww
        rw [hgre, hgre, ← hs_eq] at hre
        obtain ⟨h0, h1'⟩ := hs w hw1 hw2
        have hre_eq : w.re = w'.re := by
          rcases lt_trichotomy w.re w'.re with hlt | heq | hgt
          · have := hmono hlt
            have hm : h w.re < h w'.re := this
            nlinarith
          · exact heq
          · have := hmono hgt
            have hm : h w'.re < h w.re := this
            nlinarith
        exact Complex.ext hre_eq him_eq
  have hhsurj : Function.Surjective h := by
    intro c
    have hv : ((c : ℂ) + ρ * I) ∈ m '' {w : ℂ | R₀ ≤ w.im} := by
      rw [himg]
      show ρ ≤ ((c : ℂ) + ρ * I).im
      simp
    obtain ⟨w, hw, hwv⟩ := hv
    have him : w.im = R₀ := (hline w hw).1 (by rw [hwv]; simp)
    have hw' : (w.re : ℂ) + R₀ * I = w := by
      apply Complex.ext <;> simp [him]
    refine ⟨w.re, ?_⟩
    show (m (w.re + R₀ * I)).re = c
    rw [hw', hwv]
    simp
  have hksurj : Function.Surjective k := by
    intro v
    rcases le_or_gt ρ v.im with h1 | h1
    · have hv : v ∈ m '' {w : ℂ | R₀ ≤ w.im} := by
        rw [himg]
        exact h1
      obtain ⟨w, hw, hwv⟩ := hv
      exact ⟨w, by rw [hk1 w hw, hwv]⟩
    · rcases lt_or_ge v.im ε with h2 | h2
      · exact ⟨v, hk3 v h2.le⟩
      · set s : ℝ := (v.im - ε) / (ρ - ε) with hs_def
        have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 h2) hρε.le
        have hs1 : s < 1 := (div_lt_one hρε).2 (by linarith)
        obtain ⟨x₀, hx₀⟩ := hhsurj v.re
        have hQ : Continuous fun x : ℝ => (1 - s) * x + s * h x :=
          (continuous_const.mul continuous_id).add (continuous_const.mul hh)
        have hmon : Monotone h := hmono.monotone
        have hlow : (1 - s) * min v.re x₀ + s * h (min v.re x₀) ≤ v.re := by
          have e1 : min v.re x₀ ≤ v.re := min_le_left _ _
          have e2 : h (min v.re x₀) ≤ v.re := hx₀ ▸ hmon (min_le_right _ _)
          nlinarith
        have hhigh : v.re ≤ (1 - s) * max v.re x₀ + s * h (max v.re x₀) := by
          have e1 : v.re ≤ max v.re x₀ := le_max_left _ _
          have e2 : v.re ≤ h (max v.re x₀) := hx₀ ▸ hmon (le_max_right _ _)
          nlinarith
        obtain ⟨x, -, hx⟩ := intermediate_value_Icc (min_le_max (a := v.re) (b := x₀))
          hQ.continuousOn ⟨hlow, hhigh⟩
        have hx' : (1 - s) * x + s * h x = v.re := hx
        set w : ℂ := (x : ℂ) + ((ε + s * (R₀ - ε) : ℝ) : ℂ) * I with hw_def
        have hwre : w.re = x := by simp [hw_def]
        have hwim : w.im = ε + s * (R₀ - ε) := by simp [hw_def]
        have hw1 : ε ≤ w.im := by
          rw [hwim]
          nlinarith
        have hw2 : w.im ≤ R₀ := by
          rw [hwim]
          nlinarith
        have hsw : (w.im - ε) / (R₀ - ε) = s := by
          rw [hwim, add_sub_cancel_left, mul_div_assoc, div_self hRε.ne', mul_one]
        refine ⟨w, ?_⟩
        rw [hk2 w hw1 hw2]
        apply Complex.ext
        · rw [hgre, hsw, hwre, hx']
        · rw [hgim, hsw, hs_def]
          field_simp
          ring
  obtain ⟨C, hC⟩ := exists_homeomorph_of_bijective hkc ⟨hkinj, hksurj⟩
  refine ⟨C, fun w hw => ?_, fun w hw => ?_, fun w hw hw' => ?_⟩
  · rw [hC, hk1 w hw]
  · rw [hC, hk3 w hw]
  · rw [hC, hk2 w hw hw']

end Extend

end Jordan
