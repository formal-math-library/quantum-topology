/-
An embedding of a closed half strip into the half strip which keeps the two boundary rays and
goes to infinity with the height is undone, on its image, by the end of a family of
homeomorphisms of the plane which preserve the strip and fix a lower half plane.
-/
import Canon.Lemmas.Jordan.HalfPlaneNormal
import Canon.Lemmas.Jordan.ConvexCrosscut

/-!
# Embeddings of a half strip

The half strip `0 ≤ re ≤ 1`, `0 < im` with the end `im → +∞` is the model of a cusp on the
boundary of a surface.  This file normalises an embedding of a closed half strip
`R₀ ≤ im` into the half strip which preserves the two boundary rays and is proper towards the
end: the image of the bottom segment is moved to a straight segment by a homeomorphism of a
rectangle, made horizontal by a shear, and the embedding is then extended to a homeomorphism of
the plane to which the Alexander trick towards the end applies.

## Main results

* `Jordan.image_halfPlane_eq_of_isClosed`: a continuous injective map of a closed half plane
  with closed image which maps the boundary line onto a horizontal line and one point above it
  maps the half plane onto the half plane above that line.
* `Jordan.image_Ici_eq_of_injOn`: a continuous injective real function on a closed ray that
  goes to infinity maps the ray onto the ray from its initial value.
* `Jordan.exists_homeomorph_shear`: the vertical shear which moves a broken line to a
  horizontal line.
* `Jordan.exists_isotopy_halfStrip`: the family of homeomorphisms of the plane, preserving the
  strip and fixing a lower half plane, whose end undoes a proper embedding of a half strip.
-/

open Set Metric Topology Complex

namespace Jordan

/-! ### Maps of a half plane and of a ray -/

/-- A continuous injective map of the closed half plane `R₀ ≤ im` with closed image which maps
the boundary line onto the line `im = ρ` and some point of the open half plane above this line
maps the half plane onto the half plane `ρ ≤ im`, and only the boundary line to the line. -/
theorem image_halfPlane_eq_of_isClosed {f : ℂ → ℂ} {R₀ ρ : ℝ}
    (hc : ContinuousOn f {w | R₀ ≤ w.im}) (hinj : InjOn f {w | R₀ ≤ w.im})
    (hline : f '' {w | w.im = R₀} = {w | w.im = ρ})
    (hclosed : IsClosed (f '' {w | R₀ ≤ w.im}))
    (hup : ∃ w : ℂ, R₀ < w.im ∧ ρ < (f w).im) :
    f '' {w | R₀ ≤ w.im} = {w | ρ ≤ w.im} ∧
      ∀ w : ℂ, R₀ ≤ w.im → ((f w).im = ρ ↔ w.im = R₀) := by
  have hU : IsOpen {w : ℂ | R₀ < w.im} := isOpen_lt continuous_const continuous_im
  have hUH : {w : ℂ | R₀ < w.im} ⊆ {w | R₀ ≤ w.im} := fun w hw =>
    show R₀ ≤ w.im from le_of_lt hw
  have hUconn : IsPreconnected {w : ℂ | R₀ < w.im} := (convex_halfSpace_im_gt R₀).isPreconnected
  have hmiss : ∀ w : ℂ, R₀ < w.im → (f w).im ≠ ρ := by
    intro w hw h
    have h1 : f w ∈ f '' {w | w.im = R₀} := by
      rw [hline]
      exact h
    obtain ⟨w', hw', hww⟩ := h1
    have hw'' : w'.im = R₀ := hw'
    have h3 := hinj (show R₀ ≤ w'.im from hw''.ge) hw.le hww
    rw [h3] at hw''
    exact hw.ne' hw''
  have himg_conn : IsPreconnected (f '' {w : ℂ | R₀ < w.im}) := hUconn.image f (hc.mono hUH)
  obtain ⟨w₀, hw₀, hw₀'⟩ := hup
  have habove : f '' {w : ℂ | R₀ < w.im} ⊆ {v | ρ < v.im} := by
    refine himg_conn.subset_left_of_subset_union (u := {v : ℂ | ρ < v.im})
      (v := {v : ℂ | v.im < ρ}) (isOpen_lt continuous_const continuous_im)
      (isOpen_lt continuous_im continuous_const) ?_ ?_ ⟨f w₀, mem_image_of_mem f hw₀, hw₀'⟩
    · exact Set.disjoint_left.2 fun v (h1 : ρ < v.im) (h3 : v.im < ρ) => lt_asymm h1 h3
    · rintro _ ⟨w, hw, rfl⟩
      rcases lt_trichotomy ρ (f w).im with h | h | h
      · exact Or.inl h
      · exact absurd h.symm (hmiss w hw)
      · exact Or.inr h
  have hiff : ∀ w : ℂ, R₀ ≤ w.im → ((f w).im = ρ ↔ w.im = R₀) := by
    intro w hw
    constructor
    · intro h
      by_contra hne
      exact hmiss w (lt_of_le_of_ne hw (Ne.symm hne)) h
    · intro h
      have h1 : f w ∈ f '' {w | w.im = R₀} := mem_image_of_mem f h
      rw [hline] at h1
      exact h1
  refine ⟨Subset.antisymm ?_ ?_, hiff⟩
  · rintro _ ⟨w, hw, rfl⟩
    show ρ ≤ (f w).im
    rcases (show R₀ ≤ w.im from hw).lt_or_eq with h | h
    · exact (show ρ < (f w).im from habove (mem_image_of_mem f h)).le
    · exact ((hiff w hw).2 h.symm).ge
  · intro v hv
    rcases (show ρ ≤ v.im from hv).lt_or_eq with h | h
    · have hO₁ : IsOpen (f '' {w : ℂ | R₀ < w.im}) :=
        Complex.isOpen_image_of_continuousOn_of_injOn hU (hc.mono hUH) (hinj.mono hUH)
      have hVconn : IsPreconnected {v : ℂ | ρ < v.im} :=
        (convex_halfSpace_im_gt ρ).isPreconnected
      have hsub : {v : ℂ | ρ < v.im} ⊆ f '' {w : ℂ | R₀ < w.im} := by
        refine hVconn.subset_left_of_subset_union hO₁ hclosed.isOpen_compl ?_ ?_
          ⟨f w₀, hw₀', mem_image_of_mem f hw₀⟩
        · exact Set.disjoint_left.2 fun v h1 h3 => h3 (image_mono hUH h1)
        · intro v hv
          by_cases hvf : v ∈ f '' {w | R₀ ≤ w.im}
          · obtain ⟨w, hw, rfl⟩ := hvf
            refine Or.inl (mem_image_of_mem f
              (show R₀ < w.im from lt_of_le_of_ne hw fun heq => ?_))
            exact (ne_of_gt (show ρ < (f w).im from hv)) ((hiff w hw).2 heq.symm)
          · exact Or.inr hvf
      exact image_mono hUH (hsub h)
    · have h1 : v ∈ f '' {w | w.im = R₀} := by
        rw [hline]
        exact h.symm
      obtain ⟨w, hw, rfl⟩ := h1
      exact ⟨w, (show w.im = R₀ from hw).ge, rfl⟩

/-- A real function which is continuous and injective on a closed ray and goes to infinity
along it maps the ray onto the closed ray from its initial value. -/
theorem image_Ici_eq_of_injOn {g : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn g (Ici a))
    (hinj : InjOn g (Ici a)) (hprop : ∀ M : ℝ, ∃ R : ℝ, ∀ y, a ≤ y → R ≤ y → M ≤ g y) :
    g '' Ici a = Ici (g a) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    by_contra hlt
    have hlt' : g y < g a := not_le.1 hlt
    have hya : a ≤ y := hy
    obtain ⟨R, hR⟩ := hprop (g a)
    have h2 : g a ≤ g (max R y) := hR _ (hya.trans (le_max_right _ _)) (le_max_left _ _)
    obtain ⟨y', hy', hy'a⟩ := intermediate_value_Icc (le_max_right R y)
      (hc.mono fun t ht => hya.trans ht.1) ⟨hlt'.le, h2⟩
    have h3 := hinj (show a ≤ y' from hya.trans hy'.1) (show a ≤ a from le_rfl) hy'a
    rw [h3] at hy'
    have h4 : y = a := le_antisymm hy'.1 hya
    rw [h4] at hlt'
    exact lt_irrefl _ hlt'
  · intro c hc'
    obtain ⟨R, hR⟩ := hprop c
    have h2 : c ≤ g (max R a) := hR _ (le_max_right _ _) (le_max_left _ _)
    obtain ⟨y, hy, hyc⟩ := intermediate_value_Icc (le_max_right R a)
      (hc.mono fun t ht => ht.1) ⟨hc', h2⟩
    exact ⟨y, hy.1, hyc⟩

/-! ### The shear -/

/-- **A vertical shear.**  For heights `y₀`, `y₁` above `ε` and `ρ` above both there is a
homeomorphism of the plane which preserves the real part, does not lower the imaginary part,
fixes the half plane `im ≤ ε`, and carries the broken line of height `y₀` on `re ≤ 0`, `y₁` on
`1 ≤ re` and affine between onto the line `im = ρ`. -/
theorem exists_homeomorph_shear {ε y₀ y₁ ρ : ℝ} (h₀ : ε < y₀) (h₁ : ε < y₁) (hρ₀ : y₀ ≤ ρ)
    (hρ₁ : y₁ ≤ ρ) :
    ∃ Sh : ℂ ≃ₜ ℂ, (∀ w, (Sh w).re = w.re) ∧ (∀ w : ℂ, w.im ≤ ε → Sh w = w) ∧
      (∀ w, w.im ≤ (Sh w).im) ∧
      ∀ w : ℂ, w.im = y₀ + max 0 (min 1 w.re) * (y₁ - y₀) → (Sh w).im = ρ := by
  set Y : ℝ → ℝ := fun x => y₀ + max 0 (min 1 x) * (y₁ - y₀) with hY_def
  have hYc : Continuous Y :=
    continuous_const.add ((continuous_const.max (continuous_const.min continuous_id)).mul
      continuous_const)
  have hc01 : ∀ x : ℝ, 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hYε : ∀ x, ε < Y x := by
    intro x
    obtain ⟨h0, h1⟩ := hc01 x
    have e : Y x = (1 - max 0 (min 1 x)) * y₀ + max 0 (min 1 x) * y₁ := by
      simp only [hY_def]
      ring
    rw [e]
    rcases h1.lt_or_eq with h1' | h1'
    · nlinarith
    · rw [h1']
      linarith
  have hYρ : ∀ x, Y x ≤ ρ := by
    intro x
    obtain ⟨h0, h1⟩ := hc01 x
    have e : Y x = (1 - max 0 (min 1 x)) * y₀ + max 0 (min 1 x) * y₁ := by
      simp only [hY_def]
      ring
    rw [e]
    nlinarith
  set cl : ℝ → ℝ → ℝ := fun x y => max 0 (min 1 ((y - ε) / (Y x - ε))) with hcl_def
  have hcl0 : ∀ x y, 0 ≤ cl x y := fun x y => le_max_left _ _
  have hclmono : ∀ x y y', y ≤ y' → cl x y ≤ cl x y' := by
    intro x y y' hyy
    exact max_le_max le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 (hYε x)).le))
  have hcl_low : ∀ x y, y ≤ ε → cl x y = 0 := by
    intro x y hy
    have h1 : (y - ε) / (Y x - ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 (hYε x)).le
    exact max_eq_left ((min_le_right _ _).trans h1)
  have hcl_top : ∀ x, cl x (Y x) = 1 := by
    intro x
    simp only [hcl_def]
    rw [div_self (sub_pos.2 (hYε x)).ne', min_self]
    exact max_eq_right zero_le_one
  have hclc : Continuous fun w : ℂ => cl w.re w.im :=
    continuous_const.max (continuous_const.min
      ((continuous_im.sub continuous_const).div ((hYc.comp continuous_re).sub continuous_const)
        fun w => (sub_pos.2 (hYε w.re)).ne'))
  set k : ℂ → ℂ := fun w => w + (((ρ - Y w.re) * cl w.re w.im : ℝ) : ℂ) * I with hk_def
  have hkc : Continuous k :=
    continuous_id.add ((continuous_ofReal.comp
      ((continuous_const.sub (hYc.comp continuous_re)).mul hclc)).mul continuous_const)
  have hkre : ∀ w, (k w).re = w.re := fun w => by
    simp [hk_def]
  have hkim : ∀ w, (k w).im = w.im + (ρ - Y w.re) * cl w.re w.im := fun w => by
    simp [hk_def]
  have hkinj : Function.Injective k := by
    intro w w' hww
    have hre : w.re = w'.re := by
      rw [← hkre w, ← hkre w', hww]
    have him := congrArg Complex.im hww
    rw [hkim, hkim, ← hre] at him
    have hA : 0 ≤ ρ - Y w.re := sub_nonneg.2 (hYρ _)
    refine Complex.ext hre ?_
    rcases lt_trichotomy w.im w'.im with hlt | heq | hgt
    · have := hclmono w.re _ _ hlt.le
      nlinarith
    · exact heq
    · have := hclmono w.re _ _ hgt.le
      nlinarith
  have hksurj : Function.Surjective k := by
    intro v
    have hA : 0 ≤ ρ - Y v.re := sub_nonneg.2 (hYρ _)
    rcases le_or_gt v.im ε with hv | hv
    · refine ⟨v, Complex.ext (hkre v) ?_⟩
      rw [hkim, hcl_low _ _ hv, mul_zero, add_zero]
    · have hG : Continuous fun y : ℝ => y + (ρ - Y v.re) * cl v.re y := by
        have h1 : Continuous fun y : ℝ => cl v.re y :=
          continuous_const.max (continuous_const.min
            ((continuous_id.sub continuous_const).div_const _))
        exact continuous_id.add (continuous_const.mul h1)
      have hlow : ε + (ρ - Y v.re) * cl v.re ε ≤ v.im := by
        rw [hcl_low _ _ le_rfl, mul_zero, add_zero]
        exact hv.le
      have hhigh : v.im ≤ v.im + (ρ - Y v.re) * cl v.re v.im := by
        have := mul_nonneg hA (hcl0 v.re v.im)
        linarith
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc hv.le hG.continuousOn ⟨hlow, hhigh⟩
      have hy' : y + (ρ - Y v.re) * cl v.re y = v.im := hy
      refine ⟨(v.re : ℂ) + (y : ℂ) * I, ?_⟩
      have e1 : ((v.re : ℂ) + (y : ℂ) * I).re = v.re := by simp
      have e2 : ((v.re : ℂ) + (y : ℂ) * I).im = y := by simp
      apply Complex.ext
      · rw [hkre, e1]
      · rw [hkim, e1, e2, hy']
  obtain ⟨Sh, hSh⟩ := exists_homeomorph_of_bijective hkc ⟨hkinj, hksurj⟩
  refine ⟨Sh, fun w => ?_, fun w hw => ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [hSh, hkre]
  · rw [hSh]
    refine Complex.ext (hkre w) ?_
    rw [hkim, hcl_low _ _ hw, mul_zero, add_zero]
  · rw [hSh, hkim]
    have := mul_nonneg (sub_nonneg.2 (hYρ w.re)) (hcl0 w.re w.im)
    linarith
  · have hw' : w.im = Y w.re := hw
    rw [hSh, hkim, hw', hcl_top]
    ring

/-! ### Normal form of an embedding of a half strip -/

section HalfStrip

variable {m : ℂ → ℂ} {R₀ : ℝ}

/-- **Normal form of a proper embedding of a half strip.**  Let `m` map the closed half strip
`R₀ ≤ im`, `0 ≤ re ≤ 1`, with `0 < R₀`, continuously and injectively into the half strip
`0 < im`, `0 ≤ re ≤ 1`, each of the two boundary rays into the boundary line that contains it and
no other point to the boundary lines, and let it go to infinity with the height.  Then there is
a continuous family `F t`, `0 ≤ t ≤ 1`, of homeomorphisms of the plane, starting at the
identity, preserving the strip `0 ≤ re ≤ 1` and fixing a half plane `im ≤ ε` with `0 < ε`, such
that `F 1 (m w) = w` for every `w` of the closed half strip. -/
theorem exists_isotopy_halfStrip (hR₀ : 0 < R₀)
    (hc : ContinuousOn m {w | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1})
    (hinj : InjOn m {w | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1})
    (hpos : ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 →
      0 < (m w).im ∧ 0 ≤ (m w).re ∧ (m w).re ≤ 1)
    (hbd : ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 →
      ((m w).re = 0 ↔ w.re = 0) ∧ ((m w).re = 1 ↔ w.re = 1))
    (hprop : ∀ M : ℝ, ∃ R : ℝ, ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 → R ≤ w.im →
      M ≤ (m w).im) :
    ∃ (ε : ℝ) (F : C(unitInterval × ℂ, ℂ)), 0 < ε ∧ (∀ w, F (0, w) = w) ∧
      (∀ t, IsHomeomorph fun w => F (t, w)) ∧ (∀ t (w : ℂ), w.im ≤ ε → F (t, w) = w) ∧
      (∀ t (w : ℂ), (0 ≤ (F (t, w)).re ∧ (F (t, w)).re ≤ 1) ↔ (0 ≤ w.re ∧ w.re ≤ 1)) ∧
      ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 → F (1, m w) = w := by
  classical
  set T : Set ℂ := {w | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} with hT_def
  -- the two boundary rays
  set ℓ₀ : ℝ → ℝ := fun y => (m (y * I)).im with hℓ₀_def
  set ℓ₁ : ℝ → ℝ := fun y => (m (1 + y * I)).im with hℓ₁_def
  have hray₀T : ∀ y : ℝ, R₀ ≤ y → ((y : ℂ) * I) ∈ T := fun y hy =>
    ⟨by simpa using hy, by simp, by simp⟩
  have hray₁T : ∀ y : ℝ, R₀ ≤ y → (1 + (y : ℂ) * I) ∈ T := fun y hy =>
    ⟨by simpa using hy, by simp, by simp⟩
  have hm₀ : ∀ w : ℂ, R₀ ≤ w.im → w.re = 0 → m w = (ℓ₀ w.im : ℂ) * I := by
    intro w h1 h2
    have hw : ((w.im : ℝ) : ℂ) * I = w := by
      apply Complex.ext <;> simp [h2]
    have hre : (m w).re = 0 := (hbd w h1 h2.ge (h2.le.trans zero_le_one)).1.2 h2
    apply Complex.ext
    · simp [hre]
    · simp only [hℓ₀_def]
      rw [hw]
      simp
  have hm₁ : ∀ w : ℂ, R₀ ≤ w.im → w.re = 1 → m w = 1 + (ℓ₁ w.im : ℂ) * I := by
    intro w h1 h2
    have hw : 1 + ((w.im : ℝ) : ℂ) * I = w := by
      apply Complex.ext <;> simp [h2]
    have hre : (m w).re = 1 := (hbd w h1 (h2.ge.trans' zero_le_one) h2.le).2.2 h2
    apply Complex.ext
    · simp [hre]
    · simp only [hℓ₁_def]
      rw [hw]
      simp
  have hℓ₀c : ContinuousOn ℓ₀ (Ici R₀) :=
    continuous_im.comp_continuousOn (hc.comp
      (continuous_ofReal.mul continuous_const).continuousOn hray₀T)
  have hℓ₁c : ContinuousOn ℓ₁ (Ici R₀) :=
    continuous_im.comp_continuousOn (hc.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn hray₁T)
  have hℓ₀inj : InjOn ℓ₀ (Ici R₀) := by
    intro y hy y' hy' h
    have h1 : m (y * I) = m (y' * I) := by
      rw [hm₀ _ (hray₀T y hy).1 (by simp), hm₀ _ (hray₀T y' hy').1 (by simp)]
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      rw [h]
    have h3 := congrArg Complex.im (hinj (hray₀T y hy) (hray₀T y' hy') h1)
    simpa using h3
  have hℓ₁inj : InjOn ℓ₁ (Ici R₀) := by
    intro y hy y' hy' h
    have h1 : m (1 + y * I) = m (1 + y' * I) := by
      rw [hm₁ _ (hray₁T y hy).1 (by simp), hm₁ _ (hray₁T y' hy').1 (by simp)]
      simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_add]
      rw [h]
    have h3 := congrArg Complex.im (hinj (hray₁T y hy) (hray₁T y' hy') h1)
    simpa using h3
  have hℓ₀prop : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R₀ ≤ y → R ≤ y → M ≤ ℓ₀ y := by
    intro M
    obtain ⟨R, hR⟩ := hprop M
    refine ⟨R, fun y hy hRy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hray₀T y hy
    exact hR _ h1 h2 h3 (by simpa using hRy)
  have hℓ₁prop : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R₀ ≤ y → R ≤ y → M ≤ ℓ₁ y := by
    intro M
    obtain ⟨R, hR⟩ := hprop M
    refine ⟨R, fun y hy hRy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hray₁T y hy
    exact hR _ h1 h2 h3 (by simpa using hRy)
  have hℓ₀img := image_Ici_eq_of_injOn hℓ₀c hℓ₀inj hℓ₀prop
  have hℓ₁img := image_Ici_eq_of_injOn hℓ₁c hℓ₁inj hℓ₁prop
  set y₀ : ℝ := ℓ₀ R₀ with hy₀_def
  set y₁ : ℝ := ℓ₁ R₀ with hy₁_def
  -- the image of the bottom segment is an arc between the two boundary lines
  set γ : ℝ → ℂ := fun x => m (x + R₀ * I) with hγ_def
  have hγT : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ((x : ℂ) + R₀ * I) ∈ T := fun x hx =>
    ⟨by simp, by simpa using hx.1, by simpa using hx.2⟩
  have hγc : ContinuousOn γ (Icc 0 1) :=
    hc.comp (continuous_ofReal.add continuous_const).continuousOn hγT
  have hγinj : InjOn γ (Icc 0 1) := by
    intro x hx x' hx' h
    have h3 := congrArg Complex.re (hinj (hγT x hx) (hγT x' hx') h)
    simpa using h3
  have hL : IsArc (γ '' Icc 0 1) (γ 0) (γ 1) := IsArc.of_Icc zero_lt_one hγc hγinj
  have hγ0 : γ 0 = (y₀ : ℂ) * I := by
    have h1 := hm₀ (((0 : ℝ) : ℂ) + R₀ * I) (by simp) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    rw [hγ_def]
    simp only
    rw [h1, hy₀_def]
  have hγ1 : γ 1 = 1 + (y₁ : ℂ) * I := by
    have h1 := hm₁ (((1 : ℝ) : ℂ) + R₀ * I) (by simp) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    rw [hγ_def]
    simp only
    rw [h1, hy₁_def]
  have hcompact : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγc
  have hne : (γ '' Icc 0 1).Nonempty := ⟨γ 0, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)⟩
  obtain ⟨zmin, hzmin, hmin⟩ := hcompact.exists_isMinOn hne continuous_im.continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := hcompact.exists_isMaxOn hne continuous_im.continuousOn
  have hzmin_pos : 0 < zmin.im := by
    obtain ⟨x, hx, rfl⟩ := hzmin
    obtain ⟨h1, h2, h3⟩ := hγT x hx
    exact (hpos _ h1 h2 h3).1
  set a : ℝ := zmin.im / 2 with ha_def
  set b : ℝ := zmax.im + 1 with hb_def
  have ha0 : 0 < a := by positivity
  have harc_im : ∀ z ∈ γ '' Icc 0 1, a < z.im ∧ z.im < b := by
    intro z hz
    have h1 : zmin.im ≤ z.im := hmin hz
    have h2 : z.im ≤ zmax.im := hmax hz
    exact ⟨by rw [ha_def]; linarith, by rw [hb_def]; linarith⟩
  have hy₀ab : a < y₀ ∧ y₀ < b := by
    have h1 := harc_im (γ 0) (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
    rw [hγ0] at h1
    simpa using h1
  have hy₁ab : a < y₁ ∧ y₁ < b := by
    have h1 := harc_im (γ 1) (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))
    rw [hγ1] at h1
    simpa using h1
  set A : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc a b with hA_def
  have hAint : interior A = Ioo (0 : ℝ) 1 ×ℂ Ioo a b := by
    rw [hA_def, interior_reProdIm, interior_Icc, interior_Icc]
  have hAc : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  have hAconv : Convex ℝ A :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc a b).linear_preimage Complex.imLm)
  have hnotint : ∀ w : ℂ, w.re ≤ 0 ∨ 1 ≤ w.re ∨ w.im ≤ a → w ∉ interior A := by
    intro w hw hwA
    rw [hAint] at hwA
    obtain ⟨h1, h2⟩ := hwA
    rcases hw with h | h | h
    · exact absurd h1.1 (not_lt.2 h)
    · exact absurd h1.2 (not_lt.2 h)
    · exact absurd h2.1 (not_lt.2 h)
  -- the straight segment between the ends of the arc
  set δ : ℝ → ℂ := fun x => (x : ℂ) + ((y₀ + x * (y₁ - y₀) : ℝ) : ℂ) * I with hδ_def
  have hδre : ∀ x, (δ x).re = x := fun x => by simp [hδ_def]
  have hδim : ∀ x, (δ x).im = y₀ + x * (y₁ - y₀) := fun x => by simp [hδ_def]
  have hδc : Continuous δ :=
    continuous_ofReal.add ((continuous_ofReal.comp
      (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const)
  have hδ0 : δ 0 = γ 0 := by
    rw [hγ0]
    apply Complex.ext
    · rw [hδre]
      simp
    · rw [hδim]
      simp
  have hδ1 : δ 1 = γ 1 := by
    rw [hγ1]
    apply Complex.ext
    · rw [hδre]
      simp
    · rw [hδim]
      simp
  have hL' : IsArc (δ '' Icc 0 1) (γ 0) (γ 1) := by
    have h1 : IsArc (δ '' Icc 0 1) (δ 0) (δ 1) :=
      IsArc.of_Icc zero_lt_one hδc.continuousOn fun x _ x' _ h => by
        rw [← hδre x, ← hδre x', h]
    rwa [hδ0, hδ1] at h1
  have hp : γ 0 ∈ frontier A := by
    rw [hAc.isClosed.frontier_eq]
    refine ⟨?_, hnotint _ (Or.inl (by rw [hγ0]; simp))⟩
    rw [hγ0, hA_def, mem_reProdIm]
    refine ⟨by simp, ?_⟩
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    exact ⟨hy₀ab.1.le, hy₀ab.2.le⟩
  have hq : γ 1 ∈ frontier A := by
    rw [hAc.isClosed.frontier_eq]
    refine ⟨?_, hnotint _ (Or.inr (Or.inl (by rw [hγ1]; simp)))⟩
    rw [hγ1, hA_def, mem_reProdIm]
    refine ⟨by simp, ?_⟩
    simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add]
    exact ⟨hy₁ab.1.le, hy₁ab.2.le⟩
  have hLA : γ '' Icc 0 1 ⊆ interior A ∪ {γ 0, γ 1} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.lt_or_eq with h0 | h0
    · rcases hx.2.lt_or_eq with h1 | h1
      · left
        obtain ⟨e1, e2, e3⟩ := hγT x hx
        obtain ⟨-, p2, p3⟩ := hpos _ e1 e2 e3
        obtain ⟨b1, b2⟩ := hbd _ e1 e2 e3
        have hre0 : (γ x).re ≠ 0 := fun h => h0.ne' (by simpa using b1.1 h)
        have hre1 : (γ x).re ≠ 1 := fun h => h1.ne (by simpa using b2.1 h)
        rw [hAint, mem_reProdIm]
        exact ⟨⟨lt_of_le_of_ne p2 (Ne.symm hre0), lt_of_le_of_ne p3 hre1⟩,
          harc_im _ (mem_image_of_mem γ hx)⟩
      · right
        rw [h1]
        exact Or.inr rfl
    · right
      rw [← h0]
      exact Or.inl rfl
  have hL'A : δ '' Icc 0 1 ⊆ interior A ∪ {γ 0, γ 1} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.lt_or_eq with h0 | h0
    · rcases hx.2.lt_or_eq with h1 | h1
      · left
        rw [hAint, mem_reProdIm, hδre, hδim]
        refine ⟨⟨h0, h1⟩, ?_, ?_⟩
        · nlinarith [hy₀ab.1, hy₁ab.1]
        · nlinarith [hy₀ab.2, hy₁ab.2]
      · right
        rw [h1, hδ1]
        exact Or.inr rfl
    · right
      rw [← h0, hδ0]
      exact Or.inl rfl
  obtain ⟨Φ₁, hΦ₁id, hΦ₁L⟩ :=
    exists_homeomorph_crosscut_of_convex hAconv hAc hL hL' hp hq hLA hL'A
  have hΦ₁int : ∀ w, w ∈ interior A → Φ₁ w ∈ interior A := by
    intro w hw
    by_contra hcon
    have h1 := hΦ₁id _ hcon
    rw [Φ₁.injective h1] at hcon
    exact hcon hw
  -- the shear making the segment horizontal
  set ε : ℝ := min (a / 2) (R₀ / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεa : ε < a := (min_le_left _ _).trans_lt (by linarith)
  have hεR : ε < R₀ := (min_le_right _ _).trans_lt (by linarith)
  set ρ : ℝ := max y₀ y₁ with hρ_def
  have hερ : ε < ρ := (hεa.trans hy₀ab.1).trans_le (le_max_left _ _)
  obtain ⟨Sh, hShre, hShε, hShim, hShline⟩ :=
    exists_homeomorph_shear (hεa.trans hy₀ab.1) (hεa.trans hy₁ab.1) (le_max_left y₀ y₁)
      (le_max_right y₀ y₁)
  have hShL : ∀ u : ℂ, u.re ≤ 0 → u.im = y₀ → (Sh u).im = ρ := by
    intro u h1 h2
    refine hShline u ?_
    rw [max_eq_left ((min_le_right _ _).trans h1), zero_mul, add_zero, h2]
  have hShR : ∀ u : ℂ, 1 ≤ u.re → u.im = y₁ → (Sh u).im = ρ := by
    intro u h1 h2
    refine hShline u ?_
    rw [min_eq_left h1, max_eq_right zero_le_one, one_mul, h2]
    ring
  have hShδ : ∀ x ∈ Icc (0 : ℝ) 1, (Sh (δ x)).im = ρ := by
    intro x hx
    refine hShline _ ?_
    rw [hδre, hδim, min_eq_right hx.2, max_eq_right hx.1]
  -- extension of `m` to the half plane
  set m₃ : ℂ → ℂ := fun w =>
    if w.re ≤ 0 then (w.re : ℂ) + (ℓ₀ w.im : ℂ) * I
    else if w.re ≤ 1 then m w else (w.re : ℂ) + (ℓ₁ w.im : ℂ) * I with hm₃_def
  have hm₃L : ∀ w : ℂ, w.re ≤ 0 → m₃ w = (w.re : ℂ) + (ℓ₀ w.im : ℂ) * I := fun w hw =>
    if_pos hw
  have hm₃M : ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 → m₃ w = m w := by
    intro w h1 h2 h3
    rcases h2.lt_or_eq with h | h
    · rw [hm₃_def]
      simp only [if_neg (not_le.2 h), if_pos h3]
    · rw [hm₃L w h.symm.le, hm₀ w h1 h.symm, ← h]
      simp
  have hm₃R : ∀ w : ℂ, R₀ ≤ w.im → 1 ≤ w.re → m₃ w = (w.re : ℂ) + (ℓ₁ w.im : ℂ) * I := by
    intro w h1 h2
    rcases h2.lt_or_eq with h | h
    · rw [hm₃_def]
      simp only [if_neg (not_le.2 (zero_lt_one.trans h)), if_neg (not_le.2 h)]
    · rw [hm₃M w h1 (zero_le_one.trans h2) h.symm.le, hm₁ w h1 h.symm, ← h]
      simp
  have hm₃c : ContinuousOn m₃ {w : ℂ | R₀ ≤ w.im} := by
    have c1 : IsClosed {w : ℂ | R₀ ≤ w.im ∧ w.re ≤ 0} :=
      (isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_re continuous_const)
    have c2 : IsClosed T :=
      (isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_const continuous_re).inter
          (isClosed_le continuous_re continuous_const))
    have c3 : IsClosed {w : ℂ | R₀ ≤ w.im ∧ 1 ≤ w.re} :=
      (isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_const continuous_re)
    have e1 : ContinuousOn m₃ {w : ℂ | R₀ ≤ w.im ∧ w.re ≤ 0} := by
      have h1 : ContinuousOn (fun w : ℂ => (w.re : ℂ) + (ℓ₀ w.im : ℂ) * I)
          {w : ℂ | R₀ ≤ w.im ∧ w.re ≤ 0} :=
        (continuous_ofReal.comp continuous_re).continuousOn.add
          ((continuous_ofReal.comp_continuousOn
            (hℓ₀c.comp continuous_im.continuousOn fun w hw => hw.1)).mul continuousOn_const)
      exact h1.congr fun w hw => hm₃L w hw.2
    have e2 : ContinuousOn m₃ T := hc.congr fun w hw => hm₃M w hw.1 hw.2.1 hw.2.2
    have e3 : ContinuousOn m₃ {w : ℂ | R₀ ≤ w.im ∧ 1 ≤ w.re} := by
      have h1 : ContinuousOn (fun w : ℂ => (w.re : ℂ) + (ℓ₁ w.im : ℂ) * I)
          {w : ℂ | R₀ ≤ w.im ∧ 1 ≤ w.re} :=
        (continuous_ofReal.comp continuous_re).continuousOn.add
          ((continuous_ofReal.comp_continuousOn
            (hℓ₁c.comp continuous_im.continuousOn fun w hw => hw.1)).mul continuousOn_const)
      exact h1.congr fun w hw => hm₃R w hw.1 hw.2
    have hcov : {w : ℂ | R₀ ≤ w.im} ⊆
        ({w : ℂ | R₀ ≤ w.im ∧ w.re ≤ 0} ∪ T) ∪ {w : ℂ | R₀ ≤ w.im ∧ 1 ≤ w.re} := by
      intro w hw
      have hw' : R₀ ≤ w.im := hw
      rcases le_total w.re 0 with h1 | h1
      · exact Or.inl (Or.inl ⟨hw', h1⟩)
      · rcases le_total w.re 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨hw', h1, h2⟩)
        · exact Or.inr ⟨hw', h2⟩
    exact ((e1.union_of_isClosed e2 c1 c2).union_of_isClosed e3 (c1.union c2) c3).mono hcov
  have hm₃reL : ∀ w : ℂ, w.re ≤ 0 → (m₃ w).re = w.re := fun w hw => by
    rw [hm₃L w hw]
    simp
  have hm₃reR : ∀ w : ℂ, R₀ ≤ w.im → 1 ≤ w.re → (m₃ w).re = w.re := fun w h1 hw => by
    rw [hm₃R w h1 hw]
    simp
  have hm₃reM : ∀ w : ℂ, R₀ ≤ w.im → 0 < w.re → w.re < 1 → 0 < (m₃ w).re ∧ (m₃ w).re < 1 := by
    intro w h1 h2 h3
    rw [hm₃M w h1 h2.le h3.le]
    obtain ⟨-, p2, p3⟩ := hpos w h1 h2.le h3.le
    obtain ⟨b1, b2⟩ := hbd w h1 h2.le h3.le
    exact ⟨lt_of_le_of_ne p2 fun h => h2.ne' (b1.1 h.symm),
      lt_of_le_of_ne p3 fun h => h3.ne (b2.1 h)⟩
  have hm₃inj : InjOn m₃ {w : ℂ | R₀ ≤ w.im} := by
    intro w hw w' hw' hww
    have hw1 : R₀ ≤ w.im := hw
    have hw1' : R₀ ≤ w'.im := hw'
    rcases le_or_gt w.re 0 with h1 | h1
    · have h2 : w'.re ≤ 0 := by
        by_contra hcon
        rw [not_le] at hcon
        have h3 := hm₃reL w h1
        rw [hww] at h3
        rcases lt_or_ge w'.re 1 with h4 | h4
        · linarith [(hm₃reM w' hw1' hcon h4).1]
        · linarith [hm₃reR w' hw1' h4]
      have hre : w.re = w'.re := by
        rw [← hm₃reL w h1, ← hm₃reL w' h2, hww]
      rw [hm₃L w h1, hm₃L w' h2] at hww
      have him := congrArg Complex.im hww
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at him
      exact Complex.ext hre (hℓ₀inj hw1 hw1' him)
    · rcases lt_or_ge w.re 1 with h2 | h2
      · have h3 := hm₃reM w hw1 h1 h2
        rw [hww] at h3
        have h4 : 0 < w'.re := by
          by_contra hcon
          rw [not_lt] at hcon
          linarith [hm₃reL w' hcon, h3.1]
        have h5 : w'.re < 1 := by
          by_contra hcon
          rw [not_lt] at hcon
          linarith [hm₃reR w' hw1' hcon, h3.2]
        rw [hm₃M w hw1 h1.le h2.le, hm₃M w' hw1' h4.le h5.le] at hww
        exact hinj ⟨hw1, h1.le, h2.le⟩ ⟨hw1', h4.le, h5.le⟩ hww
      · have h3 : 1 ≤ w'.re := by
          by_contra hcon
          rw [not_le] at hcon
          have h4 := hm₃reR w hw1 h2
          rw [hww] at h4
          rcases le_or_gt w'.re 0 with h5 | h5
          · linarith [hm₃reL w' h5]
          · linarith [(hm₃reM w' hw1' h5 hcon).2]
        have hre : w.re = w'.re := by
          rw [← hm₃reR w hw1 h2, ← hm₃reR w' hw1' h3, hww]
        rw [hm₃R w hw1 h2, hm₃R w' hw1' h3] at hww
        have him := congrArg Complex.im hww
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add] at him
        exact Complex.ext hre (hℓ₁inj hw1 hw1' him)
  -- the image of the extension is closed
  have hmT_closed : IsClosed (m '' T) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    obtain ⟨R, hR⟩ := hprop (v.im + 1)
    have hTR : IsCompact (T ∩ {w : ℂ | w.im ≤ R}) := by
      have e1 : T ∩ {w : ℂ | w.im ≤ R} = Icc (0 : ℝ) 1 ×ℂ Icc R₀ R := by
        ext w
        simp only [hT_def, mem_inter_iff, mem_ofPred_eq, mem_reProdIm, mem_Icc]
        tauto
      rw [e1]
      exact isCompact_Icc.reProdIm isCompact_Icc
    have hcl : IsClosed (m '' (T ∩ {w : ℂ | w.im ≤ R})) :=
      (hTR.image_of_continuousOn (hc.mono inter_subset_left)).isClosed
    have hv' : v ∉ m '' (T ∩ {w : ℂ | w.im ≤ R}) := fun h => hv (image_mono inter_subset_left h)
    have hO : (m '' (T ∩ {w : ℂ | w.im ≤ R}))ᶜ ∩ {z : ℂ | z.im < v.im + 1} ∈ 𝓝 v :=
      (hcl.isOpen_compl.inter (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨hv', show v.im < v.im + 1 by linarith⟩
    refine Filter.mem_of_superset hO ?_
    rintro z ⟨hz1, hz2⟩ ⟨w, hw, rfl⟩
    refine hz1 ⟨w, ⟨hw, ?_⟩, rfl⟩
    by_contra hcon
    have h1 := hR w hw.1 hw.2.1 hw.2.2 (not_le.1 hcon).le
    exact absurd (show (m w).im < v.im + 1 from hz2) (not_lt.2 h1)
  have hm₃img : m₃ '' {w : ℂ | R₀ ≤ w.im} =
      ({v : ℂ | v.re ≤ 0 ∧ y₀ ≤ v.im} ∪ m '' T) ∪ {v : ℂ | 1 ≤ v.re ∧ y₁ ≤ v.im} := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hw1 : R₀ ≤ w.im := hw
      rcases le_total w.re 0 with h1 | h1
      · refine Or.inl (Or.inl ⟨by rw [hm₃reL w h1]; exact h1, ?_⟩)
        have h2 : ℓ₀ w.im ∈ ℓ₀ '' Ici R₀ := mem_image_of_mem ℓ₀ hw1
        rw [hℓ₀img] at h2
        rw [hm₃L w h1]
        simpa using h2
      · rcases le_total w.re 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨w, ⟨hw1, h1, h2⟩, (hm₃M w hw1 h1 h2).symm⟩)
        · refine Or.inr ⟨by rw [hm₃reR w hw1 h2]; exact h2, ?_⟩
          have h3 : ℓ₁ w.im ∈ ℓ₁ '' Ici R₀ := mem_image_of_mem ℓ₁ hw1
          rw [hℓ₁img] at h3
          rw [hm₃R w hw1 h2]
          simpa using h3
    · rintro v ((⟨h1, h2⟩ | ⟨w, hw, rfl⟩) | ⟨h1, h2⟩)
      · have h3 : v.im ∈ ℓ₀ '' Ici R₀ := by
          rw [hℓ₀img]
          exact h2
        obtain ⟨y, hy, hyv⟩ := h3
        refine ⟨(v.re : ℂ) + (y : ℂ) * I, show R₀ ≤ ((v.re : ℂ) + (y : ℂ) * I).im by
          simpa using hy, ?_⟩
        rw [hm₃L _ (by simpa using h1)]
        apply Complex.ext
        · simp
        · simp [hyv]
      · exact ⟨w, hw.1, hm₃M w hw.1 hw.2.1 hw.2.2⟩
      · have h3 : v.im ∈ ℓ₁ '' Ici R₀ := by
          rw [hℓ₁img]
          exact h2
        obtain ⟨y, hy, hyv⟩ := h3
        have hy' : R₀ ≤ ((v.re : ℂ) + (y : ℂ) * I).im := by simpa using hy
        refine ⟨(v.re : ℂ) + (y : ℂ) * I, hy', ?_⟩
        rw [hm₃R _ hy' (by simpa using h1)]
        apply Complex.ext
        · simp
        · simp [hyv]
  have hm₃closed : IsClosed (m₃ '' {w : ℂ | R₀ ≤ w.im}) := by
    rw [hm₃img]
    exact (((isClosed_le continuous_re continuous_const).inter
      (isClosed_le continuous_const continuous_im)).union hmT_closed).union
      ((isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_const continuous_im))
  -- the straightened embedding of the half plane
  set f : ℂ → ℂ := fun w => Sh (Φ₁ (m₃ w)) with hf_def
  have hfc : ContinuousOn f {w : ℂ | R₀ ≤ w.im} :=
    Sh.continuous.comp_continuousOn (Φ₁.continuous.comp_continuousOn hm₃c)
  have hfinj : InjOn f {w : ℂ | R₀ ≤ w.im} := fun w hw w' hw' h =>
    hm₃inj hw hw' (Φ₁.injective (Sh.injective h))
  have hfclosed : IsClosed (f '' {w : ℂ | R₀ ≤ w.im}) := by
    have e1 : f '' {w : ℂ | R₀ ≤ w.im} = Sh '' (Φ₁ '' (m₃ '' {w : ℂ | R₀ ≤ w.im})) := by
      rw [image_image, image_image]
    rw [e1]
    exact Sh.isClosed_image.2 (Φ₁.isClosed_image.2 hm₃closed)
  have hfL : ∀ w : ℂ, w.re ≤ 0 → f w = Sh ((w.re : ℂ) + (ℓ₀ w.im : ℂ) * I) := by
    intro w hw
    show Sh (Φ₁ (m₃ w)) = _
    rw [hm₃L w hw, hΦ₁id _ (hnotint _ (Or.inl (by simpa using hw)))]
  have hfR : ∀ w : ℂ, R₀ ≤ w.im → 1 ≤ w.re → f w = Sh ((w.re : ℂ) + (ℓ₁ w.im : ℂ) * I) := by
    intro w h1 hw
    show Sh (Φ₁ (m₃ w)) = _
    rw [hm₃R w h1 hw, hΦ₁id _ (hnotint _ (Or.inr (Or.inl (by simpa using hw))))]
  have hfline : f '' {w : ℂ | w.im = R₀} = {w : ℂ | w.im = ρ} := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hw1 : w.im = R₀ := hw
      show (f w).im = ρ
      rcases le_total w.re 0 with h1 | h1
      · rw [hfL w h1]
        exact hShL _ (by simpa using h1) (by simp [hw1, hy₀_def])
      · rcases le_total w.re 1 with h2 | h2
        · have hwγ : m₃ w = γ w.re := by
            rw [hm₃M w hw1.ge h1 h2]
            show m w = m ((w.re : ℂ) + R₀ * I)
            congr 1
            apply Complex.ext <;> simp [hw1]
          have h3 : Φ₁ (γ w.re) ∈ Φ₁ '' (γ '' Icc 0 1) :=
            mem_image_of_mem _ (mem_image_of_mem _ ⟨h1, h2⟩)
          rw [hΦ₁L] at h3
          obtain ⟨x, hx, hxe⟩ := h3
          show (Sh (Φ₁ (m₃ w))).im = ρ
          rw [hwγ, ← hxe]
          exact hShδ x hx
        · rw [hfR w hw1.ge h2]
          exact hShR _ (by simpa using h2) (by simp [hw1, hy₁_def])
    · intro v hv
      have hv1 : v.im = ρ := hv
      rcases le_total v.re 0 with h1 | h1
      · refine ⟨(v.re : ℂ) + R₀ * I, show ((v.re : ℂ) + R₀ * I).im = R₀ by simp, ?_⟩
        rw [hfL _ (by simpa using h1)]
        apply Complex.ext
        · rw [hShre]
          simp
        · rw [hShL _ (by simpa using h1) (by simp [hy₀_def]), hv1]
      · rcases le_total v.re 1 with h2 | h2
        · have h3 : δ v.re ∈ δ '' Icc 0 1 := mem_image_of_mem _ ⟨h1, h2⟩
          rw [← hΦ₁L] at h3
          obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := h3
          refine ⟨(x : ℂ) + R₀ * I, show ((x : ℂ) + R₀ * I).im = R₀ by simp, ?_⟩
          have hxT := hγT x hx
          show Sh (Φ₁ (m₃ ((x : ℂ) + R₀ * I))) = v
          rw [hm₃M _ hxT.1 hxT.2.1 hxT.2.2]
          show Sh (Φ₁ (γ x)) = v
          rw [hxe]
          apply Complex.ext
          · rw [hShre, hδre]
          · rw [hShδ _ ⟨h1, h2⟩, hv1]
        · have him : R₀ ≤ ((v.re : ℂ) + R₀ * I).im := by simp
          refine ⟨(v.re : ℂ) + R₀ * I, show ((v.re : ℂ) + R₀ * I).im = R₀ by simp, ?_⟩
          rw [hfR _ him (by simpa using h2)]
          apply Complex.ext
          · rw [hShre]
            simp
          · rw [hShR _ (by simpa using h2) (by simp [hy₁_def]), hv1]
  have hup : ∃ w : ℂ, R₀ < w.im ∧ ρ < (f w).im := by
    obtain ⟨R, hR⟩ := hℓ₀prop (ρ + 1)
    set y : ℝ := max R (R₀ + 1) with hy_def
    have hy1 : R₀ < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hy2 : ρ + 1 ≤ ℓ₀ y := hR y hy1.le (le_max_left _ _)
    set u : ℂ := ((-1 : ℝ) : ℂ) + (y : ℂ) * I with hu_def
    have hu_re : u.re = -1 := by simp [hu_def]
    have hu_im : u.im = y := by simp [hu_def]
    refine ⟨u, by rw [hu_im]; exact hy1, ?_⟩
    rw [hfL u (by rw [hu_re]; norm_num)]
    have h3 := hShim ((u.re : ℂ) + (ℓ₀ u.im : ℂ) * I)
    have h4 : ((u.re : ℂ) + (ℓ₀ u.im : ℂ) * I).im = ℓ₀ u.im := by simp
    have h5 : ℓ₀ u.im = ℓ₀ y := by rw [hu_im]
    rw [h4] at h3
    linarith
  obtain ⟨hfimg, hfiff⟩ := image_halfPlane_eq_of_isClosed hfc hfinj hfline hfclosed hup
  -- the boundary line moves monotonically
  set h : ℝ → ℝ := fun x => (f (x + R₀ * I)).re with hh_def
  have hmem : ∀ x : ℝ, R₀ ≤ ((x : ℂ) + R₀ * I).im := fun x => by
    simp
  have hh : Continuous h :=
    continuous_re.comp (hfc.comp_continuous (continuous_ofReal.add continuous_const) hmem)
  have hhinj : Function.Injective h := by
    intro x x' hxx
    have h1 : f (x + R₀ * I) = f (x' + R₀ * I) := by
      apply Complex.ext hxx
      rw [(hfiff _ (hmem x)).2 (by simp), (hfiff _ (hmem x')).2 (by simp)]
    have h3 := congrArg Complex.re (hfinj (hmem x) (hmem x') h1)
    simpa using h3
  have hhL : ∀ x : ℝ, x ≤ 0 → h x = x := by
    intro x hx
    show (f (x + R₀ * I)).re = x
    rw [hfL _ (by simpa using hx), hShre]
    simp
  have hhR : ∀ x : ℝ, 1 ≤ x → h x = x := by
    intro x hx
    show (f (x + R₀ * I)).re = x
    rw [hfR _ (hmem x) (by simpa using hx), hShre]
    simp
  have hmono : StrictMono h := by
    rcases hh.strictMono_of_inj hhinj with hm | ha
    · exact hm
    · have h1 := ha (show (-1 : ℝ) < 0 by norm_num)
      rw [hhL 0 le_rfl, hhL (-1) (by norm_num)] at h1
      linarith
  obtain ⟨C, hC1, hC3, hC2⟩ :=
    exists_homeomorph_of_halfPlane hεR hερ hfc hfinj hfimg hfiff hmono
  have hC2' : ∀ w : ℂ, ε ≤ w.im → w.im ≤ R₀ → (C w).re =
      (1 - (w.im - ε) / (R₀ - ε)) * w.re + (w.im - ε) / (R₀ - ε) * h w.re := by
    intro w h1 h2
    rw [hC2 w h1 h2]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rfl
  -- the strip is preserved
  have hKP : ∀ w : ℂ, (0 ≤ (Sh (Φ₁ w)).re ∧ (Sh (Φ₁ w)).re ≤ 1) ↔ (0 ≤ w.re ∧ w.re ≤ 1) := by
    intro w
    rw [hShre]
    by_cases hw : w ∈ interior A
    · have h1 := hΦ₁int w hw
      rw [hAint, mem_reProdIm] at h1 hw
      exact ⟨fun _ => ⟨hw.1.1.le, hw.1.2.le⟩, fun _ => ⟨h1.1.1.le, h1.1.2.le⟩⟩
    · rw [hΦ₁id w hw]
  have hm₃P : ∀ w : ℂ, R₀ ≤ w.im → ((0 ≤ (m₃ w).re ∧ (m₃ w).re ≤ 1) ↔ (0 ≤ w.re ∧ w.re ≤ 1)) := by
    intro w hw
    rcases le_or_gt w.re 0 with h1 | h1
    · rw [hm₃reL w h1]
    · rcases lt_or_ge w.re 1 with h2 | h2
      · have h3 := hm₃reM w hw h1 h2
        exact ⟨fun _ => ⟨h1.le, h2.le⟩, fun _ => ⟨h3.1.le, h3.2.le⟩⟩
      · rw [hm₃reR w hw h2]
  have hCP : ∀ w : ℂ, (0 ≤ (C w).re ∧ (C w).re ≤ 1) ↔ (0 ≤ w.re ∧ w.re ≤ 1) := by
    intro w
    rcases le_or_gt R₀ w.im with h1 | h1
    · rw [hC1 w h1]
      exact (hKP (m₃ w)).trans (hm₃P w h1)
    · rcases le_or_gt w.im ε with h2 | h2
      · rw [hC3 w h2]
      · rw [hC2' w h2.le h1.le]
        have hs0 : 0 ≤ (w.im - ε) / (R₀ - ε) :=
          div_nonneg (by linarith) (by linarith)
        have hs1 : (w.im - ε) / (R₀ - ε) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        rcases le_or_gt w.re 0 with h3 | h3
        · rw [hhL _ h3]
          have e : (1 - (w.im - ε) / (R₀ - ε)) * w.re + (w.im - ε) / (R₀ - ε) * w.re = w.re := by
            ring
          rw [e]
        · rcases lt_or_ge w.re 1 with h4 | h4
          · have e0 : 0 < h w.re := by
              have := hmono h3
              rwa [hhL 0 le_rfl] at this
            have e1 : h w.re < 1 := by
              have := hmono h4
              rwa [hhR 1 le_rfl] at this
            refine ⟨fun _ => ⟨h3.le, h4.le⟩, fun _ => ⟨?_, ?_⟩⟩
            · nlinarith
            · nlinarith
          · rw [hhR _ h4]
            have e : (1 - (w.im - ε) / (R₀ - ε)) * w.re + (w.im - ε) / (R₀ - ε) * w.re =
                w.re := by
              ring
            rw [e]
  -- the homeomorphism undoing `m` and its isotopy to the identity
  set B : ℂ ≃ₜ ℂ := (Φ₁.trans Sh).trans C.symm with hB_def
  have hBapp : ∀ w, B w = C.symm (Sh (Φ₁ w)) := fun w => rfl
  have hB : ∀ w : ℂ, w.im ≤ ε → B w = w := by
    intro w hw
    rw [hBapp, hΦ₁id w (hnotint w (Or.inr (Or.inr (hw.trans hεa.le)))), hShε w hw,
      C.symm_apply_eq, hC3 w hw]
  have hBP : ∀ w : ℂ, (0 ≤ (B w).re ∧ (B w).re ≤ 1) ↔ (0 ≤ w.re ∧ w.re ≤ 1) := by
    intro w
    rw [← hKP w, ← hCP (B w), hBapp, C.apply_symm_apply]
  have hBm : ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 → B (m w) = w := by
    intro w h1 h2 h3
    rw [hBapp, C.symm_apply_eq, hC1 w h1]
    show Sh (Φ₁ (m w)) = Sh (Φ₁ (m₃ w))
    rw [hm₃M w h1 h2 h3]
  obtain ⟨F, hF0, hF1, hF⟩ := exists_isotopy_of_forall_im_le B hB
  refine ⟨ε, F, hε, hF0, fun t => ?_, fun t w hw => ?_, fun t w => ?_, fun w h1 h2 h3 => by
    rw [hF1, hBm w h1 h2 h3]⟩
  · rcases hF t with h1 | ⟨c, -, h1⟩
    · have e : (fun w => F (t, w)) = Homeomorph.refl ℂ := funext h1
      rw [e]
      exact Homeomorph.isHomeomorph _
    · have e : (fun w => F (t, w)) =
          (Homeomorph.addRight (-(c * I))).trans (B.trans (Homeomorph.addRight (c * I))) :=
        funext fun w => by
          rw [h1]
          simp [sub_eq_add_neg]
      rw [e]
      exact Homeomorph.isHomeomorph _
  · rcases hF t with h1 | ⟨c, hc0, h1⟩
    · exact h1 w
    · have him : (w - c * I).im ≤ ε := by
        simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        linarith
      rw [h1, hB _ him]
      ring
  · rcases hF t with h1 | ⟨c, -, h1⟩
    · rw [h1]
    · have e1 : (B (w - c * I) + c * I).re = (B (w - c * I)).re := by simp
      have e2 : (w - c * I).re = w.re := by simp
      rw [h1, e1, hBP, e2]

end HalfStrip

end Jordan
