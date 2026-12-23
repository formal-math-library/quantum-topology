/-
Circles around the punctures of a punctured plane as elements of the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Links2.PuncturedPlane.Free

/-!
# Circles around the punctures of a punctured plane

Two concentric circles are freely homotopic in the punctured plane if no puncture lies between them.
A standard generator represents the small circles about its puncture.  The product of all the
standard generators, from the left to the right, represents the circles that enclose all punctures.
-/

namespace Published2.PuncturedPlane

open Complex Metric Set Topology MulOpposite FundamentalGroup

variable {V : Set ℂ}

/-- Concentric circles with no puncture between them are freely homotopic. -/
theorem homotopic_of_concentric {z₀ w₀ w₁ : ℂ} (h₀ : w₀ ≠ 0) (h₁ : w₁ ≠ 0)
    (h : ∀ v ∈ V, dist v z₀ ∉ uIcc ‖w₀‖ ‖w₁‖) {γ₀ γ₁ : C(Circle, ↥Vᶜ)}
    (hγ₀ : ∀ z, (γ₀ z : ℂ) = z₀ + z * w₀) (hγ₁ : ∀ z, (γ₁ z : ℂ) = z₀ + z * w₁) :
    γ₀.Homotopic γ₁ := by
  let w : unitInterval → ℂ := fun s => exp (AffineMap.lineMap (log w₀) (log w₁) (s : ℝ))
  have hw : ∀ s, ‖w s‖ ∈ uIcc ‖w₀‖ ‖w₁‖ := fun s => by
    have h1 : ‖w s‖ = Real.exp (AffineMap.lineMap (Real.log ‖w₀‖) (Real.log ‖w₁‖) (s : ℝ)) := by
      rw [norm_exp]
      congr 1
      simp [AffineMap.lineMap_apply_module, log_re]
    have h2 : AffineMap.lineMap (Real.log ‖w₀‖) (Real.log ‖w₁‖) (s : ℝ) ∈
        uIcc (Real.log ‖w₀‖) (Real.log ‖w₁‖) := by
      rw [← segment_eq_uIcc, segment_eq_image_lineMap]
      exact ⟨s, s.2, rfl⟩
    have h3 := (Real.exp_monotone.monotoneOn _).image_uIcc_subset (mem_image_of_mem _ h2)
    rwa [← h1, Real.exp_log (norm_pos_iff.2 h₀), Real.exp_log (norm_pos_iff.2 h₁)] at h3
  have hV : ∀ (s : unitInterval) (z : Circle), z₀ + z * w s ∈ Vᶜ := fun s z hv => by
    refine h _ hv ?_
    rw [dist_eq, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]
    exact hw s
  refine ⟨{ toFun := fun p => ⟨z₀ + p.2 * w p.1, hV _ _⟩
            continuous_toFun := ?_
            map_zero_left := fun z => Subtype.ext ?_
            map_one_left := fun z => Subtype.ext ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    have : Continuous w := by
      refine continuous_exp.comp (AffineMap.lineMap_continuous.comp continuous_subtype_val)
    fun_prop
  · simp [w, exp_log h₀, hγ₀]
  · simp [w, exp_log h₁, hγ₁]

/-- Two paths with the same ends in the upper half plane are homotopic. -/
theorem homotopic_of_im_pos (hV : ∀ v ∈ V, v.im = 0) {x y : ↥Vᶜ} {p q : Path x y}
    (hp : ∀ t, 0 < (p t : ℂ).im) (hq : ∀ t, 0 < (q t : ℂ).im) : p.Homotopic q := by
  refine ⟨{ toFun := fun s => ⟨AffineMap.lineMap (p s.2 : ℂ) (q s.2) (s.1 : ℝ), fun hv =>
              ((convex_halfSpace_im_gt 0).lineMap_mem (hp s.2) (hq s.2) s.1.2).ne' (hV _ hv)⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun t => Subtype.ext (by simp)
            map_one_left := fun t => Subtype.ext (by simp)
            prop' := ?_ }⟩
  rintro s t (rfl | rfl) <;> exact Subtype.ext (by simp)

/-- The straight path between two points of the upper half plane. -/
noncomputable def upperSegment (hV : ∀ v ∈ V, v.im = 0) {x y : ↥Vᶜ} (hx : 0 < (x : ℂ).im)
    (hy : 0 < (y : ℂ).im) : Path x y where
  toFun t := ⟨AffineMap.lineMap (x : ℂ) y (t : ℝ), fun hv =>
    ((convex_halfSpace_im_gt 0).lineMap_mem hx hy t.2).ne' (hV _ hv)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The straight path stays in the upper half plane. -/
theorem upperSegment_im (hV : ∀ v ∈ V, v.im = 0) {x y : ↥Vᶜ} (hx : 0 < (x : ℂ).im)
    (hy : 0 < (y : ℂ).im) (t : unitInterval) : 0 < (upperSegment hV hx hy t : ℂ).im :=
  (convex_halfSpace_im_gt 0).lineMap_mem hx hy t.2

section Gap

variable {n : ℕ} (c : Fin n ≃ V)

/-- The point `x` of the upper half plane lies on the right of the first `m` punctures and on the
left of the others. -/
def InGap (m : ℕ) (x : ℂ) : Prop :=
  0 < x.im ∧ ∀ i : Fin n, (i < m → (c i : ℂ).re < x.re) ∧ (m ≤ i → x.re < (c i : ℂ).re)

variable {c}

/-- A straight path between two points of one gap lies in the cut plane. -/
theorem InGap.upperSegment_mem_cutPlane (hV : ∀ v ∈ V, v.im = 0) {m : ℕ} {x y : ↥Vᶜ}
    (hx : InGap c m x) (hy : InGap c m y) (t : unitInterval) :
    (upperSegment hV hx.1 hy.1 t : ℂ) ∈ cutPlane V := by
  intro v hv hre
  obtain ⟨i, hi⟩ := c.surjective ⟨v, hv⟩
  have hi' : (c i : ℂ) = v := congrArg Subtype.val hi
  rcases lt_or_ge (i : ℕ) m with h | h
  · have := (convex_halfSpace_re_gt (c i : ℂ).re).lineMap_mem ((hx.2 i).1 h) ((hy.2 i).1 h) t.2
    exact absurd hre (hi' ▸ ne_of_gt this)
  · have := (convex_halfSpace_re_lt (c i : ℂ).re).lineMap_mem ((hx.2 i).2 h) ((hy.2 i).2 h) t.2
    exact absurd hre (hi' ▸ ne_of_lt this)

variable {Ψ : ∀ x y : ↥Vᶜ, Path x y → (FreeGroup ↥V)ᵐᵒᵖ} {δ : ℝ}

/-- A path in the upper half plane to the left of all punctures crosses the half-lines above the
punctures on its way. -/
theorem InGap.crossing (hV : ∀ v ∈ V, v.im = 0) (hc : StrictMono fun i => (c i : ℂ).re) (hδ : 0 < δ)
    (hmul : ∀ {x y z : ↥Vᶜ} (p : Path x y) (q : Path y z), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hhom : ∀ {x y : ↥Vᶜ} (p q : Path x y), p.Homotopic q → Ψ _ _ p = Ψ _ _ q)
    (hone : ∀ {x y : ↥Vᶜ} (p : Path x y), (∀ t, (p t : ℂ) ∈ cutPlane V) → Ψ _ _ p = 1)
    (hcross : ∀ (c : V) {x y : ↥Vᶜ} (p : Path x y),
      (∀ t, 0 < (p t : ℂ).im ∧ |(p t : ℂ).re - (c : ℂ).re| < δ) →
      (c : ℂ).re < (x : ℂ).re → (y : ℂ).re < (c : ℂ).re → Ψ _ _ p = op (.of c))
    {m : ℕ} (hm : m ≤ n) {x y : ↥Vᶜ} (hx : InGap c m x) (hy : InGap c 0 y) (p : Path x y)
    (hp : ∀ t, 0 < (p t : ℂ).im) :
    Ψ _ _ p = op ((List.ofFn fun i => FreeGroup.of (c i)).take m).prod := by
  induction m generalizing x with
  | zero =>
    rw [hhom p _ (homotopic_of_im_pos hV hp (upperSegment_im hV hx.1 hy.1)),
      hone _ (hx.upperSegment_mem_cutPlane hV hy)]
    simp
  | succ m ih =>
    have := Finite.of_equiv _ c
    have hfin : V.Finite := V.toFinite
    let j : Fin n := ⟨m, hm⟩
    obtain ⟨η, hη, hgap⟩ := exists_gap hfin hV
    set ε := min η δ / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hεη : ε < η := (half_lt_self (lt_min hη hδ)).trans_le (min_le_left _ _)
    have hεδ : ε < δ := (half_lt_self (lt_min hη hδ)).trans_le (min_le_right _ _)
    have hne : ∀ i, i ≠ j → 2 * η < |(c i : ℂ).re - (c j : ℂ).re| := fun i hi =>
      hgap _ (c i).2 _ (c j).2 fun h => hi (c.injective (Subtype.ext h))
    have hcj : (c j : ℂ).im = 0 := hV _ (c j).2
    let x₁ : ↥Vᶜ := ⟨c j + ε + I, fun hv => by simpa [hcj] using hV _ hv⟩
    let x₂ : ↥Vᶜ := ⟨c j - ε + I, fun hv => by simpa [hcj] using hV _ hv⟩
    have h₁ : InGap c (m + 1) x₁ := by
      refine ⟨by simp [x₁, hcj], fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · have := hc.monotone (show i ≤ j from Nat.lt_succ_iff.1 hi)
        simp only [x₁, add_re, ofReal_re, I_re, add_zero]
        linarith
      · have h1 := hc (show j < i from hi)
        have h2 := hne i (ne_of_gt (show j < i from hi))
        rw [abs_of_pos (sub_pos.2 h1)] at h2
        simp only [x₁, add_re, ofReal_re, I_re, add_zero]
        linarith
    have h₂ : InGap c m x₂ := by
      refine ⟨by simp [x₂, hcj], fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · have h1 := hc (show i < j from hi)
        have h2 := hne i (ne_of_lt (show i < j from hi))
        rw [abs_of_neg (sub_neg.2 h1)] at h2
        simp only [x₂, add_re, sub_re, ofReal_re, I_re, add_zero]
        linarith
      · have := hc.monotone (show j ≤ i from hi)
        simp only [x₂, add_re, sub_re, ofReal_re, I_re, add_zero]
        linarith
    rw [hhom p (((upperSegment hV hx.1 h₁.1).trans (upperSegment hV h₁.1 h₂.1)).trans
        (upperSegment hV h₂.1 hy.1)) (homotopic_of_im_pos hV hp fun t => ?_), hmul, hmul,
      hone _ (hx.upperSegment_mem_cutPlane hV h₁), one_mul,
      hcross (c j) _ (fun t => ⟨upperSegment_im hV h₁.1 h₂.1 t, ?_⟩) (by simp [x₁, hε0])
        (by simp [x₂, hε0]),
      ih (Nat.le_of_succ_le hm) h₂ _ (upperSegment_im hV h₂.1 hy.1), ← op_mul]
    · congr 1
      rw [List.take_succ_eq_append_getElem (by simpa using hm)]
      simp [j]
    · have h3 := (convex_halfSpace_re_gt ((c j : ℂ).re - δ)).lineMap_mem (x := (x₁ : ℂ)) (y := x₂)
        (by simp [x₁]; linarith) (by simp [x₂, hεδ]) t.2
      have h4 := (convex_halfSpace_re_lt ((c j : ℂ).re + δ)).lineMap_mem (x := (x₁ : ℂ)) (y := x₂)
        (by simp [x₁, hεδ]) (by simp [x₂]; linarith) t.2
      exact abs_sub_lt_iff.2 ⟨sub_lt_iff_lt_add'.2 h4, sub_lt_comm.1 h3⟩
    · rw [Path.trans_apply]
      split_ifs
      · rw [Path.trans_apply]
        split_ifs <;> exact upperSegment_im ..
      · exact upperSegment_im ..

/-- There is a point to the left of all punctures. -/
theorem exists_inGap_zero (hV : ∀ v ∈ V, v.im = 0) (c : Fin n ≃ V) : ∃ y : ↥Vᶜ, InGap c 0 y := by
  have := Finite.of_equiv _ c
  obtain ⟨B, hB⟩ := (V.toFinite.image re).bddBelow
  refine ⟨⟨(B - 1 : ℝ) + I, fun hv => by simpa using hV _ hv⟩, by simp, fun i => ⟨fun h => ?_, fun _ => ?_⟩⟩
  · exact absurd h (Nat.not_lt_zero _)
  · have := hB (mem_image_of_mem re (c i).2)
    simp only [add_re, ofReal_re, I_re, add_zero]
    linarith

/-- A circle with its centre on the axis, run through from its lowest point, crosses the half-lines
above the punctures that it encloses. -/
theorem crossing_circle (hV : ∀ v ∈ V, v.im = 0) (hc : StrictMono fun i => (c i : ℂ).re) (hδ : 0 < δ)
    (hmul : ∀ {x y z : ↥Vᶜ} (p : Path x y) (q : Path y z), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hhom : ∀ {x y : ↥Vᶜ} (p q : Path x y), p.Homotopic q → Ψ _ _ p = Ψ _ _ q)
    (hone : ∀ {x y : ↥Vᶜ} (p : Path x y), (∀ t, (p t : ℂ) ∈ cutPlane V) → Ψ _ _ p = 1)
    (hcross : ∀ (c : V) {x y : ↥Vᶜ} (p : Path x y),
      (∀ t, 0 < (p t : ℂ).im ∧ |(p t : ℂ).re - (c : ℂ).re| < δ) →
      (c : ℂ).re < (x : ℂ).re → (y : ℂ).re < (c : ℂ).re → Ψ _ _ p = op (.of c))
    {z₀ : ℂ} (hz₀ : z₀.im = 0) {r : ℝ} (hr : 0 < r) {l m : ℕ} (hl : l ≤ n) (hm : m ≤ n)
    (hcm : ∀ i : Fin n, (i < m → (c i : ℂ).re < z₀.re + r / 2) ∧ (m ≤ i → z₀.re + r < (c i : ℂ).re))
    (hcl : ∀ i : Fin n, (i < l → (c i : ℂ).re < z₀.re - r) ∧ (l ≤ i → z₀.re - r / 2 < (c i : ℂ).re))
    {e : ↥Vᶜ} (κ : Path e e) (hκ : ∀ t, (κ t : ℂ) = z₀ + exp (2 * Real.pi * t * I) * (-(r * I))) :
    Ψ _ _ κ * op ((List.ofFn fun i => FreeGroup.of (c i)).take l).prod =
      op ((List.ofFn fun i => FreeGroup.of (c i)).take m).prod := by
  have hcast : ∀ {x y x' y' : ↥Vᶜ} (p : Path x y) (hx : x' = x) (hy : y' = y),
      Ψ _ _ (p.cast hx hy) = Ψ _ _ p := by
    rintro _ _ _ _ p rfl rfl
    rfl
  have hval : ∀ t, (κ t : ℂ) = z₀ + r * exp ((2 * Real.pi * t - Real.pi / 2 : ℝ) * I) := fun t => by
    rw [hκ, ofReal_sub, sub_mul, exp_sub]
    have : exp ((Real.pi / 2 : ℝ) * I) = I := by
      push_cast
      exact exp_pi_div_two_mul_I
    rw [this, div_I]
    push_cast
    ring
  have hre : ∀ t, (κ t : ℂ).re = z₀.re + r * Real.cos (2 * Real.pi * t - Real.pi / 2) := fun t => by
    rw [hval, add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : ∀ t, (κ t : ℂ).im = r * Real.sin (2 * Real.pi * t - Real.pi / 2) := fun t => by
    rw [hval, add_im, im_ofReal_mul, exp_ofReal_mul_I_im, hz₀, zero_add]
  have hpi := Real.pi_pos
  let t₁ : unitInterval := ⟨5 / 12, by norm_num, by norm_num⟩
  let t₂ : unitInterval := ⟨7 / 12, by norm_num, by norm_num⟩
  have h12 : t₁ ≤ t₂ := show (5 / 12 : ℝ) ≤ 7 / 12 by norm_num
  have e₁ : 2 * Real.pi * (t₁ : ℝ) - Real.pi / 2 = Real.pi / 3 := by
    show 2 * Real.pi * (5 / 12) - Real.pi / 2 = Real.pi / 3
    ring
  have e₂ : 2 * Real.pi * (t₂ : ℝ) - Real.pi / 2 = Real.pi - Real.pi / 3 := by
    show 2 * Real.pi * (7 / 12) - Real.pi / 2 = Real.pi - Real.pi / 3
    ring
  have g₁ : InGap c m (κ t₁) := by
    refine ⟨?_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [him, e₁, Real.sin_pi_div_three]
      positivity
    · rw [hre, e₁, Real.cos_pi_div_three]
      linarith [(hcm i).1 hi]
    · rw [hre, e₁, Real.cos_pi_div_three]
      linarith [(hcm i).2 hi]
  have g₂ : InGap c l (κ t₂) := by
    refine ⟨?_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [him, e₂, Real.sin_pi_sub, Real.sin_pi_div_three]
      positivity
    · rw [hre, e₂, Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith [(hcl i).1 hi]
    · rw [hre, e₂, Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith [(hcl i).2 hi]
  have h₁ : ∀ t ≤ t₁, (κ t : ℂ) ∈ cutPlane V := fun t ht v hv hvr => by
    obtain ⟨i, hi⟩ := c.surjective ⟨v, hv⟩
    have hi' : (c i : ℂ) = v := congrArg Subtype.val hi
    have ht' : (t : ℝ) ≤ 5 / 12 := ht
    have ht0 := t.2.1
    rw [him, hV v hv]
    by_contra h0
    have hφ : 0 ≤ 2 * Real.pi * t - Real.pi / 2 := by
      by_contra hφ
      exact h0 (mul_neg_of_pos_of_neg hr
        (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hφ) (by nlinarith)))
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hφ (by linarith : Real.pi / 3 ≤ Real.pi)
      (by nlinarith)
    rw [Real.cos_pi_div_three] at hcos
    have h1 := mul_le_mul_of_nonneg_left hcos hr.le
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * t - Real.pi / 2)) hr.le
    rw [hre, ← hi'] at hvr
    rcases lt_or_ge (i : ℕ) m with h | h
    · linarith [(hcm i).1 h]
    · linarith [(hcm i).2 h]
  have h₂ : ∀ t, t₂ ≤ t → (κ t : ℂ) ∈ cutPlane V := fun t ht v hv hvr => by
    obtain ⟨i, hi⟩ := c.surjective ⟨v, hv⟩
    have hi' : (c i : ℂ) = v := congrArg Subtype.val hi
    have ht' : 7 / 12 ≤ (t : ℝ) := ht
    have ht1 := t.2.2
    rw [him, hV v hv]
    by_contra h0
    have hφ : 2 * Real.pi * t - Real.pi / 2 ≤ Real.pi := by
      by_contra hφ
      refine h0 (mul_neg_of_pos_of_neg hr ?_)
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by linarith)
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.pi - Real.pi / 3) hφ
      (by nlinarith)
    rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hcos
    have h1 := mul_le_mul_of_nonneg_left hcos hr.le
    have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * t - Real.pi / 2)) hr.le
    rw [hre, ← hi'] at hvr
    rcases lt_or_ge (i : ℕ) l with h | h
    · linarith [(hcl i).1 h]
    · linarith [(hcl i).2 h]
  have h₃ : ∀ t, t₁ ≤ t → t ≤ t₂ → 0 < (κ t : ℂ).im := fun t ht ht' => by
    have h1 : 5 / 12 ≤ (t : ℝ) := ht
    have h2 : (t : ℝ) ≤ 7 / 12 := ht'
    rw [him]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
  have hsub : ∀ (P : ℂ → Prop) {s t : unitInterval}, s ≤ t →
      (∀ u, s ≤ u → u ≤ t → P (κ u)) → ∀ u, P (κ.subpath s t u) := fun P s t hst hP u => by
    obtain ⟨v, hv, hv'⟩ := κ.range_subpath_of_le s t hst ▸ mem_range_self u
    exact hv' ▸ hP v hv.1 hv.2
  have hmid : Ψ _ _ κ = Ψ _ _ (κ.subpath t₁ t₂) := by
    rw [← hcast κ κ.source κ.target, ← Path.subpath_zero_one,
      ← hhom _ _ ⟨.subpathTransSubpath κ 0 t₂ 1⟩, hmul, ← hhom _ _ ⟨.subpathTransSubpath κ 0 t₁ t₂⟩,
      hmul, hone _ (hsub _ t₁.2.1 fun u _ hu => h₁ u hu),
      hone _ (hsub _ t₂.2.2 fun u hu _ => h₂ u hu), one_mul, mul_one]
  obtain ⟨y, hy⟩ := exists_inGap_zero hV c
  have hpos : ∀ u, 0 < (κ.subpath t₁ t₂ u : ℂ).im := hsub (fun z => 0 < z.im) h12 h₃
  rw [hmid, ← g₂.crossing hV hc hδ hmul hhom hone hcross hl hy _ (upperSegment_im hV g₂.1 hy.1), ← hmul]
  refine g₁.crossing hV hc hδ hmul hhom hone hcross hm hy _ fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  exacts [hpos _, upperSegment_im ..]

end Gap

/-- A loop that runs along an arc, round a closed curve and back along the arc represents the closed
curve. -/
theorem representsLoop_trans_symm {X : Type*} [TopologicalSpace X] {x y : X} (a : Path x y)
    (κ : Path y y) (γ : C(Circle, X)) (h : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = κ t) :
    RepresentsLoop (.fromPath (.mk ((a.trans κ).trans a.symm))) γ := by
  have e : FundamentalGroup.fromPath (.mk ((a.trans κ).trans a.symm)) =
      (fundamentalGroupMulEquivOfPath a).symm (.fromPath (.mk κ)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  rw [e, ← representsLoop_mulEquivOfPath_iff a, MulEquiv.apply_symm_apply]
  exact representsLoop_fromPath κ γ h

/-- A meridian represents the small circles about its puncture. -/
theorem representsLoop_meridian {b e : ↥Vᶜ} (a : Path b e) {c : ℂ}
    (h : closedBall c (dist (e : ℂ) c) ∩ V = {c}) {r : ℝ} (hr : 0 < r) (h' : closedBall c r ∩ V = {c})
    {γ : C(Circle, ↥Vᶜ)} (hγ : ∀ z, (γ z : ℂ) = c + r * z) :
    RepresentsLoop (.fromPath (.mk (meridian a h))) γ := by
  have hc : c ∈ V := (h.symm ▸ mem_singleton c : c ∈ closedBall c _ ∩ V).2
  have hec : (e : ℂ) - c ≠ 0 := sub_ne_zero.2 fun h0 => e.2 (h0 ▸ hc)
  have hmem : ∀ z : Circle, c + z * (e - c) ∉ V := fun z => by
    refine notMem_of_dist_le h ?_ (by simpa using hec)
    rw [dist_eq, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul, dist_eq]
  let γ' : C(Circle, ↥Vᶜ) := ⟨fun z => ⟨c + z * (e - c), hmem z⟩, by fun_prop⟩
  have hγ' : RepresentsLoop (.fromPath (.mk (meridian a h))) γ' :=
    representsLoop_trans_symm a _ γ' fun t => Subtype.ext (by simp [γ', Circle.coe_exp])
  refine hγ'.of_homotopic (homotopic_of_concentric hec (ofReal_ne_zero.2 hr.ne') (fun v hv hd => ?_)
    (fun _ => rfl) fun z => (hγ z).trans (by ring))
  rw [← dist_eq, norm_real, Real.norm_of_nonneg hr.le] at hd
  have hvc : v = c := by
    rcases le_total (dist (e : ℂ) c) r with hle | hle
    · rw [uIcc_of_le hle] at hd
      exact mem_singleton_iff.1 (h' ▸ ⟨mem_closedBall.2 hd.2, hv⟩)
    · rw [uIcc_of_ge hle] at hd
      exact mem_singleton_iff.1 (h ▸ ⟨mem_closedBall.2 hd.2, hv⟩)
  rw [hvc, dist_self] at hd
  exact (lt_min (norm_pos_iff.2 hec) hr).not_ge (dist_eq (e : ℂ) c ▸ hd.1)

section Represents

variable {n : ℕ} {c : Fin n ≃ V} {b : ↥Vᶜ}

/-- The product of the standard generators, numbered from the left to the right, is the class of a
loop that runs once counterclockwise round a large circle. -/
theorem exists_prod_standardGenerator (hV : ∀ v ∈ V, v.im = 0) (hb : (b : ℂ).im < 0)
    (hc : StrictMono fun i => (c i : ℂ).re) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (h : ∀ i, closedBall (c i : ℂ) (ρ i) ∩ V = {(c i : ℂ)}) {R : ℝ} (hR : 0 < R)
    (hVR : ∀ v ∈ V, 2 * |v.re| < R) :
    ∃ (e : ↥Vᶜ) (a : Path b e) (κ : Path e e),
      (∀ t, (κ t : ℂ) = exp (2 * Real.pi * t * I) * (-(R * I))) ∧
      (List.ofFn fun i => standardGenerator hV hb (hρ i) (h i)).prod =
        .fromPath (.mk ((a.trans κ).trans a.symm)) := by
  have := Finite.of_equiv _ c
  obtain ⟨δ, hδ, ψ, Ψ, hmul, hhom, hone, hcross, hψ⟩ := exists_crossing V.toFinite hV hb
  have hgen : ∀ i, ψ (standardGenerator hV hb (hρ i) (h i)) = .of (c i) := fun i => by
    have him : (c i : ℂ).im = 0 := hV _ (c i).2
    have hfar : ∀ j, j ≠ i → ρ i < |(c j : ℂ).re - (c i : ℂ).re| := fun j hj => by
      by_contra hle
      refine hj (c.injective (Subtype.ext (mem_singleton_iff.1
        (h i ▸ ⟨mem_closedBall.2 ?_, (c j).2⟩))))
      have e : (c j : ℂ) - c i = (((c j : ℂ).re - (c i : ℂ).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [him, hV _ (c j).2])
      rw [dist_eq, e, norm_real, Real.norm_eq_abs]
      exact not_lt.1 hle
    have hlt : ∀ j < i, (c j : ℂ).re < (c i : ℂ).re - ρ i := fun j hj => by
      have h1 := hfar j hj.ne
      rw [abs_of_neg (sub_neg.2 (hc hj))] at h1
      linarith
    have hgt : ∀ j, i < j → (c i : ℂ).re + ρ i < (c j : ℂ).re := fun j hj => by
      have h1 := hfar j hj.ne'
      rw [abs_of_pos (sub_pos.2 (hc hj))] at h1
      linarith
    have hi := hρ i
    have key : ∀ {e : ↥Vᶜ} (κ : Path e e),
        (∀ t, (κ t : ℂ) = c i + exp (2 * Real.pi * t * I) * (-(ρ i * I))) →
        Ψ _ _ κ = op (.of (c i)) := fun κ hκ => by
      have h1 := crossing_circle hV hc hδ hmul hhom hone hcross him hi i.2.le
        (Nat.succ_le_of_lt i.2)
        (fun j => ⟨fun hj => ?_, fun hj => hgt j hj⟩) (fun j => ⟨fun hj => hlt j hj, fun hj => ?_⟩) κ hκ
      · rw [Nat.succ_eq_add_one, List.take_succ_eq_append_getElem (by simp), List.prod_append, op_mul] at h1
        simpa using h1
      · linarith [hc.monotone (show j ≤ i from Nat.lt_succ_iff.1 hj)]
      · linarith [hc.monotone (show i ≤ j from hj)]
    rw [standardGenerator, hψ, meridian, hmul, hmul, hone, one_mul, key, hone, mul_one, unop_op]
    · exact fun t => mem_cutPlane_of_im_neg hV ((convex_halfSpace_im_lt 0).lineMap_mem hb
        (by simpa [him] using hi) (unitInterval.symm t).2)
    · intro t
      simp
    · exact fun t => mem_cutPlane_of_im_neg hV ((convex_halfSpace_im_lt 0).lineMap_mem hb
        (by simpa [him] using hi) t.2)
  have hI : (-(R * I) : ℂ).im < 0 := by simpa using hR
  let e : ↥Vᶜ := ⟨-(R * I), fun hv => hI.ne (hV _ hv)⟩
  let a : Path b e := {
    toFun := fun t => ⟨AffineMap.lineMap (b : ℂ) e (t : ℝ), fun hv =>
      (convex_halfSpace_im_lt 0 |>.lineMap_mem hb hI t.2).ne (hV _ hv)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp)
    target' := Subtype.ext (by simp) }
  let κ : Path e e := {
    toFun := fun t => ⟨exp (2 * Real.pi * t * I) * (-(R * I)), fun hv => by
      have h1 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        simpa using norm_exp_ofReal_mul_I (2 * Real.pi * t)
      have h2 : |(exp (2 * Real.pi * t * I) * (-(R * I))).re| = R := by
        rw [abs_re_eq_norm.2 (hV _ hv), norm_mul, h1]
        simpa using hR.le
      linarith [hVR _ hv]⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp [e])
    target' := Subtype.ext (by simp [e, exp_two_pi_mul_I]) }
  refine ⟨e, a, κ, fun t => rfl, ψ.injective ?_⟩
  have hκ := crossing_circle hV hc hδ hmul hhom hone hcross (z₀ := 0) rfl hR (Nat.zero_le n) le_rfl
    (fun j => ⟨fun _ => ?_, fun hj => absurd j.2 (not_lt.2 hj)⟩)
    (fun j => ⟨fun hj => absurd hj (Nat.not_lt_zero _), fun _ => ?_⟩) κ fun t => (zero_add _).symm
  · rw [List.take_zero, List.prod_nil, op_one, mul_one, List.take_of_length_le (by simp)] at hκ
    have ha : ∀ t, (a t : ℂ) ∈ cutPlane V := fun t =>
      mem_cutPlane_of_im_neg hV ((convex_halfSpace_im_lt 0).lineMap_mem hb hI t.2)
    rw [hψ, hmul, hmul, hone a ha, hone a.symm fun t => ha _, one_mul, mul_one, hκ, unop_op,
      map_list_prod, List.map_ofFn]
    congr 2
    exact funext hgen
  · have := hVR _ (c j).2
    rw [zero_re, zero_add]
    linarith [le_abs_self (c j : ℂ).re]
  · have := hVR _ (c j).2
    rw [zero_re, zero_sub]
    linarith [neg_abs_le (c j : ℂ).re]

/-- The product of the standard generators, numbered from the left to the right, represents the
circles that enclose all punctures. -/
theorem representsLoop_prod_standardGenerator (hV : ∀ v ∈ V, v.im = 0) (hb : (b : ℂ).im < 0)
    (hc : StrictMono fun i => (c i : ℂ).re) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (h : ∀ i, closedBall (c i : ℂ) (ρ i) ∩ V = {(c i : ℂ)}) {r : ℝ} (hr : 0 < r)
    (hVr : V ⊆ ball 0 r) {γ : C(Circle, ↥Vᶜ)} (hγ : ∀ z, (γ z : ℂ) = r * z) :
    RepresentsLoop (List.ofFn fun i => standardGenerator hV hb (hρ i) (h i)).prod γ := by
  have hre : ∀ v ∈ V, |v.re| < r := fun v hv =>
    (abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 (hVr hv))
  obtain ⟨e, a, κ, hκ, hprod⟩ := exists_prod_standardGenerator hV hb hc hρ h
    (R := 2 * r) (by positivity) fun v hv => by linarith [hre v hv]
  have hw : (-((2 * r : ℝ) * I) : ℂ) ≠ 0 := by simpa using hr.ne'
  have hmem : ∀ z : Circle, (z : ℂ) * (-((2 * r : ℝ) * I)) ∉ V := fun z hv => by
    have h1 := mem_ball_zero_iff.1 (hVr hv)
    rw [norm_mul, Circle.norm_coe, norm_neg, norm_mul, norm_I, norm_real, mul_one, one_mul,
      Real.norm_of_nonneg (by positivity)] at h1
    linarith
  let γ' : C(Circle, ↥Vᶜ) := ⟨fun z => ⟨z * (-((2 * r : ℝ) * I)), hmem z⟩, by fun_prop⟩
  rw [hprod]
  refine (representsLoop_trans_symm a κ γ' fun t => Subtype.ext ?_).of_homotopic
    (homotopic_of_concentric (z₀ := 0) hw (ofReal_ne_zero.2 hr.ne') (fun v hv hd => ?_)
      (fun z => (zero_add _).symm) fun z => (hγ z).trans (by ring))
  · rw [hκ]
    simp [γ', Circle.coe_exp]
  · have h1 := mem_ball.1 (hVr hv)
    rw [norm_neg, norm_mul, norm_I, norm_real, norm_real, mul_one, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (by positivity), uIcc_of_ge (by linarith)] at hd
    exact h1.not_ge hd.1

end Represents

end Published2.PuncturedPlane
