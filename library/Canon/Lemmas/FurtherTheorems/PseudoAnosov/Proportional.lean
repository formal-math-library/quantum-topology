/-
The limit distance is a multiple of the length of vertical segments.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Coarse
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Limit
import Canon.Lemmas.Surface.FlatCover.Anchor.Classes
import Canon.Lemmas.Surface.FlatCover.Parity.Approximation

/-!
# The vertical measures are proportional

Let two flat covers `D` and `D'` of one space be stretched by maps which act in the same way on the
deck transformations.  The limit of the vertical distances of `D` vanishes on the horizontal
segments of `D'`, the two stretch factors agree, and it is a fixed multiple of the length on the
vertical segments of `D'`: every long segment has a piece parallel to a translate of a given one,
so a segment on which the limit is almost as large as possible makes it as large on the given one.

* `FurtherTheorems.PseudoAnosov.IsStretchPair.limDist_hseg`: horizontal segments.
* `FurtherTheorems.PseudoAnosov.IsStretchPair.exists_limDist_vseg`: vertical segments.
* `FurtherTheorems.PseudoAnosov.IsStretchPair.factor_eq`: the stretch factors agree.
* `FurtherTheorems.PseudoAnosov.IsStretchPair.exists_approximates`: the conclusion.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov.IsStretchPair

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {Φ Ψ : X ≃ₜ X} {θ : G ≃* G} {c c' K A : ℝ}
  (h : IsStretchPair D D' Φ Ψ θ c c')
include h

/-- The images of a horizontal segment under the inverse of the second map. -/
theorem isHSeg_iterate {g : ℝ → X} {a : ℝ} (hg : D'.IsHSeg g (Icc 0 a)) (n : ℕ) :
    ∃ g', D'.IsHSeg g' (Icc 0 (a / c' ^ n)) ∧ g' 0 = Ψ.symm^[n] (g 0) ∧
      g' (a / c' ^ n) = Ψ.symm^[n] (g a) := by
  have hc : 0 < c' := one_pos.trans h.one_lt'
  induction n with
  | zero => exact ⟨g, by simpa using hg, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨g', hg', h0, ha⟩ := ih
    have := hg'.stretch h.stretch_symm'
    rw [image_mul_left_Icc' (inv_pos.2 hc), mul_zero, inv_mul_eq_div, div_div, ← pow_succ] at this
    refine ⟨_, this, ?_, ?_⟩
    · simp only [zero_div, h0, Function.iterate_succ_apply']
    · rw [div_inv_eq_mul, pow_succ, ← div_div, div_mul_cancel₀ _ hc.ne', ha,
        Function.iterate_succ_apply']

/-- The images of a vertical segment under the inverse of the second map. -/
theorem isVSeg_iterate {g : ℝ → X} {a : ℝ} (hg : D'.IsVSeg g (Icc 0 a)) (n : ℕ) :
    ∃ g', D'.IsVSeg g' (Icc 0 (a * c' ^ n)) ∧ g' 0 = Ψ.symm^[n] (g 0) ∧
      g' (a * c' ^ n) = Ψ.symm^[n] (g a) := by
  have hc : 0 < c' := one_pos.trans h.one_lt'
  induction n with
  | zero => exact ⟨g, by simpa using hg, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨g', hg', h0, ha⟩ := ih
    have := hg'.stretch h.stretch_symm'
    have e : (fun t : ℝ => t / c'⁻¹) '' Icc 0 (a * c' ^ n) = Icc 0 (a * c' ^ (n + 1)) := by
      simp only [div_inv_eq_mul]
      rw [image_mul_right_Icc' _ _ hc, zero_mul, mul_assoc, ← pow_succ]
    rw [e] at this
    refine ⟨_, this, ?_, ?_⟩
    · simp only [zero_mul, h0, Function.iterate_succ_apply']
    · rw [pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hc.ne', ha, Function.iterate_succ_apply']

variable [PreconnectedSpace X] (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K)
  (hA : ∀ (g : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ 1 → D'.IsHSeg g (Icc 0 a) ∨ D'.IsVSeg g (Icc 0 a) →
    vdist D (g 0) (g a) ≤ A)
include hK hA

/-- The limit distance is bounded on short segments. -/
theorem limDist_le {g : ℝ → X} {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hg : D'.IsHSeg g (Icc 0 a) ∨ D'.IsVSeg g (Icc 0 a)) :
    limDist D Φ Ψ (g 0) (g a) ≤ A + 2 * (K * (c / (c - 1))) := by
  have := (abs_le.1 (h.abs_limDist_sub_vdist_le hK (g 0) (g a))).1
  linarith [hA g a h0 h1 hg]

/-- **Horizontal segments** have limit distance zero. -/
theorem limDist_hseg {g : ℝ → X} {a : ℝ} (ha : 0 ≤ a) (hg : D'.IsHSeg g (Icc 0 a)) :
    limDist D Φ Ψ (g 0) (g a) = 0 := by
  have h0 : Tendsto (fun n => (A + 2 * (K * (c / (c - 1)))) / c ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt h.one_lt)
  refine le_antisymm (ge_of_tendsto h0 ?_) (h.limDist_nonneg hK _ _)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h.one_lt').eventually_ge_atTop a] with n hn
  have hcn : 0 < c' ^ n := pow_pos (one_pos.trans h.one_lt') n
  obtain ⟨g', h1, h2, h3⟩ := h.isHSeg_iterate hg n
  have := h.limDist_le hK hA (div_nonneg ha hcn.le) ((div_le_one hcn).2 hn) (Or.inl h1)
  rwa [h2, h3, h.limDist_symm_iterate hK, ← le_div_iff₀' (pow_pos (one_pos.trans h.one_lt) n)]
    at this

omit hA in
/-- A linear bound on short vertical segments gives one on all. -/
theorem limDist_vseg_le {M Q : ℝ} (hQ : 0 ≤ Q) (hM : ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ 1 →
    D'.IsVSeg m (Icc 0 a) → limDist D Φ Ψ (m 0) (m a) ≤ M * a + Q) {m : ℝ → X} {a : ℝ}
    (ha : 0 ≤ a) (hm : D'.IsVSeg m (Icc 0 a)) :
    limDist D Φ Ψ (m 0) (m a) ≤ M * a + Q * (a + 1) := by
  have key : ∀ (n : ℕ) (m : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ n → D'.IsVSeg m (Icc 0 a) →
      limDist D Φ Ψ (m 0) (m a) ≤ M * a + Q * n := fun n => by
    induction n with
    | zero =>
      intro m a ha hn hm
      obtain rfl : a = 0 := le_antisymm (by simpa using hn) ha
      simp [h.limDist_self hK]
    | succ n ih =>
      intro m a ha hn hm
      push_cast at hn ⊢
      rcases le_total a 1 with h1 | h1
      · refine (hM m a ha h1 hm).trans ?_
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · have e1 := ih m (a - 1) (by linarith) (by linarith)
          (hm.mono (Icc_subset_Icc_right (by linarith)))
        have e2 := hM _ 1 zero_le_one le_rfl (hm.comp_add_const (a - 1) (s' := Icc 0 1) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        simp only [zero_add, add_sub_cancel] at e2
        linarith [h.limDist_triangle hK (m 0) (m (a - 1)) (m a)]
  refine (key ⌈a⌉₊ m a ha (Nat.le_ceil a) hm).trans ?_
  gcongr
  exact (Nat.ceil_lt_add_one ha).le

/-- On the horizontal lines of a natural map the limit distance is zero. -/
theorem limDist_natural_add {f : ℂ → X} {U : Set ℂ} (hf : IsNatural D'.charts f U) {z : ℂ} {a : ℝ}
    (hU : ∀ t ∈ uIcc 0 a, (t : ℂ) + z ∈ U) : limDist D Φ Ψ (f z) (f (a + z)) = 0 := by
  rcases le_total 0 a with ha | ha
  · rw [uIcc_of_le ha] at hU
    simpa using h.limDist_hseg hK hA ha (isHSeg_comp hf 1 z fun t ht => by simpa using hU t ht)
  · rw [uIcc_of_ge ha] at hU
    simpa using h.limDist_hseg hK hA (neg_nonneg.2 ha) (isHSeg_comp hf (-1) z fun t ht => by
      simpa using hU (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- A multiple of the limit distance which is at most the length on vertical segments is a height
of the second cover. -/
theorem isHeight_limDist {N : ℝ} (hN : 0 ≤ N) (hv : ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a →
    D'.IsVSeg m (Icc 0 a) → N * limDist D Φ Ψ (m 0) (m a) ≤ a) (x : X) :
    IsHeight D' fun y => N * limDist D Φ Ψ x y := by
  have hv' : ∀ (f : ℂ → X) (U : Set ℂ) (z : ℂ) (a : ℝ), IsNatural D'.charts f U →
      (∀ t ∈ uIcc 0 a, (t : ℂ) * I + z ∈ U) →
      N * limDist D Φ Ψ (f z) (f (a * I + z)) ≤ |a| := fun f U z a hf hU => by
    rcases le_total 0 a with ha | ha
    · rw [uIcc_of_le ha] at hU
      rw [abs_of_nonneg ha]
      simpa using hv _ a ha (isVSeg_comp hf 1 z fun t ht => by simpa using hU t ht)
    · rw [uIcc_of_ge ha] at hU
      rw [abs_of_nonpos ha]
      simpa using hv _ (-a) (neg_nonneg.2 ha) (isVSeg_comp hf (-1) z fun t ht => by
        simpa using hU (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  refine IsHeight.of_isNatural (continuous_const.mul (h.continuous_limDist hK x))
    fun f U hU hf z hz => ?_
  obtain ⟨r, hr, hrU⟩ := exists_rectangle_subset (hU.mem_nhds hz)
  have hR := (isOpen_Ioo (a := z.re - r) (b := z.re + r)).reProdIm
    (isOpen_Ioo (a := z.im - r) (b := z.im + r))
  filter_upwards [hR.mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩] with w hw
  have e1 := h.limDist_natural_add hK hA hf (z := z) (a := w.re - z.re) fun t ht => by
    refine hrU ⟨?_, ?_⟩
    · have := ordConnected_Ioo.uIcc_subset (s := Ioo (-r) r) (x := 0) ⟨by linarith, hr⟩
        (show w.re - z.re ∈ _ from ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩) ht
      simp only [mem_preimage, add_re, ofReal_re]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp only [mem_preimage, add_im, ofReal_im, zero_add]
      exact ⟨by linarith, by linarith⟩
  have e2 := hv' f U (((w.re - z.re : ℝ) : ℂ) + z) (w.im - z.im) hf fun t ht => by
    refine hrU ⟨?_, ?_⟩
    · simpa using hw.1
    · have := ordConnected_Ioo.uIcc_subset (s := Ioo (-r) r) (x := 0) ⟨by linarith, hr⟩
        (show w.im - z.im ∈ _ from ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩) ht
      simp only [mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have e : ((w.im - z.im : ℝ) : ℂ) * I + (((w.re - z.re : ℝ) : ℂ) + z) = w := by
    apply Complex.ext <;> simp
  rw [e] at e2
  have t1 := h.limDist_triangle hK (f z) (f (((w.re - z.re : ℝ) : ℂ) + z)) (f w)
  have t2 := h.limDist_triangle hK x (f z) (f w)
  have t3 := h.limDist_triangle hK x (f w) (f z)
  rw [limDist_comm (f w)] at t3
  rw [e1, zero_add] at t1
  rw [← mul_sub, abs_mul, abs_of_nonneg hN]
  refine (mul_le_mul_of_nonneg_left ?_ hN).trans e2
  rw [abs_le]
  constructor <;> linarith

/-- A bound on vertical segments is one for all points. -/
theorem mul_limDist_le {N : ℝ} (hN : 0 ≤ N) (hv : ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a →
    D'.IsVSeg m (Icc 0 a) → N * limDist D Φ Ψ (m 0) (m a) ≤ a) (x y : X) :
    N * limDist D Φ Ψ x y ≤ vdist D' x y := by
  have := (h.isHeight_limDist hK hA hN hv x).abs_sub_le_vdist x y
  rwa [h.limDist_self hK, mul_zero, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg hN (h.limDist_nonneg hK x y))] at this

/-- A multiple of the limit distance which is at most the length on vertical segments is not
arbitrarily large. -/
theorem exists_mul_limDist_gt [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [ContinuousConstSMul G X] :
    ∃ m a, 0 ≤ a ∧ D'.IsVSeg m (Icc 0 a) ∧ 0 < limDist D Φ Ψ (m 0) (m a) := by
  by_contra! H
  -- all limit distances vanish
  have h0 : ∀ x y, limDist D Φ Ψ x y ≤ 0 := fun x y => by
    by_contra! hxy
    have := h.mul_limDist_le hK hA (N := (vdist D' x y + 1) / limDist D Φ Ψ x y)
      (div_nonneg (by linarith [vdist_nonneg D' x y]) hxy.le)
      (fun m a ha hm => by
        rw [le_antisymm (H m a ha hm) (h.limDist_nonneg hK _ _), mul_zero]
        exact ha) x y
    rw [div_mul_cancel₀ _ hxy.ne'] at this
    linarith
  -- but a complete vertical leaf is unbounded
  obtain ⟨x, -, e, he, hx⟩ := exists_regular_mem D (z := Classical.arbitrary X) univ_mem
  obtain ⟨l, hl, -⟩ := exists_leaf_mem (D := D.rotate) (point_ne_of_mem_source he hx) univ_mem
  set B := 2 * (K * (c / (c - 1)))
  have h1 := vdist_vseg h.irreducible (isHSeg_rotate_univ.1 hl) ordConnected_univ (mem_univ 0)
    (mem_univ (B + 1))
  have h2 := (abs_le.1 (h.abs_limDist_sub_vdist_le hK (l 0) (l (B + 1)))).2
  rw [h1, zero_sub, abs_neg] at h2
  linarith [h0 (l 0) (l (B + 1)), le_abs_self (B + 1)]

/-- The limit distance grows at most linearly on vertical segments. -/
theorem exists_limDist_vseg_le : ∃ B ≥ 0, ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a → D'.IsVSeg m (Icc 0 a) →
    limDist D Φ Ψ (m 0) (m a) ≤ B * (a + 1) := by
  refine ⟨max 0 (A + 2 * (K * (c / (c - 1)))), le_max_left _ _, fun m a ha hm => ?_⟩
  have := h.limDist_vseg_le hK (M := 0) (le_max_left 0 (A + 2 * (K * (c / (c - 1)))))
    (fun m a ha h1 hm => by
      rw [zero_mul, zero_add]
      exact (h.limDist_le hK hA ha h1 (Or.inr hm)).trans (le_max_right _ _)) ha hm
  rwa [zero_mul, zero_add] at this

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X]

/-- **The stretch factors agree**, one inequality. -/
theorem factor_le : c ≤ c' := by
  by_contra! hlt
  obtain ⟨m, a, ha, hm, hpos⟩ := h.exists_mul_limDist_gt hK hA
  obtain ⟨B, hB, hBv⟩ := h.exists_limDist_vseg_le hK hA
  have hc : 0 < c := one_pos.trans h.one_lt
  have hc' : 0 < c' := one_pos.trans h.one_lt'
  have h0 : Tendsto (fun n => B * (a * (c' / c) ^ n + 1 / c ^ n)) atTop (𝓝 (B * (a * 0 + 0))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc'.le hc.le)
      ((div_lt_one hc).2 hlt)).const_mul a).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt h.one_lt))).const_mul B
  rw [mul_zero, add_zero, mul_zero] at h0
  refine hpos.not_ge (ge_of_tendsto' h0 fun n => ?_)
  have hcn := pow_pos hc n
  obtain ⟨m', h1, h2, h3⟩ := h.isVSeg_iterate hm n
  have := hBv m' _ (mul_nonneg ha (pow_pos hc' n).le) h1
  rw [h2, h3, h.limDist_symm_iterate hK, ← le_div_iff₀' hcn] at this
  refine this.trans_eq ?_
  rw [div_pow]
  field_simp

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Every long vertical segment contains a piece parallel to a translate of a given one. -/
theorem exists_parallel {m₀ : ℝ → X} {t₀ M : ℝ} (ht₀ : 0 < t₀) (hm₀ : D'.IsVSeg m₀ (Icc 0 t₀))
    (hM : ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a → D'.IsVSeg m (Icc 0 a) →
      limDist D Φ Ψ (m 0) (m a) ≤ M * a) :
    ∃ L₀ ≥ 1, ∀ L ≥ L₀, ∀ m, D'.IsVSeg m (Icc 0 L) →
      limDist D Φ Ψ (m 0) (m L) ≤ M * (L - t₀) + limDist D Φ Ψ (m₀ 0) (m₀ t₀) := by
  obtain ⟨δ, hδ, F, hF, hFm⟩ := hm₀.exists_strip ht₀.le
  obtain ⟨H, hH, hmeet⟩ := h.irreducible'.isMinimal_rotate (δ / 2) (half_pos hδ)
  -- all vertical lines of the strip have the same limit distance of the ends
  have hpar : ∀ t ∈ Icc 0 (δ / 2), limDist D Φ Ψ (F t) (F (t₀ * I + t)) =
      limDist D Φ Ψ (m₀ 0) (m₀ t₀) := fun t ht => by
    have e1 := h.limDist_natural_add hK hA hF (z := 0) (a := t) fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      simp only [mem_ofPred_eq, ofReal_im, ofReal_re, add_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩⟩
    have e2 := h.limDist_natural_add hK hA hF (z := t₀ * I) (a := t) fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, add_re, mul_re, sub_self]
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩⟩
    rw [add_zero, ← zero_mul I, ← ofReal_zero, hFm 0 ⟨le_rfl, ht₀.le⟩] at e1
    rw [hFm t₀ ⟨ht₀.le, le_rfl⟩, add_comm] at e2
    have a1 := h.limDist_triangle hK (F t) (m₀ 0) (F (t₀ * I + t))
    have a2 := h.limDist_triangle hK (m₀ 0) (m₀ t₀) (F (t₀ * I + t))
    have a3 := h.limDist_triangle hK (m₀ 0) (F t) (m₀ t₀)
    have a4 := h.limDist_triangle hK (F t) (F (t₀ * I + t)) (m₀ t₀)
    rw [limDist_comm (F t) (m₀ 0)] at a1
    rw [limDist_comm (F (t₀ * I + t)) (m₀ t₀)] at a4
    linarith
  refine ⟨H + 2 * t₀ + 1, by linarith, fun L hL m hm => ?_⟩
  obtain ⟨γ, s, hs, t, ht, hst⟩ := hmeet (fun s => m (t₀ + H - s)) (fun t => F t)
    (isHSeg_rotate.2 ((hm.comp_add_const (t₀ + H) fun u hu => by
      have hu' : -u ∈ Icc 0 H := hu
      exact ⟨by linarith [hu'.2], by linarith [hu'.1]⟩).congr fun u _ => by ring_nf))
    (isVSeg_rotate.2 (by
      simpa using isHSeg_comp hF 1 0 (s := Icc 0 (δ / 2)) fun u hu => by
        simp only [mem_ofPred_eq, Units.val_one, Int.cast_one, one_mul, add_zero, ofReal_im,
          ofReal_re]
        exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩))
  -- the piece runs along the strip in one of the two directions
  have hs' : t₀ + H - s ∈ Icc t₀ (t₀ + H) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  generalize t₀ + H - s = s' at hst hs'
  have hpiece : ∀ p q, 0 ≤ p → p ≤ q → q ≤ L → limDist D Φ Ψ (m p) (m q) ≤ M * (q - p) :=
    fun p q hp hpq hq => by
      simpa using hM _ (q - p) (sub_nonneg.2 hpq) (hm.comp_add_const p (s' := Icc 0 (q - p))
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D'.smul_natural γ F _ hF) hm (w := (t : ℂ))
    (z := (s' : ℂ) * I) (by
      simp only [mem_ofPred_eq, ofReal_im, ofReal_re]
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (mem_image_of_mem _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) (by simpa using hst.symm)
  have hend : ∀ r ∈ Icc 0 L, ((σ : ℤ) : ℝ) * (r - s') = t₀ →
      limDist D Φ Ψ (m s') (m r) = limDist D Φ Ψ (m₀ 0) (m₀ t₀) := fun r hr hrt => by
    have := hσ ((fun t : ℝ => (t : ℂ) * I) '' uIcc s' r)
      (image_mono (uIcc_subset_Icc ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ hr))
      ((isPreconnected_uIcc).image _ (by fun_prop)) (mem_image_of_mem _ left_mem_uIcc) ?_
      (mem_image_of_mem _ right_mem_uIcc)
    · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
      have e : ((σ : ℤ) : ℂ) * ((r : ℂ) * I - s' * I) + t = t₀ * I + t := by
        rw [← hrt]; push_cast; ring
      rw [e] at this
      rw [this, hst, h.limDist_smul, hpar t ht]
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : ((σ : ℤ) : ℝ) * (u - s') ∈ Icc 0 t₀ := by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · simp only [Units.val_one, Int.cast_one, one_mul] at hrt ⊢
          rw [uIcc_of_le (by linarith)] at hu
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
            at hrt ⊢
          rw [uIcc_of_ge (by linarith)] at hu
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have e : ((σ : ℤ) : ℂ) * ((u : ℂ) * I - s' * I) + t =
          (((σ : ℤ) : ℝ) * (u - s') : ℝ) * I + t := by push_cast; ring
      simp only [e, mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero, add_re, mul_re, sub_self, zero_add]
      exact ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩,
        abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have e := hend (s' + t₀) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by simp)
    linarith [hpiece 0 s' le_rfl (by linarith [hs'.1]) (by linarith [hs'.2]),
      hpiece (s' + t₀) L (by linarith [hs'.1]) (by linarith [hs'.2]) le_rfl,
      h.limDist_triangle hK (m 0) (m s') (m L), h.limDist_triangle hK (m s') (m (s' + t₀)) (m L)]
  · have e := hend (s' - t₀) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by simp)
    rw [limDist_comm] at e
    linarith [hpiece 0 (s' - t₀) le_rfl (by linarith [hs'.1]) (by linarith [hs'.2]),
      hpiece s' L (by linarith [hs'.1]) (by linarith [hs'.2]) le_rfl,
      h.limDist_triangle hK (m 0) (m (s' - t₀)) (m L),
      h.limDist_triangle hK (m (s' - t₀)) (m s') (m L)]

/-- **Vertical segments.** The limit distance is a fixed multiple of the length. -/
theorem exists_limDist_vseg (hcc : c = c') : ∃ M > 0, ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a →
    D'.IsVSeg m (Icc 0 a) → limDist D Φ Ψ (m 0) (m a) = M * a := by
  subst hcc
  have hc : 0 < c := one_pos.trans h.one_lt
  obtain ⟨B, hB, hBv⟩ := h.exists_limDist_vseg_le hK hA
  -- scaling a short segment
  have hscale : ∀ (m : ℝ → X) (a L : ℝ), 0 < a → a ≤ L → D'.IsVSeg m (Icc 0 a) →
      ∃ m' n, L < a * c ^ n ∧ a * c ^ n ≤ c * L ∧ D'.IsVSeg m' (Icc 0 (a * c ^ n)) ∧
        limDist D Φ Ψ (m' 0) (m' (a * c ^ n)) = c ^ n * limDist D Φ Ψ (m 0) (m a) :=
    fun m a L ha haL hm => by
      obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div ha).2 haL) h.one_lt
      obtain ⟨m', h1, h2, h3⟩ := h.isVSeg_iterate hm (n + 1)
      refine ⟨m', n + 1, ?_, ?_, h1, ?_⟩
      · rwa [div_lt_iff₀' ha] at hn'
      · rw [le_div_iff₀' ha] at hn
        rw [pow_succ']
        nlinarith
      · rw [h2, h3, h.limDist_symm_iterate hK]
  let S : Set ℝ := {r | ∃ (m : ℝ → X) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ D'.IsVSeg m (Icc 0 a) ∧
    limDist D Φ Ψ (m 0) (m a) / a = r}
  have hS : BddAbove S := ⟨2 * B, by
    rintro _ ⟨m, a, ha, ha1, hm, rfl⟩
    obtain ⟨m', n, h1, h2, h3, h4⟩ := hscale m a 1 ha ha1 hm
    have := hBv m' _ (by positivity) h3
    rw [h4] at this
    rw [div_le_iff₀ ha]
    have hcn := pow_pos hc n
    refine le_of_mul_le_mul_left ?_ hcn
    nlinarith⟩
  have hle : ∀ (m : ℝ → X) (a : ℝ), 0 ≤ a → D'.IsVSeg m (Icc 0 a) →
      limDist D Φ Ψ (m 0) (m a) ≤ sSup S * a := fun m a ha hm => by
    have := h.limDist_vseg_le hK (M := sSup S) le_rfl (fun m a ha ha1 hm => by
      rcases ha.eq_or_lt with rfl | ha
      · simp [h.limDist_self hK]
      · rw [add_zero, ← div_le_iff₀ ha]
        exact le_csSup hS ⟨m, a, ha, ha1, hm, rfl⟩) ha hm
    simpa using this
  obtain ⟨m₁, a₁, ha₁, hm₁, hpos⟩ := h.exists_mul_limDist_gt hK hA
  have hM : 0 < sSup S := by
    by_contra! hS0
    nlinarith [hle m₁ a₁ ha₁ hm₁]
  refine ⟨sSup S, hM, fun m₀ t₀ ht₀ hm₀ => ?_⟩
  rcases ht₀.eq_or_lt with rfl | ht₀
  · simp [h.limDist_self hK]
  refine le_antisymm (hle m₀ t₀ ht₀.le hm₀) ?_
  obtain ⟨L₀, hL₀, hL⟩ := h.exists_parallel hK hA ht₀ hm₀ hle
  by_contra! hlt
  have hcL : 0 < c * L₀ := by positivity
  set d := sSup S * t₀ - limDist D Φ Ψ (m₀ 0) (m₀ t₀) with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  have ha₁' : 0 < a₁ := ha₁.lt_of_ne fun e => hpos.ne' (e ▸ h.limDist_self hK _)
  obtain ⟨_, ⟨m, a, ha, ha1, hm, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (s := S)
    (b := sSup S - d / (c * L₀)) ⟨_, m₁, min a₁ 1, lt_min ha₁' one_pos, min_le_right _ _,
      hm₁.mono (Icc_subset_Icc_right (min_le_left _ _)), rfl⟩ (sub_lt_self _ (div_pos hd0 hcL))
  obtain ⟨m', n, h1, h2, h3, h4⟩ := hscale m a L₀ ha (ha1.trans hL₀) hm
  have e1 := hL _ h1.le m' h3
  rw [h4] at e1
  rw [lt_div_iff₀ ha] at hr
  have e2 := mul_lt_mul_of_pos_left hr (pow_pos hc n)
  have e3 := mul_le_mul_of_nonneg_left h2 (div_pos hd0 hcL).le
  rw [div_mul_cancel₀ _ hcL.ne'] at e3
  linarith

omit hK hA [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The two maps differ by a bounded distance of the first cover, and the short segments of the
second are bounded for it. -/
theorem exists_bounds : ∃ K A, (∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) ∧
    ∀ (g : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ 1 → D'.IsHSeg g (Icc 0 a) ∨ D'.IsVSeg g (Icc 0 a) →
      vdist D (g 0) (g a) ≤ A := by
  obtain ⟨K, hK⟩ := exists_vdist_apply_symm_le D h.stretch.1 h.stretch'.1
  obtain ⟨C, hC, hCh⟩ := exists_vdist_hseg_le D D'
  obtain ⟨C', hC', hCv⟩ := exists_vdist_vseg_le D D'
  refine ⟨K, 2 * C + 2 * C', hK, fun g a ha ha1 hg => ?_⟩
  rcases hg with hg | hg
  · nlinarith [hCh g a ha hg]
  · nlinarith [hCv g a ha hg]

omit hK hA in
/-- **The stretch factors agree.** -/
theorem factor_eq : c = c' := by
  obtain ⟨K, A, hK, hA⟩ := h.exists_bounds
  obtain ⟨K', A', hK', hA'⟩ := h.swap.exists_bounds
  exact le_antisymm (h.factor_le hK hA) (h.swap.factor_le hK' hA')

omit hK hA in
/-- **The comparison maps** carry the vertical measure of the second cover to a multiple of that of
the first. -/
theorem exists_approximates : ∃ k, Approximates D D' (comparison Φ Ψ) k := by
  obtain ⟨K, A, hK, hA⟩ := h.exists_bounds
  obtain ⟨M, hM, hv⟩ := h.exists_limDist_vseg hK hA h.factor_eq
  have hc : 0 < c := one_pos.trans h.one_lt
  have hsmall : ∀ B, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, B / c ^ n ≤ ε := fun B ε hε =>
    eventually_atTop.1 (((tendsto_const_nhds (x := B)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt h.one_lt)).eventually_le_const hε)
  refine ⟨M, hM, ⟨K * (c / (c - 1)), fun n x => ?_⟩, fun ε hε => ?_, fun ε hε => ?_,
    fun ε hε => ?_⟩
  · have := h.vdist_comparison_le hK n.zero_le x
    rwa [pow_zero, div_one, vdist_comm] at this
  · obtain ⟨N, hN⟩ := hsmall (K * (c / (c - 1))) ε hε
    refine ⟨N, fun m hm n hn x => ?_⟩
    rcases le_total m n with hmn | hmn
    · exact (h.vdist_comparison_le hK hmn x).trans (hN m hm)
    · rw [vdist_comm]
      exact (h.vdist_comparison_le hK hmn x).trans (hN n hn)
  · obtain ⟨N, hN⟩ := hsmall (2 * (K * (c / (c - 1)))) ε hε
    refine ⟨N, fun n hn g a ha hg => ?_⟩
    have := (h.limDist_spec hK (g 0) (g a)).2 n
    rw [h.limDist_hseg hK hA ha hg, sub_zero] at this
    exact (le_abs_self _).trans (this.trans (hN n hn))
  · obtain ⟨N, hN⟩ := hsmall (2 * (K * (c / (c - 1)))) ε hε
    refine ⟨N, fun n hn g a ha hg => ?_⟩
    rw [← hv g a ha hg]
    exact ((h.limDist_spec hK (g 0) (g a)).2 n).trans (hN n hn)

end FurtherTheorems.PseudoAnosov.IsStretchPair
