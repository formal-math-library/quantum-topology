/-
The curves over the disc in the normal form of a saddle.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.MorseStep
import Canon.Lemmas.FloerLinks.MorseFlat.ArcsOnLink
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleWindow

/-!
# The levels of a saddle window

The turning parameter of the normal form is continuous.  At each time the level over the disc is
the graph `y₀² = v` of a continuous function of `y₁` and the parameter, between the heights at
which it leaves the disc.  The first link crosses the rim there transversally.

## Main results

* `FloerLinks.MorseFlat.IsSaddleSlab.continuousOn_level`: continuity of the parameter.
* `FloerLinks.MorseFlat.exists_profile`: the graphs.
* `FloerLinks.MorseFlat.IsSaddleSlab.transversal`: transversality at the rim.
-/

open Set Filter Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}
  {P : LinkCobordism K₀ K₁} {t ε r : ℝ} {w θ : ℝ → ℝ}

/-- **The graphs.**  For a small parameter `a` the solutions `v` of
`v - w (v + y₁²) a = y₁² - ε` form one continuous function, negative exactly on `|y₁| < √(ε - a)`
and below the rim exactly between its two crossings. -/
theorem exists_profile (hε : 0 < ε) (hεr : 12 * ε ≤ r ^ 2)
    (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    (hL : ∃ L, 0 ≤ L ∧ 2 * ε * L < 1 ∧ ∀ a b, |w a - w b| ≤ L * |a - b|)
    (hone : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1) (hzero : ∀ a, r ^ 2 / 2 ≤ a → w a = 0) :
    ∃ v : ℝ × ℝ → ℝ, Continuous v ∧
      (∀ a ∈ Icc (0 : ℝ) (2 * ε), ∀ x s,
        (w (x ^ 2 + s ^ 2) * a = x ^ 2 - s ^ 2 + ε ↔ x ^ 2 = v (a, s))) ∧
      (∀ a s, (r ^ 2 + ε) / 2 = s ^ 2 → v (a, s) = (r ^ 2 - ε) / 2) ∧
      (∀ a ∈ Icc (0 : ℝ) (2 * ε), ∀ s, (s ^ 2 < (r ^ 2 + ε) / 2 → v (a, s) + s ^ 2 < r ^ 2) ∧
        (v (a, s) + s ^ 2 ≤ r ^ 2 → s ^ 2 ≤ (r ^ 2 + ε) / 2) ∧
        (v (a, s) ≤ 0 ↔ s ^ 2 ≤ ε - a) ∧ (v (a, s) < 0 ↔ s ^ 2 < ε - a)) := by
  obtain ⟨L, hL0, hL1, hL⟩ := hL
  set clip : ℝ → ℝ := fun a => max 0 (min (2 * ε) a)
  have hclip : ∀ a, clip a ∈ Icc (0 : ℝ) (2 * ε) := fun a =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclip' : ∀ a ∈ Icc (0 : ℝ) (2 * ε), clip a = a := fun a ha => by
    simp only [clip, min_eq_right ha.2, max_eq_right ha.1]
  set f : ℝ × ℝ → ℝ → ℝ := fun p u => w (u + p.2 ^ 2) * clip p.1 + p.2 ^ 2 - ε with hf
  have hex : ∀ p, ∃ u, ∀ c, (c < u ↔ c < f p c) ∧ (c = u ↔ c = f p c) ∧ (u < c ↔ f p c < c) :=
    fun p => Canon.LinkCobordism.exists_balance (L := 2 * ε * L) (M := 2 * ε + p.2 ^ 2 + ε) hL1
      (fun a b => by
        simp only [hf]
        rw [show w (a + p.2 ^ 2) * clip p.1 + p.2 ^ 2 - ε - (w (b + p.2 ^ 2) * clip p.1 + p.2 ^ 2 - ε)
          = clip p.1 * (w (a + p.2 ^ 2) - w (b + p.2 ^ 2)) by ring, abs_mul,
          abs_of_nonneg (hclip _).1]
        refine (mul_le_mul (hclip _).2 (hL _ _) (abs_nonneg _) (by linarith)).trans_eq ?_
        rw [add_sub_add_right_eq_sub]
        ring)
      fun a => abs_le.2 ⟨by
          simp only [hf]
          linarith [mul_nonneg (hw (a + p.2 ^ 2)).1 (hclip p.1).1, sq_nonneg p.2], by
          simp only [hf]
          linarith [mul_le_of_le_one_left (hclip p.1).1 (hw (a + p.2 ^ 2)).2, (hclip p.1).2]⟩
  choose v hv using hex
  have hwc : Continuous w :=
    (LipschitzWith.of_dist_le' (K := L) fun a b => by simpa [Real.dist_eq] using hL a b).continuous
  have hfc : ∀ c, Continuous fun p : ℝ × ℝ => f p c := fun c => by
    simp only [hf, clip]
    fun_prop
  refine ⟨v, continuous_iff_continuousAt.2 fun p => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩,
    fun a ha x s => ?_, fun a s hs => ?_, fun a ha s => ?_⟩
  · filter_upwards [(hfc c).continuousAt.eventually_const_lt ((hv p c).1.1 hc)] with q hq
    exact (hv q c).1.2 hq
  · filter_upwards [(hfc c).continuousAt.eventually_lt_const ((hv p c).2.2.1 hc)] with q hq
    exact (hv q c).2.2.2 hq
  · rw [(hv (a, s) (x ^ 2)).2.1]
    simp only [hf, hclip' a ha]
    constructor <;> intro h <;> linarith
  · refine ((hv (a, s) _).2.1.2 ?_).symm
    simp only [hf]
    rw [hzero _ (by linarith)]
    linarith
  obtain ⟨h₁, -, h₃⟩ := hv (a, s) (r ^ 2 - s ^ 2)
  simp only [hf, sub_add_cancel, hzero _ (show r ^ 2 / 2 ≤ r ^ 2 by nlinarith), zero_mul,
    zero_add] at h₁ h₃
  obtain ⟨k₁, k₂, k₃⟩ := hv (a, s) 0
  simp only [hf, zero_add, hclip' a ha] at k₁ k₂ k₃
  -- the weight at the height nought
  have hmid : (w (s ^ 2) * a + s ^ 2 - ε ≤ 0 ↔ s ^ 2 ≤ ε - a) ∧
      (w (s ^ 2) * a + s ^ 2 - ε < 0 ↔ s ^ 2 < ε - a) := by
    rcases le_or_gt (s ^ 2) (r ^ 2 / 4) with h | h
    · rw [hone _ (sq_nonneg s) h, one_mul]
      constructor <;> constructor <;> intro <;> linarith
    · have := mul_nonneg (hw (s ^ 2)).1 ha.1
      exact ⟨iff_of_false (fun _ => by linarith) fun _ => by linarith [ha.1],
        iff_of_false (fun _ => by linarith) fun _ => by linarith [ha.1]⟩
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · linarith [h₃.2 (by linarith)]
  · by_contra hn
    linarith [h₁.2 (by linarith)]
  · rw [← not_lt, k₁, not_lt, hmid.1]
  · rw [k₃, hmid.2]

variable (h : IsSaddleSlab P.toSlab t ε r w θ)
include h

/-- The level over the first end. -/
theorem IsSaddleSlab.mem_first_iff {y : R3} (hy : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2) :
    y ∈ K₀.carrier ↔ y 2 = 0 ∧ w (y 0 ^ 2 + y 1 ^ 2) * θ 0 = y 0 ^ 2 - y 1 ^ 2 + ε := by
  rw [← Link.image_toPeriodOne, ← P.toSlab.slice_zero.1]
  exact h.shape 0 (left_mem_Icc.2 zero_le_one) y hy

/-- **The parameter is continuous** and takes the value `ε` at the time of the saddle. -/
theorem IsSaddleSlab.continuousOn_level : ContinuousOn θ (Icc 0 1) ∧ θ t = ε := by
  have hr := h.radius_pos
  have hε := h.eps_pos
  have hεr := h.eps_le
  set p : ℝ → R3 := fun a => !₂[√(max (a - ε) 0), √(max (ε - a) 0), 0]
  have hp : Continuous p := by fun_prop
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) (2 * ε),
      ((p a, τ) ∈ P.toSlab.carrier ↔ a = θ τ) := fun τ hτ a ha => by
    have e₀ : p a 0 ^ 2 = max (a - ε) 0 := by simp [p, Real.sq_sqrt]
    have e₁ : p a 1 ^ 2 = max (ε - a) 0 := by simp [p, Real.sq_sqrt]
    have hb : p a 0 ^ 2 + p a 1 ^ 2 ≤ ε ∧ p a 0 ^ 2 - p a 1 ^ 2 = a - ε := by
      rw [e₀, e₁]
      constructor <;> rcases le_total a ε with hle | hle <;>
        simp only [max_eq_left, max_eq_right, sub_nonneg, sub_nonpos, hle] <;>
        linarith [ha.1, ha.2]
    rw [h.shape τ hτ _ (by linarith [hb.1]),
      h.weight_one _ (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hb.1])]
    refine ⟨fun ⟨_, e⟩ => by linarith [hb.2], fun e => ⟨by simp [p], by linarith [hb.2]⟩⟩
  set K : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * ε)) ∩ (fun x => (p x.2, x.1)) ⁻¹' P.toSlab.carrier
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (P.toSlab.isCompact.isClosed.preimage ((hp.comp continuous_snd).prodMk continuous_fst))
  have hgraph : ∀ x ∈ K, x.2 = θ x.1 := fun x hx => (hmem _ hx.1.1 _ hx.1.2).1 hx.2
  have hc : ContinuousOn θ (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro Z hZ
    refine ⟨Prod.fst '' (K ∩ Prod.snd ⁻¹' Z),
      ((hK.inter_right (hZ.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
    ext τ
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hZ', hτ⟩
      have hb := (h.level_mem τ hτ).1
      exact ⟨⟨(τ, θ τ), ⟨⟨⟨hτ, hb⟩, (hmem τ hτ _ hb).2 rfl⟩, hZ'⟩, rfl⟩, hτ⟩
    · rintro ⟨⟨x, ⟨hx, hZ'⟩, rfl⟩, hτ⟩
      exact ⟨hgraph x hx ▸ hZ', hτ⟩
  refine ⟨hc, ?_⟩
  obtain ⟨ht0, ht1⟩ := h.time_mem
  have hct : Tendsto θ (𝓝 t) (𝓝 (θ t)) := (hc.continuousAt (Icc_mem_nhds ht0 ht1)).tendsto
  refine le_antisymm (le_of_tendsto (hct.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_)
    (ge_of_tendsto (hct.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_)
  · filter_upwards [Ioo_mem_nhdsLT ht0] with τ hτ
    exact ((h.level_mem τ ⟨hτ.1.le, by linarith [hτ.2]⟩).2.1 hτ.2).le
  · filter_upwards [Ioo_mem_nhdsGT ht1] with τ hτ
    exact ((h.level_mem τ ⟨by linarith [hτ.1], hτ.2.le⟩).2.2 hτ.1).le

/-- **The first link crosses the rim transversally.** -/
theorem IsSaddleSlab.transversal (i : Fin n₀) (θ₀ : ℝ)
    (hrim : K₀ i θ₀ 0 ^ 2 + K₀ i θ₀ 1 ^ 2 = r ^ 2) :
    deriv (fun s => K₀ i s 0 ^ 2 + K₀ i s 1 ^ 2) θ₀ ≠ 0 := by
  have hr := h.radius_pos
  have hε := h.eps_pos
  have hεr := h.eps_le
  intro hd
  obtain ⟨z, e₂⟩ := (h.mem_first_iff hrim.le).1 (mem_iUnion.2 ⟨i, θ₀, rfl⟩)
  rw [hrim, h.weight_zero _ (by nlinarith), zero_mul] at e₂
  set a := K₀ i θ₀ 0
  set b := K₀ i θ₀ 1
  have hb2 : b ^ 2 = (r ^ 2 + ε) / 2 := by linarith
  have ha0 : a ≠ 0 := fun e => by rw [e] at hrim e₂; nlinarith
  have hb0 : b ≠ 0 := fun e => by rw [e] at hb2; nlinarith
  -- the arc of the level that ends there
  set y : ℝ → ℝ := fun s => b * (7 / 8 + s / 8)
  set α : ℝ → R3 := fun s => !₂[(a / |a|) * √(y s ^ 2 - ε), y s, 0] with hα
  have hys : ∀ s ∈ Icc (0 : ℝ) 1, r ^ 2 / 2 ≤ 2 * y s ^ 2 - ε ∧ 2 * y s ^ 2 - ε ≤ r ^ 2 ∧
      0 ≤ y s ^ 2 - ε := fun s hs => by
    have h₁ : (49 / 64 : ℝ) ≤ (7 / 8 + s / 8) ^ 2 := by nlinarith [hs.1]
    have h₂ : (7 / 8 + s / 8) ^ 2 ≤ (1 : ℝ) := by nlinarith [hs.1, hs.2]
    have e : y s ^ 2 = (7 / 8 + s / 8) ^ 2 * b ^ 2 := by simp only [y]; ring
    rw [e, hb2]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, α s 0 ^ 2 = α s 1 ^ 2 - ε ∧ α s 1 = y s ∧ α s 2 = 0 :=
    fun s hs => by
      refine ⟨?_, by simp [hα], by simp [hα]⟩
      simp only [hα, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
      rw [mul_pow, Real.sq_sqrt (hys s hs).2.2, div_pow, sq_abs, div_self (pow_ne_zero _ ha0),
        one_mul]
  have hmemα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ K₀.carrier := fun s hs => by
    obtain ⟨g₀, g₁, g₂⟩ := hsq s hs
    obtain ⟨k₁, k₂, -⟩ := hys s hs
    rw [h.mem_first_iff (by rw [g₀, g₁]; linarith)]
    refine ⟨g₂, ?_⟩
    rw [h.weight_zero _ (by rw [g₀, g₁]; linarith), g₀, g₁]
    ring
  have hend : α 1 = K₀ i θ₀ := by
    have hy1 : y 1 = b := by simp only [y]; ring
    have hsa : √(b ^ 2 - ε) = |a| := by rw [show b ^ 2 - ε = a ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    ext k
    fin_cases k
    · simp [hα, hy1, hsa, ha0, a]
    · simp [hα, hy1, b]
    · simp [hα, z]
  have hinj : InjOn α (Icc 0 1) := fun s hs s' hs' e => by
    have := congrArg (fun v : R3 => v 1) e
    simp only [(hsq s hs).2.1, (hsq s' hs').2.1, y] at this
    linarith [mul_left_cancel₀ hb0 this]
  have hcα : ContinuousOn α (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    simp only [hα, y]
    fun_prop
  -- the parameters of the arc come arbitrarily near
  obtain ⟨u, hu, hne, hval⟩ : ∃ u : ℝ → ℝ, Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 θ₀) ∧
      (∀ᶠ s in 𝓝[<] (1 : ℝ), u s ≠ θ₀) ∧
      ∀ᶠ s in 𝓝[<] (1 : ℝ), K₀ i (u s) 0 ^ 2 - K₀ i (u s) 1 ^ 2 = -ε ∧ K₀ i (u s) 2 = 0 := by
    have hrev : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨j, u, huc, hui, hu⟩ : ∃ j u, ContinuousOn u (Icc (0 : ℝ) 1) ∧ InjOn u (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, K₀ j (u s) = α s := by
      rcases runsForward_or (L := K₀) hcα hinj hmemα with ⟨j, u, h₁, h₂, h₃⟩ | ⟨j, u, h₁, h₂, h₃⟩
      · exact ⟨j, u, h₁, h₂.injOn, h₃⟩
      · refine ⟨j, fun s => u (1 - s),
          h₁.comp (continuous_const.sub continuous_id).continuousOn fun s hs => hrev hs,
          fun s hs s' hs' e => by linarith [h₂.injOn (hrev hs) (hrev hs') e], fun s hs => ?_⟩
        rw [h₃ _ (hrev hs)]
        simp
    obtain ⟨rfl, k, hk⟩ := K₀.injective ((hu 1 (right_mem_Icc.2 zero_le_one)).trans hend)
    refine ⟨fun s => u s - k * (2 * Real.pi), ?_, ?_, ?_⟩
    · have := ((huc 1 (right_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT zero_lt_one) : ContinuousWithinAt u (Iio 1) 1).tendsto.sub_const
        (k * (2 * Real.pi))
      rwa [show u 1 - k * (2 * Real.pi) = θ₀ by linarith] at this
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs e
      have := hui (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) (by linarith)
      linarith [hs.2]
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      obtain ⟨g₀, -, g₂⟩ := hsq s (Ioo_subset_Icc_self hs)
      rw [(K₀.periodic j).sub_int_mul_eq k, hu s (Ioo_subset_Icc_self hs)]
      exact ⟨by linarith, g₂⟩
  -- so three forms of the velocity vanish
  have hd' : ∀ k : Fin 3, HasDerivAt (fun s => K₀ i s k) (deriv (K₀ i) θ₀ k) θ₀ := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ₀
      (((K₀.contDiff i).differentiable (by simp)) θ₀).hasDerivAt :)
  have hvanish : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' θ₀ →
      (∀ᶠ s in 𝓝[<] (1 : ℝ), g (u s) = g θ₀) → g' = 0 := fun {g g'} hg he => by
    have h₁ : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝[≠] θ₀) := tendsto_nhdsWithin_iff.2 ⟨hu, hne⟩
    refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.1 hg).comp h₁)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [he] with s hs
    simp [slope_def_field, hs]
  have v₂ : deriv (K₀ i) θ₀ 2 = 0 := hvanish (hd' 2) (hval.mono fun s hs => hs.2.trans z.symm)
  have v₁ := hvanish (((hd' 0).pow 2).sub ((hd' 1).pow 2))
    (hval.mono fun s hs => by simp only [Pi.sub_apply, Pi.pow_apply, hs.1]; linarith)
  have v₀ := (((hd' 0).pow 2).add ((hd' 1).pow 2)).deriv.symm.trans hd
  push_cast at v₀ v₁
  have w₀ : a * deriv (K₀ i) θ₀ 0 = 0 := by simp only [a]; linarith
  have w₁ : b * deriv (K₀ i) θ₀ 1 = 0 := by simp only [b]; linarith
  refine K₀.deriv_ne_zero i θ₀ (PiLp.ext fun k => ?_)
  fin_cases k
  · simpa [ha0] using w₀
  · simpa [hb0] using w₁
  · simpa using v₂

end FloerLinks.MorseFlat

end
