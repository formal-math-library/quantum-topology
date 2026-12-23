/-
The crude logarithmic bound of the integrals of the words of cut-off pictures.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Canon.Lemmas.Kontsevich.Invariance.FormBound
import Canon.Lemmas.Kontsevich.Invariance.FamilyBasic
import Canon.Lemmas.Kontsevich.Invariance.Variation

/-!
# The integrals of the words of cut-off pictures grow like powers of a logarithm

The pictures of a family of Morse knots are cut off at the distance `η` from their critical
levels.  The form of a pair of edges is bounded by the inverse square roots of the distances of
the height to the ends of the two edges, plus the inverse distance to a critical point that the
two edges share.  On the cut-off picture these distances are at least `η`, so the integral of
the norm of the form over the common heights of the pair is at most `C (1 + |log η|)`, and the
integral of a word of `m` pairs is at most the `m`-th power of this bound.  The same holds for
the cut-off pictures clipped above or below any level.

## Main results

* `integral_inv_sqrt_abs_sub_le`: the integral of `|t - c| ^ (-1/2) + |t - c| ^ (-1)` over an
  interval at distance at least `η` from `c`.
* `Picture.integral_norm_form_le`: the integral of the norm of the form of a pair of edges.
* `Picture.norm_wordIntegral_le_pow`: the integral of a word of a picture whose edges are
  shortened by at least `η` at both ends.
* `PictureFamily.IsMorseLikeOn.exists_log_bound`: the bound along a family of pictures of Morse
  knots, uniform over a compact interval of times.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Integrals of one variable -/

/-- The function `s ↦ s ^ (-1/2) + s ^ (-1)` is continuous on an interval of positive numbers. -/
theorem continuousOn_inv_sqrt_add_inv {η D : ℝ} (hη : 0 < η) (hηD : η ≤ D) :
    ContinuousOn (fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹) (uIcc η D) := by
  have hpos : ∀ s ∈ uIcc η D, 0 < s := fun s hs => by
    rw [uIcc_of_le hηD] at hs
    exact hη.trans_le hs.1
  exact (Real.continuous_sqrt.continuousOn.inv₀ fun s hs =>
    (Real.sqrt_pos.mpr (hpos s hs)).ne').add (continuousOn_id.inv₀ fun s hs => (hpos s hs).ne')

/-- The integral of `s ^ (-1/2) + s ^ (-1)` from `η` to `D` is at most
`2 √D + |log D| + |log η|`. -/
theorem integral_inv_sqrt_add_inv_le {η D : ℝ} (hη : 0 < η) (hηD : η ≤ D) :
    ∫ s in η..D, ((Real.sqrt s)⁻¹ + s⁻¹) ≤
      2 * Real.sqrt D + (|Real.log D| + |Real.log η|) := by
  have hderiv : ∀ s ∈ uIcc η D,
      HasDerivAt (fun s => 2 * Real.sqrt s + Real.log s) ((Real.sqrt s)⁻¹ + s⁻¹) s := by
    intro s hs
    rw [uIcc_of_le hηD] at hs
    have h0 : 0 < s := hη.trans_le hs.1
    have h1 : HasDerivAt (fun s => 2 * Real.sqrt s) (Real.sqrt s)⁻¹ s := by
      have h := (Real.hasDerivAt_sqrt h0.ne').const_mul 2
      have he : 2 * (1 / (2 * Real.sqrt s)) = (Real.sqrt s)⁻¹ := by
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      rwa [he] at h
    exact h1.add (Real.hasDerivAt_log h0.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_inv_sqrt_add_inv hη hηD).intervalIntegrable]
  have h1 := Real.sqrt_nonneg η
  have h2 := le_abs_self (Real.log D)
  have h3 := neg_abs_le (Real.log η)
  linarith

/-- The function `t ↦ |t - c| ^ (-1/2) + |t - c| ^ (-1)` is integrable over an interval at
distance at least `η` from `c`. -/
theorem intervalIntegrable_inv_sqrt_abs_sub {η α β c : ℝ} (hη : 0 < η) (hαβ : α ≤ β)
    (hc : c + η ≤ α ∨ β + η ≤ c) :
    IntervalIntegrable (fun t => (Real.sqrt |t - c|)⁻¹ + |t - c|⁻¹) volume α β := by
  have hpos : ∀ t ∈ uIcc α β, 0 < |t - c| := by
    intro t ht
    rw [uIcc_of_le hαβ] at ht
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    rcases hc with h | h
    · exact (by linarith [ht.1] : c < t).ne'
    · exact (by linarith [ht.2] : t < c).ne
  have habs : Continuous fun t : ℝ => |t - c| := (continuous_id.sub continuous_const).abs
  exact (((Real.continuous_sqrt.comp habs).continuousOn.inv₀ fun t ht =>
    (Real.sqrt_pos.mpr (hpos t ht)).ne').add
      (habs.continuousOn.inv₀ fun t ht => (hpos t ht).ne')).intervalIntegrable

/-- The integral of `|t - c| ^ (-1/2) + |t - c| ^ (-1)` over an interval whose points are at
distance at least `η` and at most `D` from `c` is at most `2 √D + |log D| + |log η|`. -/
theorem integral_inv_sqrt_abs_sub_le {η D α β c : ℝ} (hη : 0 < η) (hαβ : α ≤ β)
    (hc : (c + η ≤ α ∧ β - c ≤ D) ∨ (β + η ≤ c ∧ c - α ≤ D)) :
    ∫ t in α..β, ((Real.sqrt |t - c|)⁻¹ + |t - c|⁻¹) ≤
      2 * Real.sqrt D + (|Real.log D| + |Real.log η|) := by
  have hηD : η ≤ D := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  refine le_trans ?_ (integral_inv_sqrt_add_inv_le hη hηD)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc η D)] fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs =>
      add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)) (inv_nonneg.mpr (hη.le.trans hs.1.le)))
  have hint : IntervalIntegrable (fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹) volume η D :=
    (continuousOn_inv_sqrt_add_inv hη hηD).intervalIntegrable
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hcongr : ∫ t in α..β, ((Real.sqrt |t - c|)⁻¹ + |t - c|⁻¹) =
        ∫ t in α..β, (fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹) (t - c) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hαβ] at ht
        simp only [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - c)]
    rw [hcongr]
    exact (intervalIntegral.integral_comp_sub_right
      (fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹) c).trans_le
        (intervalIntegral.integral_mono_interval (by linarith) (by linarith) h2 hnn hint)
  · have hcongr : ∫ t in α..β, ((Real.sqrt |t - c|)⁻¹ + |t - c|⁻¹) =
        ∫ t in α..β, (fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹) (c - t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hαβ] at ht
        simp only [abs_sub_comm t c, abs_of_nonneg (by linarith [ht.2] : 0 ≤ c - t)]
    rw [hcongr]
    exact (intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => (Real.sqrt s)⁻¹ + s⁻¹) c).trans_le
        (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          hnn hint)

/-! ### The form of a pair of edges -/

/-- A bound of the form of a pair of edges by the weights of the two edges and the inverse
distances to shared critical points gives a bound by the inverse square roots and the inverses
of the distances to the four ends of the two edges. -/
theorem Picture.norm_form_le_of_form_bound (M : Picture) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    {e f : Fin M.c} (hef : e ≠ f) {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t) :
    ‖M.form (e, f) t‖ ≤ C *
      (((Real.sqrt |t - M.lo e|)⁻¹ + |t - M.lo e|⁻¹) +
        ((Real.sqrt |t - M.hi e|)⁻¹ + |t - M.hi e|⁻¹) +
        ((Real.sqrt |t - M.lo f|)⁻¹ + |t - M.lo f|⁻¹) +
        ((Real.sqrt |t - M.hi f|)⁻¹ + |t - M.hi f|⁻¹)) := by
  have hw : ∀ g : Fin M.c, M.Alive g t →
      M.edgeWeight g t = (Real.sqrt |t - M.lo g|)⁻¹ + (Real.sqrt |t - M.hi g|)⁻¹ := by
    intro g hg
    unfold Picture.edgeWeight
    rw [abs_of_pos (sub_pos.mpr hg.1), abs_sub_comm t (M.hi g), abs_of_pos (sub_pos.mpr hg.2)]
  have htip : ∀ (g : Fin M.c) (p : Prop) [Decidable p],
      (if p then C / |t - M.tipLevel g| else 0) ≤ C * (|t - M.lo g|⁻¹ + |t - M.hi g|⁻¹) := by
    intro g p _
    have h1 : 0 ≤ C * |t - M.lo g|⁻¹ := mul_nonneg hC (inv_nonneg.mpr (abs_nonneg _))
    have h2 : 0 ≤ C * |t - M.hi g|⁻¹ := mul_nonneg hC (inv_nonneg.mpr (abs_nonneg _))
    split_ifs with hp
    · unfold Picture.tipLevel
      split_ifs
      · rw [div_eq_mul_inv, mul_add]
        linarith
      · rw [div_eq_mul_inv, mul_add]
        linarith
    · rw [mul_add]
      linarith
  have hb := hB e f t hef he hf
  rw [hw e he, hw f hf] at hb
  have h1 := htip e (f = finRotate M.c e)
  have h2 := htip f (e = finRotate M.c f)
  refine (hb.trans (add_le_add (add_le_add le_rfl h1) h2)).trans_eq ?_
  ring

/-- **The integral of the form of a pair of edges.** On an interval of heights at distance at
least `η` from the ends of the two edges of a pair, the form of the pair is integrable and the
integral of its norm is at most `4 C (2 √D + |log D| + |log η|)`, when the forms are continuous
and bounded by the weights of the edges and the inverse distances to shared critical points,
and the edges have heights in intervals of length at most `D`. -/
theorem Picture.integral_norm_form_le (M : Picture) {C D η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hD : ∀ e, M.hi e - M.lo e ≤ D)
    (hcont : ∀ e f, e ≠ f → ContinuousOn (M.form (e, f)) {t | M.Alive e t ∧ M.Alive f t})
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (q : Fin M.c × Fin M.c) {α β : ℝ} (h1 : M.lo q.1 + η ≤ α) (h2 : M.lo q.2 + η ≤ α)
    (h3 : β ≤ M.hi q.1 - η) (h4 : β ≤ M.hi q.2 - η) :
    IntegrableOn (M.form q) (Ioo α β) ∧ ∫ t in Ioo α β, ‖M.form q t‖ ≤
      C * (4 * (2 * Real.sqrt D + (|Real.log D| + |Real.log η|))) := by
  have hK : 0 ≤ C * (4 * (2 * Real.sqrt D + (|Real.log D| + |Real.log η|))) := by positivity
  by_cases hαβ : α < β
  swap
  · rw [Ioo_eq_empty hαβ]
    exact ⟨integrableOn_empty, by rw [setIntegral_empty]; exact hK⟩
  by_cases hq : q.1 = q.2
  · have h0 : M.form q = fun _ => 0 := by
      funext t
      simp [Picture.form, hq]
    rw [h0]
    exact ⟨integrableOn_zero, by simpa using hK⟩
  have halive : ∀ t ∈ Icc α β, M.Alive q.1 t ∧ M.Alive q.2 t := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hcf : ContinuousOn (M.form q) (Icc α β) := (hcont q.1 q.2 hq).mono halive
  refine ⟨(hcf.integrableOn_Icc).mono_set Ioo_subset_Icc_self, ?_⟩
  have hD1 := hD q.1
  have hD2 := hD q.2
  -- the four ends of the two edges
  have hp : ∀ c : ℝ, (c + η ≤ α ∧ β - c ≤ D) ∨ (β + η ≤ c ∧ c - α ≤ D) →
      IntervalIntegrable (fun t => (Real.sqrt |t - c|)⁻¹ + |t - c|⁻¹) volume α β ∧
      ∫ t in α..β, ((Real.sqrt |t - c|)⁻¹ + |t - c|⁻¹) ≤
        2 * Real.sqrt D + (|Real.log D| + |Real.log η|) := fun c hc =>
    ⟨intervalIntegrable_inv_sqrt_abs_sub hη hαβ.le (hc.imp (fun h => h.1) fun h => h.1),
      integral_inv_sqrt_abs_sub_le hη hαβ.le hc⟩
  obtain ⟨i1, b1⟩ := hp (M.lo q.1) (Or.inl ⟨h1, by linarith⟩)
  obtain ⟨i2, b2⟩ := hp (M.hi q.1) (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨i3, b3⟩ := hp (M.lo q.2) (Or.inl ⟨h2, by linarith⟩)
  obtain ⟨i4, b4⟩ := hp (M.hi q.2) (Or.inr ⟨by linarith, by linarith⟩)
  have hle : ∀ t ∈ Icc α β, ‖M.form q t‖ ≤ C *
      (((Real.sqrt |t - M.lo q.1|)⁻¹ + |t - M.lo q.1|⁻¹) +
        ((Real.sqrt |t - M.hi q.1|)⁻¹ + |t - M.hi q.1|⁻¹) +
        ((Real.sqrt |t - M.lo q.2|)⁻¹ + |t - M.lo q.2|⁻¹) +
        ((Real.sqrt |t - M.hi q.2|)⁻¹ + |t - M.hi q.2|⁻¹)) := fun t ht =>
    M.norm_form_le_of_form_bound hC hB hq (halive t ht).1 (halive t ht).2
  have hnorm : IntervalIntegrable (fun t => ‖M.form q t‖) volume α β :=
    (hcf.norm.mono (by rw [uIcc_of_le hαβ.le])).intervalIntegrable
  have hsum : IntervalIntegrable (fun t => C *
      (((Real.sqrt |t - M.lo q.1|)⁻¹ + |t - M.lo q.1|⁻¹) +
        ((Real.sqrt |t - M.hi q.1|)⁻¹ + |t - M.hi q.1|⁻¹) +
        ((Real.sqrt |t - M.lo q.2|)⁻¹ + |t - M.lo q.2|⁻¹) +
        ((Real.sqrt |t - M.hi q.2|)⁻¹ + |t - M.hi q.2|⁻¹))) volume α β :=
    (((i1.add i2).add i3).add i4).const_mul C
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le]
  refine (intervalIntegral.integral_mono_on hαβ.le hnorm hsum hle).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith

/-! ### The integral of a word -/

/-- **The integral of a word of a shortened picture.** If every edge of a picture is shortened
by at least `η` at both ends, the integral of a word of `m` pairs of edges is at most the
`m`-th power of `4 C (2 √D + |log D| + |log η|)`. -/
theorem Picture.norm_wordIntegral_le_pow (M : Picture) {C D η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hD : ∀ e, M.hi e - M.lo e ≤ D)
    (hcont : ∀ e f, e ≠ f → ContinuousOn (M.form (e, f)) {t | M.Alive e t ∧ M.Alive f t})
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (lo' hi' : Fin M.c → ℝ) (hlo : ∀ e, M.lo e + η ≤ lo' e) (hhi : ∀ e, hi' e ≤ M.hi e - η)
    {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) :
    ‖({ M with lo := lo', hi := hi' } : Picture).wordIntegral w‖ ≤
      (C * (4 * (2 * Real.sqrt D + (|Real.log D| + |Real.log η|)))) ^ m := by
  have hset : ∀ q : Fin M.c × Fin M.c,
      {t | ({ M with lo := lo', hi := hi' } : Picture).Alive q.1 t ∧
        ({ M with lo := lo', hi := hi' } : Picture).Alive q.2 t} =
      Ioo (max (lo' q.1) (lo' q.2)) (min (hi' q.1) (hi' q.2)) := by
    intro q
    ext t
    constructor
    · rintro ⟨⟨a1, a2⟩, b1, b2⟩
      exact ⟨max_lt a1 b1, lt_min a2 b2⟩
    · rintro ⟨g1, g2⟩
      exact ⟨⟨(le_max_left _ _).trans_lt g1, g2.trans_le (min_le_left _ _)⟩,
        (le_max_right _ _).trans_lt g1, g2.trans_le (min_le_right _ _)⟩
  have hletter := fun q : Fin M.c × Fin M.c =>
    M.integral_norm_form_le hC hη hD hcont hB q (α := max (lo' q.1) (lo' q.2))
      (β := min (hi' q.1) (hi' q.2)) (le_max_of_le_left (hlo q.1)) (le_max_of_le_right (hlo q.2))
      (min_le_of_left_le (hhi q.1)) (min_le_of_right_le (hhi q.2))
  refine (Picture.norm_wordIntegral_le ({ M with lo := lo', hi := hi' } : Picture) w
    fun j => ?_).trans ?_
  · rw [hset]
    exact (hletter (w j)).1
  · refine (Finset.prod_le_prod
      (g := fun _ => C * (4 * (2 * Real.sqrt D + (|Real.log D| + |Real.log η|))))
      (fun j _ => integral_nonneg fun t => norm_nonneg _) fun j _ => ?_).trans_eq ?_
    · rw [hset]
      exact (hletter (w j)).2
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### The bound along a family -/

/-- **The crude logarithmic bound.** Along a family of pictures of Morse knots over a compact
interval of times, the integrals of the words of `m` pairs of edges of the cut-off pictures,
also clipped above or below any level, are at most `(C (1 + |log η|)) ^ m`, where `η` is the
size of the cut. -/
theorem PictureFamily.IsMorseLikeOn.exists_log_bound {F : PictureFamily} {Λ : Set ℝ}
    (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hΛab : Icc a b ⊆ Λ) :
    ∃ C η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ ∀ u ∈ Icc a b, ∀ η ∈ Ioo 0 η₀,
      ∀ (m : ℕ) (w : Fin m → Fin F.c × Fin F.c) (x : ℝ),
        ‖((F.trunc η).pic u).wordIntegral w‖ ≤ (C * (1 + |Real.log η|)) ^ m ∧
        ‖(((F.trunc η).pic u).clipBelow x).wordIntegral w‖ ≤ (C * (1 + |Real.log η|)) ^ m ∧
        ‖(((F.trunc η).pic u).clipAbove x).wordIntegral w‖ ≤ (C * (1 + |Real.log η|)) ^ m := by
  obtain ⟨C₁, hC₁, hB⟩ := h.exists_form_bound hΛ hΛab
  -- the lengths of the intervals of heights are bounded
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ u ∈ Icc a b, ∀ e, F.hi e u - F.lo e u ≤ D := by
    have hb : ∀ e : Fin F.c, ∃ Ce : ℝ, ∀ u ∈ Icc a b, ‖F.hi e u - F.lo e u‖ ≤ Ce := fun e =>
      isCompact_Icc.exists_bound_of_continuousOn
        (((h.smooth_hi e).continuousOn.sub (h.smooth_lo e).continuousOn).mono hΛab)
    choose Cb hCb using hb
    refine ⟨1 + ∑ e, |Cb e|, by positivity, fun u hu e => ?_⟩
    calc F.hi e u - F.lo e u ≤ ‖F.hi e u - F.lo e u‖ := Real.le_norm_self _
      _ ≤ Cb e := hCb e u hu
      _ ≤ |Cb e| := le_abs_self _
      _ ≤ ∑ e, |Cb e| := Finset.single_le_sum (fun i _ => abs_nonneg (Cb i)) (Finset.mem_univ e)
      _ ≤ 1 + ∑ e, |Cb e| := by linarith
  refine ⟨C₁ * (4 * (2 * Real.sqrt D + (|Real.log D| + 1))), 1, by positivity, one_pos,
    fun u hu η hη m w x => ?_⟩
  have hML := h.pic hΛ (hΛab hu)
  have hK : C₁ * (4 * (2 * Real.sqrt D + (|Real.log D| + |Real.log η|))) ≤
      C₁ * (4 * (2 * Real.sqrt D + (|Real.log D| + 1))) * (1 + |Real.log η|) := by
    have h1 := abs_nonneg (Real.log η)
    have h2 := abs_nonneg (Real.log D)
    have h3 := Real.sqrt_nonneg D
    have h4 : 0 ≤ (2 * Real.sqrt D + |Real.log D|) * |Real.log η| := by positivity
    have h5 : C₁ * (4 * (2 * Real.sqrt D + (|Real.log D| + 1))) * (1 + |Real.log η|) -
        C₁ * (4 * (2 * Real.sqrt D + (|Real.log D| + |Real.log η|))) =
        C₁ * (4 * ((2 * Real.sqrt D + |Real.log D|) * |Real.log η| + 1)) := by ring
    have h6 : 0 ≤ C₁ * (4 * ((2 * Real.sqrt D + |Real.log D|) * |Real.log η| + 1)) := by
      positivity
    linarith
  have key : ∀ lo' hi' : Fin F.c → ℝ, (∀ e, F.lo e u + η ≤ lo' e) →
      (∀ e, hi' e ≤ F.hi e u - η) →
      ‖({ F.pic u with lo := lo', hi := hi' } : Picture).wordIntegral w‖ ≤
        (C₁ * (4 * (2 * Real.sqrt D + (|Real.log D| + 1))) * (1 + |Real.log η|)) ^ m :=
    fun lo' hi' hlo hhi =>
      ((F.pic u).norm_wordIntegral_le_pow hC₁.le hη.1 (hD u hu)
        (fun e f hef => hML.continuousOn_form hef) (hB u hu) lo' hi' hlo hhi w).trans
        (pow_le_pow_left₀ (by positivity) hK m)
  exact ⟨key (fun e => F.lo e u + η) (fun e => F.hi e u - η) (fun e => le_rfl) fun e => le_rfl,
    key (fun e => max (F.lo e u + η) x) (fun e => F.hi e u - η) (fun e => le_max_left _ _)
      fun e => le_rfl,
    key (fun e => F.lo e u + η) (fun e => min (F.hi e u - η) x) (fun e => le_rfl)
      fun e => min_le_left _ _⟩

end Invariance

end Kontsevich

end
