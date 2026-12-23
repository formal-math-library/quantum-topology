/-
A disc in the coordinate in which its first puncture is at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord

/-!
# Turned discs

The map `z ↦ x 0 - z⁻¹` of the half plane carries infinity to the first puncture of a disc and zero
to infinity.  In this coordinate what was at infinity is the last puncture, and the first class of
the disc comes last.

## Main results

* `KnotContact.LinkCoordinates.IsFramedDisc.turn`: the disc.
* `KnotContact.LinkCoordinates.HasClasses.turn`: its classes.
-/

open Set Function Filter Topology Metric Quaternion
open scoped Quaternion Real

noncomputable section

namespace KnotContact

section Argument

variable {α : Type*} {l : Filter α} {w w' : α → ℂ}

/-- Points of the half plane whose quotient tends to one have the same arguments in the limit. -/
theorem tendsto_arg_sub_arg (hw : ∀ᶠ a in l, w a ∈ upperHalf ∧ w a ≠ 0)
    (hw' : ∀ᶠ a in l, w' a ∈ upperHalf) (h : Tendsto (fun a => w' a / w a) l (𝓝 1)) :
    Tendsto (fun a => (w' a).arg - (w a).arg) l (𝓝 0) := by
  have h1 : Tendsto (fun a => (w' a / w a).arg) l (𝓝 0) := by
    have := (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp h
    rwa [Complex.arg_one] at this
  refine h1.congr' ?_
  filter_upwards [hw, hw', h.eventually_ne one_ne_zero, h1.abs.eventually_lt_const
    (by simpa using Real.pi_pos : |(0 : ℝ)| < π)] with a ⟨ha, ha0⟩ ha' hne hlt
  have hne' : w' a ≠ 0 := fun h => hne (by rw [h, zero_div])
  have h2 := Complex.arg_div_coe_angle hne' ha0
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h2
  obtain ⟨k, hk⟩ := h2
  have h3 : ∀ {z : ℂ}, z ∈ upperHalf → 0 ≤ z.arg ∧ z.arg ≤ π := fun hz =>
    ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi _⟩
  obtain ⟨h4, h5⟩ := h3 ha
  obtain ⟨h6, h7⟩ := h3 ha'
  rw [abs_lt] at hlt
  have hk1 : (k : ℝ) < 1 := by
    by_contra! hk1
    nlinarith [Real.pi_pos]
  have hk2 : (-1 : ℝ) < k := by
    by_contra! hk2
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h8 : k < 1 := by exact_mod_cast hk1
    have h9 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- The argument of `-z⁻¹`. -/
theorem arg_neg_inv {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) : (-z⁻¹).arg = π - z.arg := by
  rcases (show 0 ≤ z.im from hz).eq_or_lt with h | h
  · have hz' : z = (z.re : ℂ) := Complex.ext rfl h.symm
    rw [hz', ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    have h2 : z.re ≠ 0 := fun h1 => h0 (by rw [hz', h1, Complex.ofReal_zero])
    rcases lt_or_gt_of_ne h2 with h1 | h1
    · rw [Complex.arg_ofReal_of_neg h1, sub_self,
        Complex.arg_ofReal_of_nonneg (neg_nonneg.2 (inv_nonpos.2 h1.le))]
    · rw [Complex.arg_ofReal_of_nonneg h1.le, sub_zero,
        Complex.arg_ofReal_of_neg (neg_neg_of_pos (inv_pos.2 h1))]
  · have h1 : (z⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (Complex.normSq_pos.2 h0)
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_inv, if_neg, neg_add_eq_sub]
    exact fun h2 => h.ne' (Complex.arg_eq_pi_iff.1 h2).2

end Argument

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {u : ℂ → Phase} {k : ℕ}
  {x : Fin (k + 1) → ℝ} {e : Fin (k + 1) → S.FramedChord} {c : S.FramedChord}

/-- A framed chord at the arguments of points whose quotient tends to one. -/
theorem FramedChord.tendsto_dist_curve_arg (e : S.FramedChord) {α : Type*} {l : Filter α}
    {U : α → Phase} {w w' : α → ℂ} (hw : ∀ᶠ a in l, w a ∈ upperHalf ∧ w a ≠ 0)
    (hw' : ∀ᶠ a in l, w' a ∈ upperHalf) (h : Tendsto (fun a => w' a / w a) l (𝓝 1))
    (hU : Tendsto (fun a => dist (U a) (e.curve (w' a).arg)) l (𝓝 0)) :
    Tendsto (fun a => dist (U a) (e.curve (w a).arg)) l (𝓝 0) := by
  have h0 : ∀ {z : ℂ}, z ∈ upperHalf → z.arg ∈ Icc 0 π := fun hz =>
    ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi _⟩
  have h1 : Tendsto (fun a => dist (e.curve (w' a).arg) (e.curve (w a).arg)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous e.continuousOn) ε hε
    filter_upwards [hw, hw', Metric.tendsto_nhds.1 (tendsto_arg_sub_arg hw hw' h) δ hδ]
      with a ha ha' hd
    rw [Real.dist_eq, sub_zero] at hd ⊢
    rw [abs_of_nonneg dist_nonneg]
    exact hu _ (h0 ha') _ (h0 ha.1) (by rwa [Real.dist_eq])
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => dist_triangle _ (e.curve (w' a).arg) _) ?_
  simpa using hU.add h1

/-- The new coordinate keeps the half plane. -/
theorem sub_inv_mem_upperHalf (a : ℝ) {z : ℂ} (hz : z ∈ upperHalf) : a - z⁻¹ ∈ upperHalf := by
  show 0 ≤ (a - z⁻¹ : ℂ).im
  rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
  exact div_nonneg hz (Complex.normSq_nonneg z)

/-- The punctures of the turned disc. -/
abbrev turnedPoint (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun i => (x 0 - x i.succ)⁻¹) 0

/-- The new coordinate carries the new punctures to the old ones. -/
theorem sub_inv_ne {z : ℂ} (hz : ∀ i, z ≠ turnedPoint x i) : z ≠ 0 ∧ ∀ i, x 0 - z⁻¹ ≠ x i := by
  have h0 : z ≠ 0 := by simpa using hz (Fin.last k)
  refine ⟨h0, fun i hi => ?_⟩
  induction i using Fin.cases with
  | zero => exact inv_ne_zero h0 (sub_eq_self.1 hi)
  | succ i =>
    have h1 := hz i.castSucc
    rw [turnedPoint, Fin.snoc_castSucc] at h1
    refine h1 ?_
    rw [← inv_inv z, ← sub_eq_of_eq_add (sub_eq_iff_eq_add'.1 hi)]
    push_cast
    rfl

/-- Far away points of the half plane are not zero. -/
theorem eventually_top : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ z ≠ 0 := by
  have h2 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
    (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  filter_upwards [h2.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)]
    with z hz hz' using ⟨hz', hz⟩

/-- Infinity goes to the first puncture. -/
theorem tendsto_sub_inv_cocompact (a : ℝ) :
    Tendsto (fun z : ℂ => a - z⁻¹) (cocompact ℂ) (𝓝 a) := by
  rw [← cobounded_eq_cocompact]
  simpa using (tendsto_const_nhds (x := (a : ℂ))).sub (tendsto_inv₀_cobounded (α := ℂ))

/-- In the half plane infinity goes to the first puncture. -/
theorem tendsto_sub_inv_top (a : ℝ) : Tendsto (fun z : ℂ => a - z⁻¹) (cocompact ℂ ⊓ 𝓟 upperHalf)
    (𝓝[upperHalf \ {(a : ℂ)}] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_sub_inv_cocompact a).mono_left inf_le_left, ?_⟩
  filter_upwards [eventually_top] with z hz
  exact ⟨sub_inv_mem_upperHalf a hz.1, fun h => inv_ne_zero hz.2 (sub_eq_self.1 h)⟩

/-- Zero goes to infinity. -/
theorem tendsto_sub_inv_nhdsNE (a : ℝ) :
    Tendsto (fun z : ℂ => a - z⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
  rw [← cobounded_eq_cocompact]
  exact (tendsto_const_sub_cobounded (a : ℂ)).comp tendsto_inv₀_nhdsNE_zero

/-- In the half plane zero goes to infinity. -/
theorem tendsto_sub_inv_zero (a : ℝ) : Tendsto (fun z : ℂ => a - z⁻¹) (𝓝[upperHalf \ {0}] 0)
    (cocompact ℂ ⊓ 𝓟 upperHalf) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · exact (tendsto_sub_inv_nhdsNE a).mono_left (nhdsWithin_mono _ fun z hz => hz.2)
  · filter_upwards [self_mem_nhdsWithin] with z hz using sub_inv_mem_upperHalf a hz.1

/-- The other punctures go to old ones. -/
theorem tendsto_sub_inv_nhds {a b : ℝ} (h : b ≠ a) :
    Tendsto (fun z : ℂ => a - z⁻¹) (𝓝 ((a - b)⁻¹ : ℝ)) (𝓝 b) := by
  have h0 : (((a - b)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (sub_ne_zero.2 h.symm))
  have h1 := (tendsto_const_nhds (x := (a : ℂ))).sub (tendsto_inv₀ h0)
  rwa [Complex.ofReal_inv, inv_inv, Complex.ofReal_sub, sub_sub_cancel, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv] at h1

/-- In the half plane the other punctures go to old ones. -/
theorem tendsto_sub_inv_point {a b : ℝ} (h : b ≠ a) : Tendsto (fun z : ℂ => a - z⁻¹)
    (𝓝[upperHalf \ {(((a - b)⁻¹ : ℝ) : ℂ)}] ((a - b)⁻¹ : ℝ)) (𝓝[upperHalf \ {(b : ℂ)}] b) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_sub_inv_nhds h).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine ⟨sub_inv_mem_upperHalf a hz.1, fun hb => hz.2 ?_⟩
  rw [mem_singleton_iff] at hb ⊢
  rw [← inv_inv z, ← sub_eq_of_eq_add (sub_eq_iff_eq_add'.1 hb)]
  push_cast
  rfl

/-- **A disc in the coordinate in which its first puncture is at infinity**; what was at infinity is
now the last puncture, at zero. -/
theorem IsFramedDisc.turn (h : S.IsFramedDisc u x e c) (hx : ∀ i : Fin k, x i.succ ≠ x 0) :
    S.IsFramedDisc (fun z => u (x 0 - z⁻¹)) (Fin.snoc (fun i => (x 0 - x i.succ)⁻¹) 0)
      (Fin.snoc (fun i => e i.succ) c.reverse) (e 0).reverse where
  continuousOn := by
    refine h.continuousOn.comp (continuousOn_const.sub (continuousOn_inv₀.mono fun z hz =>
      (sub_inv_ne hz.2).1)) fun z hz => ⟨sub_inv_mem_upperHalf _ hz.1, (sub_inv_ne hz.2).2⟩
  fibre_ne_zero z hz hz' := h.fibre_ne_zero _ (sub_inv_mem_upperHalf _ hz) (sub_inv_ne hz').2
  boundary t ht := by
    have h1 := (sub_inv_ne (x := x) (z := t) fun i hi => ht i (Complex.ofReal_injective hi)).2
    have h2 : (x 0 : ℂ) - (t : ℂ)⁻¹ = ((x 0 - t⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h2] at h1 ⊢
    exact h.boundary _ fun i hi => h1 i (congrArg _ hi)
  tendsto_top := by
    refine ((h.tendsto 0).comp (tendsto_sub_inv_top (x 0))).congr' ?_
    filter_upwards [eventually_top] with z ⟨hz, hz0⟩
    rw [comp_apply, sub_sub_cancel_left, arg_neg_inv hz hz0]
    rfl
  tendsto i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      have hev : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {0}] 0, z ∈ upperHalf ∧ z ≠ 0 := self_mem_nhdsWithin
      have h1 := c.tendsto_dist_curve_arg (w := fun z : ℂ => -z⁻¹) (w' := fun z : ℂ => x 0 - z⁻¹)
        (hev.mono fun z hz => ⟨by simpa using sub_inv_mem_upperHalf 0 hz.1,
          neg_ne_zero.2 (inv_ne_zero hz.2)⟩)
        (hev.mono fun z hz => sub_inv_mem_upperHalf _ hz.1) ?_
        (h.tendsto_top.comp (tendsto_sub_inv_zero (x 0)))
      · refine (Tendsto.congr' ?_ h1)
        filter_upwards [hev] with z hz
        rw [Complex.ofReal_zero, sub_zero, arg_neg_inv hz.1 hz.2]
        rfl
      · have h2 : Tendsto (fun z : ℂ => 1 - x 0 * z) (𝓝[upperHalf \ {0}] 0) (𝓝 1) := by
          have h3 : Continuous fun z : ℂ => 1 - x 0 * z := by fun_prop
          simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
        refine h2.congr' ?_
        filter_upwards [hev] with z hz
        have := hz.2
        field_simp
        ring
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hy : 0 < (x 0 - x i.succ)⁻¹ ^ 2 := by
        have := sub_ne_zero.2 (hx i).symm
        positivity
      set y := (x 0 - x i.succ)⁻¹ with hy'
      have hev : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(y : ℂ)}] y, z ∈ upperHalf ∧ z ≠ y :=
        self_mem_nhdsWithin
      refine (e i.succ).tendsto_dist_curve_arg (w := fun z : ℂ => z - y)
        (w' := fun z : ℂ => (y ^ 2 : ℝ) * (x 0 - z⁻¹ - x i.succ))
        (hev.mono fun z hz => ⟨?_, sub_ne_zero.2 hz.2⟩) (hev.mono fun z hz => ?_) ?_
        (((h.tendsto i.succ).comp (tendsto_sub_inv_point (hx i))).congr fun z => ?_)
      · simpa [upperHalf] using hz.1
      · show 0 ≤ (((y ^ 2 : ℝ) : ℂ) * (x 0 - z⁻¹ - x i.succ)).im
        rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact mul_nonneg hy.le (sub_inv_mem_upperHalf _ hz.1)
      · have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simp [h] at hy
        have h2 : Tendsto (fun z : ℂ => y / z) (𝓝[upperHalf \ {(y : ℂ)}] y) (𝓝 1) := by
          rw [← div_self hy0]
          exact (tendsto_const_nhds.div tendsto_id hy0).mono_left nhdsWithin_le_nhds
        refine h2.congr' ?_
        have h3 : (x 0 : ℂ) - x i.succ = (y : ℂ)⁻¹ := by
          rw [hy']
          push_cast
          rw [inv_inv]
        filter_upwards [hev, nhdsWithin_le_nhds (continuousAt_id.eventually_ne hy0)] with z hz hz0
        have hz1 : z ≠ 0 := hz0
        have hz2 := sub_ne_zero.2 hz.2
        rw [sub_right_comm, h3]
        push_cast
        field_simp
      · rw [Complex.arg_real_mul _ hy]
        rfl

/-- The new coordinate on the real line, far to the left. -/
theorem tendsto_sub_inv_atBot (a : ℝ) : Tendsto (fun t : ℝ => a - t⁻¹) atBot (𝓝[>] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := a)).sub tendsto_inv_atBot_zero
  · filter_upwards [eventually_lt_atBot 0] with t ht
    exact lt_sub_iff_add_lt.2 (add_lt_of_neg_right a (inv_lt_zero.2 ht))

/-- The new coordinate on the real line, far to the right. -/
theorem tendsto_sub_inv_atTop (a : ℝ) : Tendsto (fun t : ℝ => a - t⁻¹) atTop (𝓝[<] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := a)).sub tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact sub_lt_self a (inv_pos.2 ht)

/-- The new coordinate to the left of zero. -/
theorem tendsto_sub_inv_left (a : ℝ) : Tendsto (fun t : ℝ => a - t⁻¹) (𝓝[<] 0) atTop :=
  tendsto_atTop_add_const_left _ a (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero)

/-- The new coordinate to the right of zero. -/
theorem tendsto_sub_inv_right (a : ℝ) : Tendsto (fun t : ℝ => a - t⁻¹) (𝓝[>] 0) atBot :=
  tendsto_atBot_add_const_left _ a (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)

/-- The new coordinate on the two sides of another puncture. -/
theorem tendsto_sub_inv_sides {a b : ℝ} (h : b ≠ a) :
    Tendsto (fun t : ℝ => a - t⁻¹) (𝓝[<] (a - b)⁻¹) (𝓝[<] b) ∧
      Tendsto (fun t : ℝ => a - t⁻¹) (𝓝[>] (a - b)⁻¹) (𝓝[>] b) := by
  have h0 : (a - b)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 h.symm)
  have h1 : a - (a - b)⁻¹⁻¹ = b := by rw [inv_inv, sub_sub_cancel]
  have hc : Tendsto (fun t : ℝ => a - t⁻¹) (𝓝 (a - b)⁻¹) (𝓝 b) := by
    nth_rw 2 [← h1]
    exact tendsto_const_nhds.sub (tendsto_inv₀ h0)
  have hs : ∀ᶠ t in 𝓝 (a - b)⁻¹, 0 < t * (a - b)⁻¹ :=
    (tendsto_id.mul_const _).eventually_const_lt (mul_self_pos.2 h0)
  have hd : ∀ t, 0 < t * (a - b)⁻¹ → a - t⁻¹ - b = (t - (a - b)⁻¹) / (t * (a - b)⁻¹) :=
    fun t ht => by
      have h2 := (left_ne_zero_of_mul ht.ne')
      have h3 := sub_ne_zero.2 h.symm
      field_simp
      ring
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩,
    tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩⟩ <;>
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with t ht ht'
  · exact sub_neg.1 ((hd t ht).trans_lt (div_neg_of_neg_of_pos (sub_neg.2 ht') ht))
  · exact sub_pos.1 ((div_pos (sub_pos.2 ht') ht).trans_eq (hd t ht).symm)

/-- **The first class of a disc comes last** in the coordinate in which its first puncture is at
infinity. -/
theorem HasClasses.turn {A : Fin (k + 2) → Fin 3 → ℤ} (h : S.HasClasses u x e c A)
    (hx : ∀ i : Fin k, x i.succ ≠ x 0) :
    S.HasClasses (fun z => u (x 0 - z⁻¹)) (Fin.snoc (fun i => (x 0 - x i.succ)⁻¹) 0)
      (Fin.snoc (fun i => e i.succ) c.reverse) (e 0).reverse
      (Fin.snoc (fun j => A j.succ) (A 0)) := by
  classical
  obtain ⟨G, lift, hG, hopp, htop, hpt, hlift, hbot, hright, hi⟩ := h
  let G' : ℂ → sphere (0 : ℍ[ℝ]) 1 := fun z => if z = 0 then c.frame else G (x 0 - z⁻¹)
  have hG' : ∀ z ≠ 0, G' z = G (x 0 - z⁻¹) := fun z hz => if_neg hz
  have hzero : ∀ᶠ z in 𝓝 (0 : ℂ), G' z = c.frame := by
    filter_upwards [eventually_nhdsWithin_iff.1
      ((tendsto_sub_inv_nhdsNE (x 0)).eventually htop)] with z hz
    by_cases h0 : z = 0
    · exact if_pos h0
    · exact (hG' z h0).trans (hz h0)
  have hc : Continuous G' := continuous_iff_continuousAt.2 fun z => by
    by_cases h0 : z = 0
    · subst h0
      exact continuousAt_const.congr (hzero.mono fun _ h => h.symm)
    · refine ContinuousAt.congr (f := fun z => G (x 0 - z⁻¹)) ?_
        ((continuousAt_id.eventually_ne h0).mono fun z hz => (hG' z hz).symm)
      exact hG.continuousAt.comp (continuousAt_const.sub (continuousAt_inv₀ h0))
  refine ⟨G', fun t => lift (x 0 - t⁻¹), hc, fun z hz hz' => ?_, ?_, fun i => ?_, fun t ht => ?_,
    (hi 0).2.comp (tendsto_sub_inv_atBot _), ?_, fun i => ?_⟩
  · obtain ⟨h0, h1⟩ := sub_inv_ne hz'
    rw [hG' z h0]
    exact hopp _ (sub_inv_mem_upperHalf _ hz) h1
  · filter_upwards [(tendsto_sub_inv_cocompact (x 0)).eventually (hpt 0),
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz h0
    exact (hG' z h0).trans hz
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last, Complex.ofReal_zero]
      exact hzero
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      have h0 : (((x 0 - x i.succ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (inv_ne_zero (sub_ne_zero.2 (hx i).symm))
      filter_upwards [(tendsto_sub_inv_nhds (hx i)).eventually (hpt i.succ),
        continuousAt_id.eventually_ne h0] with z hz hz0
      exact (hG' z hz0).trans hz
  · obtain ⟨h0, h1⟩ := sub_inv_ne (x := x) (z := t) fun i hi => ht i (Complex.ofReal_injective hi)
    have h2 : (x 0 : ℂ) - (t : ℂ)⁻¹ = ((x 0 - t⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have h3 := hlift (x 0 - t⁻¹) fun i hi => h1 i (h2.trans (congrArg _ hi))
    rw [← h2] at h3
    rw [hG' _ h0]
    exact ⟨ContinuousAt.comp (f := fun t : ℝ => x 0 - t⁻¹) h3.1
      (continuousAt_const.sub (continuousAt_inv₀ (Complex.ofReal_ne_zero.1 h0))), h3.2⟩
  · rw [Fin.snoc_last]
    exact (hi 0).1.comp (tendsto_sub_inv_atTop _)
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last]
      exact ⟨hright.comp (tendsto_sub_inv_left _), hbot.comp (tendsto_sub_inv_right _)⟩
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc]
      obtain ⟨h1, h2⟩ := tendsto_sub_inv_sides (hx i)
      exact ⟨(hi i.succ).1.comp h1, (hi i.succ).2.comp h2⟩

end LinkCoordinates

end KnotContact
