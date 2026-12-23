/-
Arcs across the disc are carried to smooth arcs that are radial near the circle.
-/
import Canon.Lemmas.Jordan.DiscChords
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Lemmas.Schoenflies.Radial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Monotone.Odd

/-!
# Smooth arcs across the disc

A smooth function `smoothNorm` of the plane is the norm off the disc of radius `1 / 2`.  So the map
`w ↦ w / smoothNorm w` of the plane to the closed unit disc is the projection along the radii there,
and it maps the disc of radius `1 / 2` homeomorphically.  The preimages of disjoint chords are
disjoint smooth curves, which are radial off the disc of radius `1 / 2`.

## Main definitions

* `Jordan.smoothNorm`, `Jordan.toDisc`: the smooth function and the map to the disc.

## Main results

* `Jordan.exists_homeomorph_chords`: disjoint arcs across the disc are carried to chords.
* `Jordan.isHypersurface_toDisc_preimage`: the preimages of disjoint chords are smooth.
* `Jordan.exists_homeomorph_toDisc`: the map is a homeomorphism on the disc of radius `1 / 2`.
-/

open Set Metric Filter
open FurtherNotions (IsHypersurface)
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Jordan

/-- Disjoint arcs across the unit disc are the images of their chords under a homeomorphism that
fixes the points off the open disc. -/
theorem exists_homeomorph_chords {ι : Type*} [Finite ι] {L : ι → Set ℂ} {p q : ι → ℂ}
    (hL : ∀ i, IsArc (L i) (p i) (q i)) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hin : ∀ i, L i ⊆ ball 0 1 ∪ {p i, q i}) (hd : Pairwise fun i j => Disjoint (L i) (L j)) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → g z = z) ∧ ∀ i, g '' segment ℝ (p i) (q i) = L i := by
  cases nonempty_fintype ι
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall 0 one_ne_zero
  have hnot : ∀ {z : ℂ}, ‖z‖ = 1 → z ∉ ball (0 : ℂ) 1 := fun hz h =>
    (mem_ball_zero_iff.1 h).ne hz
  have hmem : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    mem_closedBall_zero_iff.2 hz.le
  obtain ⟨g, hg, hgL⟩ := exists_homeomorph_straighten_chords Finset.univ p q L
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (fun i _ => ⟨hL i, hmem (hp i), hmem (hq i), hint ▸ hnot (hp i), hint ▸ hnot (hq i),
      hint ▸ hin i, hint ▸ openSegment_subset_unit_ball (hp i) (hq i) (hL i).ne⟩)
    (fun i _ j _ hij z _ hz hz' => disjoint_left.1 (hd hij) hz hz') fun i _ j _ hij h => by
      have h1 : p i ∈ ({p j, q j} : Set ℂ) := h ▸ mem_insert _ _
      refine disjoint_left.1 (hd hij) (hL i).left_mem ?_
      rcases h1 with h1 | h1 <;> rw [h1]
      exacts [(hL j).left_mem, (hL j).right_mem]
  exact ⟨g, fun z hz => hg z fun h => (mem_ball_zero_iff.1 (hint ▸ h)).not_ge hz,
    fun i => hgL i (Finset.mem_univ i)⟩

/-! ### The norm, made smooth -/

theorem sq_add_expNegInvGlue_pos (x : ℝ) : 0 < x ^ 2 + expNegInvGlue (1 / 4 - x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have := expNegInvGlue.pos_of_pos (x := 1 / 4) (by norm_num)
    simpa using this
  · have := expNegInvGlue.nonneg (1 / 4 - x ^ 2)
    positivity

/-- The norm of the plane, made smooth and positive near the origin. -/
def smoothNorm (w : ℂ) : ℝ := √(‖w‖ ^ 2 + expNegInvGlue (1 / 4 - ‖w‖ ^ 2))

theorem smoothNorm_pos (w : ℂ) : 0 < smoothNorm w := Real.sqrt_pos.2 (sq_add_expNegInvGlue_pos _)

theorem smoothNorm_sq (w : ℂ) :
    smoothNorm w ^ 2 = ‖w‖ ^ 2 + expNegInvGlue (1 / 4 - ‖w‖ ^ 2) :=
  Real.sq_sqrt (sq_add_expNegInvGlue_pos _).le

theorem norm_le_smoothNorm (w : ℂ) : ‖w‖ ≤ smoothNorm w :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (expNegInvGlue.nonneg _))

theorem smoothNorm_of_ge {w : ℂ} (h : 1 / 2 ≤ ‖w‖) : smoothNorm w = ‖w‖ := by
  rw [smoothNorm, expNegInvGlue.zero_of_nonpos (by nlinarith), add_zero,
    Real.sqrt_sq (norm_nonneg w)]

theorem contDiff_smoothNorm : ContDiff ℝ ∞ smoothNorm :=
  ((contDiff_norm_sq ℝ).add (expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ)))).sqrt fun w => (sq_add_expNegInvGlue_pos ‖w‖).ne'

/-- The smoothed norm grows along the radii, and at most as fast as the norm. -/
theorem exists_hasFDerivAt_smoothNorm (w : ℂ) :
    ∃ c : ℝ, HasFDerivAt smoothNorm (c • innerSL ℝ w) w ∧ c * smoothNorm w ≤ 1 := by
  have h1 := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h2 := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)
    (1 / 4 - ‖w‖ ^ 2)).hasDerivAt
  have h3 := (h1.add (h2.comp_hasFDerivAt w (h1.const_sub (1 / 4)))).sqrt
    (sq_add_expNegInvGlue_pos _).ne'
  have h4 : √(‖w‖ ^ 2 + expNegInvGlue (1 / 4 - ‖w‖ ^ 2)) = smoothNorm w := rfl
  refine ⟨(1 - deriv expNegInvGlue (1 / 4 - ‖w‖ ^ 2)) / smoothNorm w, h3.congr_fderiv ?_, ?_⟩
  · simp only [Pi.add_apply, Function.comp_apply, h4]
    match_scalars
    field_simp
    ring
  · rw [div_mul_cancel₀ _ (smoothNorm_pos w).ne']
    linarith [expNegInvGlue.monotone.deriv_nonneg (x := 1 / 4 - ‖w‖ ^ 2)]

/-! ### The map to the disc -/

/-- The map of the plane to the closed unit disc that is the projection along the radii off the disc
of radius `1 / 2`. -/
def toDisc (w : ℂ) : ℂ := (smoothNorm w)⁻¹ • w

theorem norm_toDisc (w : ℂ) : ‖toDisc w‖ = ‖w‖ / smoothNorm w := by
  rw [toDisc, norm_smul, norm_inv, Real.norm_of_nonneg (smoothNorm_pos w).le, inv_mul_eq_div]

theorem norm_toDisc_le (w : ℂ) : ‖toDisc w‖ ≤ 1 := by
  rw [norm_toDisc]
  exact div_le_one_of_le₀ (norm_le_smoothNorm w) (smoothNorm_pos w).le

theorem continuous_toDisc : Continuous toDisc :=
  (contDiff_smoothNorm.continuous.inv₀ fun w => (smoothNorm_pos w).ne').smul continuous_id

section Chord

variable {p q z : ℂ}

/-- The distance from the origin on the line through two points of the unit circle. -/
theorem exists_norm_sq_of_chordSide (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q)
    (h : chordSide p q z = 0) :
    ∃ t : ℝ, z = (1 - t) • p + t • q ∧ ‖z‖ ^ 2 = 1 - t * (1 - t) * ‖q - p‖ ^ 2 := by
  obtain ⟨t, rfl⟩ := exists_combination_of_chordSide_eq_zero hpq h
  refine ⟨t, rfl, ?_⟩
  have h1 := congrArg (· ^ 2) hp
  have h2 := congrArg (· ^ 2) hq
  simp [Complex.sq_norm, Complex.normSq_apply] at h1 h2 ⊢
  linear_combination (1 - t) * h1 + t * h2

/-- A point of the unit disc lies on a chord if it lies on its line. -/
theorem mem_segment_iff_chordSide (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hz : ‖z‖ ≤ 1) :
    z ∈ segment ℝ p q ↔ chordSide p q z = 0 := by
  constructor
  · rintro ⟨a, b, -, -, hab, rfl⟩
    rw [chordSide_combination _ _ _ _ hab, chordSide_left, chordSide_right, mul_zero, mul_zero,
      add_zero]
  · intro h
    obtain ⟨t, rfl, ht⟩ := exists_norm_sq_of_chordSide hp hq hpq h
    have hN : 0 < ‖q - p‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)) 2
    have ht' : 0 ≤ t * (1 - t) := by
      refine le_of_mul_le_mul_right ?_ hN
      nlinarith [norm_nonneg ((1 - t) • p + t • q)]
    exact ⟨1 - t, t, by nlinarith, by nlinarith, by ring, rfl⟩

/-- The points that are mapped to a chord are the zeros of a smooth function. -/
theorem exists_chordFunction (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ w, toDisc w ∈ segment ℝ p q ↔ f w = 0) ∧
      ∀ w, f w = 0 → fderiv ℝ f w ≠ 0 := by
  have hN : 0 < ‖q - p‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)) 2
  let L : ℂ →L[ℝ] ℝ := (q - p).re • Complex.imCLM - (q - p).im • Complex.reCLM
  have hL : ∀ z, L z = (q - p).re * z.im - (q - p).im * z.re := fun _ => rfl
  have hside : ∀ z, chordSide p q z = L z - L p := fun z => by
    simp [chordSide, hL]
    ring
  have hiff : ∀ w, chordSide p q (toDisc w) = 0 ↔ L w - L p * smoothNorm w = 0 := fun w => by
    rw [hside, toDisc, map_smul, smul_eq_mul, sub_eq_zero,
      inv_mul_eq_iff_eq_mul₀ (smoothNorm_pos w).ne', sub_eq_zero, mul_comm (L p)]
  refine ⟨fun w => L w - L p * smoothNorm w,
    L.contDiff.sub (contDiff_const.mul contDiff_smoothNorm),
    fun w => (mem_segment_iff_chordSide hp hq hpq (norm_toDisc_le w)).trans (hiff w),
    fun w hw hd => ?_⟩
  obtain ⟨c, hc, hc1⟩ := exists_hasFDerivAt_smoothNorm w
  rw [(L.hasFDerivAt.fun_sub (hc.const_mul (L p))).fderiv] at hd
  have key : ∀ v : ℂ, L v = L p * (c * (w.re * v.re + w.im * v.im)) := fun v => by
    have := DFunLike.congr_fun hd v
    simp [sub_eq_zero] at this
    rw [this]
    ring
  -- the line does not go through the origin, and the point lies off the disc of radius `1 / 2`
  have h1 : L p ≠ 0 := fun h => by
    have := key (Complex.I * (q - p))
    rw [h, zero_mul, hL] at this
    simp [Complex.sq_norm, Complex.normSq_apply] at this hN
    linarith
  have h2 : smoothNorm w = c * ‖w‖ ^ 2 := by
    refine mul_left_cancel₀ h1 ((sub_eq_zero.1 hw).symm.trans ((key w).trans ?_))
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h3 : 1 / 2 ≤ ‖w‖ := by
    have h5 : smoothNorm w ^ 2 ≤ ‖w‖ ^ 2 :=
      calc smoothNorm w ^ 2 = c * smoothNorm w * ‖w‖ ^ 2 := by rw [sq]; nth_rw 2 [h2]; ring
        _ ≤ ‖w‖ ^ 2 := mul_le_of_le_one_left (by positivity) hc1
    by_contra h6
    have := expNegInvGlue.pos_of_pos (x := 1 / 4 - ‖w‖ ^ 2) (by nlinarith [norm_nonneg w])
    linarith [smoothNorm_sq w]
  -- so it is mapped to an end of the chord, where the chord is not orthogonal to the radius
  have h4 : (q - p).re * (toDisc w).re + (q - p).im * (toDisc w).im = 0 := by
    have := key (Complex.I * toDisc w)
    rw [hL] at this
    simp [toDisc] at this ⊢
    linear_combination this
  obtain ⟨t, ht, ht1⟩ := exists_norm_sq_of_chordSide hp hq hpq ((hiff w).2 hw)
  rw [norm_toDisc, smoothNorm_of_ge h3, div_self (by linarith), one_pow] at ht1
  have h5 := congrArg (· ^ 2) hp
  have h6 := congrArg (· ^ 2) hq
  rw [ht] at h4
  simp [Complex.sq_norm, Complex.normSq_apply] at h4 h5 h6 ht1 hN
  have h7 : ((q.re - p.re) * (q.re - p.re) + (q.im - p.im) * (q.im - p.im)) * (2 * t - 1) = 0 := by
    linear_combination 2 * h4 + h5 - h6
  obtain rfl : t = 1 / 2 := by
    have := (mul_eq_zero.1 h7).resolve_left hN.ne'
    linarith
  linarith

end Chord

/-- **Disjoint chords of the unit disc are pulled back to disjoint smooth curves.** -/
theorem isHypersurface_toDisc_preimage {ι : Type*} [Finite ι] {p q : ι → ℂ} (hp : ∀ i, ‖p i‖ = 1)
    (hq : ∀ i, ‖q i‖ = 1) (hpq : ∀ i, p i ≠ q i)
    (hd : ∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j))) :
    IsHypersurface (toDisc ⁻¹' ⋃ i, segment ℝ (p i) (q i)) := by
  intro w hw
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw
  obtain ⟨f, hf, hf0, hfd⟩ := exists_chordFunction (hp i) (hq i) (hpq i)
  have hcl : IsClosed (⋃ j ∈ ({i}ᶜ : Set ι), segment ℝ (p j) (q j)) :=
    (toFinite _).isClosed_biUnion fun j _ => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  refine ⟨toDisc ⁻¹' (⋃ j ∈ ({i}ᶜ : Set ι), segment ℝ (p j) (q j))ᶜ, f,
    hcl.isOpen_compl.preimage continuous_toDisc, fun h => ?_, hf.contDiffOn, fun x hx => ?_,
    hfd w ((hf0 w).1 hi)⟩
  · obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd i j (Ne.symm hj)) hi hwj
  · rw [← hf0]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_contra hxi
    exact hx (mem_iUnion₂.2 ⟨j, fun hji => hxi (hji ▸ hj), hj⟩)

/-- A strictly increasing function of the radius gives a homeomorphism of the plane. -/
theorem exists_homeomorph_radialFun {μ : ℝ → ℝ} (hμ : StrictMono μ) (hs : Function.Surjective μ)
    (h0 : μ 0 = 0) : ∃ g : ℂ ≃ₜ ℂ, ∀ w, g w = (μ ‖w‖ / ‖w‖) • w := by
  let e := hμ.orderIsoOfSurjective μ hs
  have he : e 0 = 0 := h0
  have he0 : e.symm 0 = 0 := e.symm_apply_eq.2 he.symm
  refine ⟨Schoenflies.radialHomeo 0 e e.symm e.continuous e.symm.continuous he he0
    (fun s hs => he.symm.le.trans (e.monotone hs)) (fun s hs => he0.symm.le.trans
    (e.symm.monotone hs)) (fun s _ => e.symm_apply_apply s) (fun s _ => e.apply_symm_apply s),
    fun w => ?_⟩
  rw [Schoenflies.radialHomeo_apply, Schoenflies.radialFun, sub_zero, zero_add]
  rfl

/-- On the disc of radius `1 / 2` the map to the closed unit disc is a homeomorphism, and half of it
is continued by the identity. -/
theorem exists_homeomorph_toDisc : ∃ g : ℂ ≃ₜ ℂ, (∀ w, 1 / 2 ≤ ‖w‖ → g w = w) ∧
    ∀ w, ‖w‖ ≤ 1 / 2 → (2 : ℝ) • g w = toDisc w := by
  set m : ℝ → ℝ := fun x => √(x ^ 2 + expNegInvGlue (1 / 4 - x ^ 2)) with hm
  have hmpos : ∀ x, 0 < m x := fun x => Real.sqrt_pos.2 (sq_add_expNegInvGlue_pos x)
  have hmsq : ∀ x, m x ^ 2 = x ^ 2 + expNegInvGlue (1 / 4 - x ^ 2) := fun x =>
    Real.sq_sqrt (sq_add_expNegInvGlue_pos x).le
  set μ : ℝ → ℝ := fun x => max (1 / 2) |x| * x / m x with hμ
  have hge : ∀ x, 1 / 2 ≤ |x| → μ x = x := fun x hx => by
    have h1 : m x = |x| := by
      rw [hm]
      simp only
      rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs x]), add_zero, Real.sqrt_sq_eq_abs]
    rw [hμ]
    simp only
    rw [h1, max_eq_right hx, mul_div_cancel_left₀ _ (by linarith)]
  have hle : ∀ x, 0 ≤ x → x ≤ 1 / 2 → μ x = 1 / 2 * x / m x := fun x h0 hx => by
    rw [hμ]
    simp only
    rw [abs_of_nonneg h0, max_eq_left hx]
  have hlt : ∀ x, 0 ≤ x → x < 1 / 2 → μ x < 1 / 2 := fun x h0 hx => by
    rw [hle x h0 hx.le, div_lt_iff₀ (hmpos x)]
    have h1 := expNegInvGlue.pos_of_pos (x := 1 / 4 - x ^ 2) (by nlinarith)
    have h2 : x < m x := lt_of_pow_lt_pow_left₀ 2 (hmpos x).le (by rw [hmsq]; linarith)
    linarith
  have hmono : StrictMono μ := by
    refine strictMono_of_odd_strictMonoOn_nonneg (fun x => ?_) fun x hx y hy hxy => ?_
    · simp only [hμ, hm, abs_neg, even_two.neg_pow]
      ring
    · rw [mem_Ici] at hx hy
      rcases le_or_gt (1 / 2) x with h | h
      · rwa [hge x (h.trans (le_abs_self x)), hge y ((h.trans hxy.le).trans (le_abs_self y))]
      rcases le_or_gt (1 / 2) y with h' | h'
      · rw [hge y (h'.trans (le_abs_self y))]
        exact (hlt x hx h).trans_le h'
      rw [hle x hx h.le, hle y hy h'.le, div_lt_div_iff₀ (hmpos x) (hmpos y), mul_assoc, mul_assoc]
      refine mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_) (by norm_num)
      have h1 := expNegInvGlue.pos_of_pos (x := 1 / 4 - x ^ 2) (by nlinarith)
      have h2 := expNegInvGlue.monotone (show 1 / 4 - y ^ 2 ≤ 1 / 4 - x ^ 2 by nlinarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
      have h4 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxy hx two_ne_zero) h1
      rw [mul_pow, mul_pow, hmsq, hmsq]
      linarith
  have hcont : Continuous μ := by
    have := (expNegInvGlue.contDiff (n := 0)).continuous
    exact (by fun_prop : Continuous fun x : ℝ => max (1 / 2) |x| * x).div (by fun_prop)
      fun x => (hmpos x).ne'
  have hid : ∀ {x : ℝ}, 1 / 2 ≤ x ∨ x ≤ -1 / 2 → μ x = x := fun {x} hx => hge x (by
    rcases hx with hx | hx
    · exact hx.trans (le_abs_self x)
    · linarith [neg_le_abs x])
  have hsurj : Function.Surjective μ := hcont.surjective
    (tendsto_id.congr' ((eventually_ge_atTop (1 / 2)).mono fun x hx => (hid (.inl hx)).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-1 / 2)).mono fun x hx => (hid (.inr hx)).symm))
  obtain ⟨g, hg⟩ := exists_homeomorph_radialFun hmono hsurj (by simp [hμ])
  refine ⟨g, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hg, hid (.inl hw), div_self (by linarith), one_smul]
  · rw [hg, hle _ (norm_nonneg w) hw, toDisc, smul_smul]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · congr 1
      have := norm_pos_iff.2 hw0
      have := hmpos ‖w‖
      rw [show smoothNorm w = m ‖w‖ from rfl]
      field_simp

end Jordan
