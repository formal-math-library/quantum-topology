/-
Closed sets beside a star in a disc with holes lie in a disc.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleBands
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.UpperHalf

/-!
# The complement of a star

The complement of a star in the lower half of a disc with a row of holes is a disc.  So a closed
set which does not meet the star lies in a disc in the disc with holes, and its points on the
circles lie on the boundary of this disc.

## Main result

* `FurtherTheorems.MaximalMarkings.IsLowerStar.exists_cell`
-/

open Metric Set Filter Topology Jordan Surface.Planar BordismPresentation
  BordismPresentation.GenusZero
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-! ### Squeezing the lower half of a circle -/

/-- A lift which shrinks the lower half of the circle to a short arc. -/
theorem exists_squeezeLift {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ G : CircleLift, ∀ x, |x| ≤ 1 / 4 → G.toFun x = d * x := by
  have hn : ∀ x : ℝ, |x| ≤ 1 / 4 → ‖((x + 1 / 4 : ℝ) : UnitAddCircle)‖ = x + 1 / 4 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_one]
    linarith
  refine ⟨⟨fun x => x - (1 - d) * (‖((x + 1 / 4 : ℝ) : UnitAddCircle)‖ - 1 / 4), ?_, ?_, ?_, ?_⟩,
    fun x hx => ?_⟩
  · have : Continuous fun x : ℝ => ((x + 1 / 4 : ℝ) : UnitAddCircle) :=
      (AddCircle.continuous_mk' 1).comp (by fun_prop)
    fun_prop
  · intro x y hxy
    have h1 : ‖((y + 1 / 4 : ℝ) : UnitAddCircle)‖ - ‖((x + 1 / 4 : ℝ) : UnitAddCircle)‖ ≤
        y - x := by
      refine (norm_sub_norm_le _ _).trans ?_
      rw [← AddCircle.coe_sub, add_sub_add_right_eq_sub]
      exact (QuotientAddGroup.norm_mk_le_norm).trans_eq (Real.norm_of_nonneg (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - d)
    have h3 := mul_pos hd (sub_pos.2 hxy)
    simp only
    linarith
  · intro x
    have : ((x + 1 + 1 / 4 : ℝ) : UnitAddCircle) = ((x + 1 / 4 : ℝ) : UnitAddCircle) := by
      rw [add_right_comm, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    simp only [this]
    ring
  · rw [hn 0 (by norm_num)]
    ring
  · simp only [hn x hx]
    ring

/-- The points of the lower half of a circle about a real point. -/
theorem exists_circlePoint {c z : ℂ} (hc : c.im = 0) (hz : z.im ≤ 0) :
    ∃ x : ℝ, |x| ≤ 1 / 4 ∧ circlePoint c ‖z - c‖ x = z := by
  have hre : 0 ≤ (Complex.I * (z - c)).re := by simpa [hc] using hz
  have harg := Complex.abs_arg_le_pi_div_two_iff.2 hre
  refine ⟨Complex.arg (Complex.I * (z - c)) / (2 * Real.pi), ?_, ?_⟩
  · rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    linarith
  · have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.I * (z - c))
    have h2 : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [norm_mul, Complex.norm_I, one_mul] at h1
    rw [circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.ofReal_sub, sub_mul,
      sub_eq_add_neg, Complex.exp_add]
    push_cast
    rw [h2, mul_comm, ← mul_assoc, h1]
    linear_combination (c - z) * Complex.I_sq

/-- Short arcs about the lowest point lie in the lower half. -/
theorem im_circlePoint_nonpos {c : ℂ} (hc : c.im = 0) {s : ℝ} (hs : 0 ≤ s) {x : ℝ}
    (hx : |x| ≤ 1 / 4) : (circlePoint c s x).im ≤ 0 := by
  have hcos : 0 ≤ Real.cos (2 * Real.pi * x) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  have : (circlePoint c s x).im = -(Real.cos (2 * Real.pi * x) * s) := by
    rw [circlePoint, Complex.add_im, hc, zero_add, Complex.im_mul_ofReal,
      Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, neg_mul]
  rw [this]
  exact neg_nonpos.2 (mul_nonneg hcos hs)

variable {R : ℝ} {a : Finset ℂ} {z p : ℂ}

/-- A point of a disc with holes which is no inner point lies on a circle. -/
theorem exists_mem_rims (hz : z ∈ holedDisc R a) (hz' : z ∉ openHoledDisc R a) :
    ∃ i ∈ rims R a, ‖z - i.1‖ = i.2 := by
  by_contra! hne
  rw [forall_rims] at hne
  rw [mem_holedDisc_iff] at hz
  rw [mem_openHoledDisc_iff] at hz'
  exact hz' ⟨hz.1.lt_of_ne (by simpa using hne.1), fun w hw => (hz.2 w hw).lt_of_ne' (hne.2 w hw)⟩

/-- **Squeezing the lower half.**  A homeomorphism of the disc with holes maps the lower half into
itself, and the lower halves of the circles near the lowest points. -/
theorem IsRowDisc.exists_squeeze (h : IsRowDisc R a) {O : Set ℂ} (hO : IsOpen O)
    (hv : vertices R a ⊆ O) :
    ∃ κ : ℂ ≃ₜ ℂ, (∀ z, (κ z ∈ holedDisc R a ↔ z ∈ holedDisc R a) ∧
        (κ z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a)) ∧
      ∀ z ∈ lowerHalf R a, (κ z).im ≤ 0 ∧ (z ∉ openHoledDisc R a → κ z ∈ O) := by
  have hrims : ∀ i ∈ rims R a, i.1.im = 0 ∧ 0 ≤ i.2 ∧ i.1 - i.2 * Complex.I ∈ O := by
    rw [forall_rims]
    refine ⟨⟨rfl, by linarith [h.half_lt], ?_⟩, fun w hw => ⟨(h.mem w hw).1, by norm_num, ?_⟩⟩
    · rw [zero_sub, ← neg_mul]
      exact hv (mem_insert _ _)
    · convert hv (mem_insert_of_mem _ (mem_image_of_mem _ hw)) using 1
      push_cast
      ring
  have hd : ∀ i ∈ rims R a, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |x| ≤ 1 / 4 →
      circlePoint i.1 i.2 (d * x) ∈ O := fun i hi => by
    have hc : Continuous (circlePoint i.1 i.2) := by
      unfold circlePoint
      fun_prop
    have h0 : circlePoint i.1 i.2 0 ∈ O := by
      rw [circlePoint_zero]
      exact (hrims i hi).2.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 0 h0
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd x hx
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Real.norm_of_nonneg hd.1.le, Real.norm_eq_abs]
    nlinarith [hd.1, hd.2, abs_nonneg x]
  obtain ⟨d, hd, hd0, hd1⟩ := (((rims R a).eventually_all.2 hd).and
    (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨G, hG⟩ := exists_squeezeLift hd0 hd1
  obtain ⟨ε, ⟨κ, hκ, hκG, hκi⟩, hε⟩ :=
    ((h.exists_bandHomeo fun _ => G).and self_mem_nhdsWithin).exists
  refine ⟨κ, hκ, fun z hz => ?_⟩
  have key : ∀ i ∈ rims R a, |‖z - i.1‖ - i.2| < ε →
      (κ z).im ≤ 0 ∧ (‖z - i.1‖ = i.2 → κ z ∈ O) := fun i hi hzi => by
    obtain ⟨x, hx, hxz⟩ := exists_circlePoint (hrims i hi).1 hz.2
    obtain ⟨t, ht, ht1, hκx⟩ := hκG i hi _ (norm_nonneg (z - i.1)) hzi
    have e := hκx x
    rw [hxz, hG x hx] at e
    refine ⟨?_, fun hzi => ?_⟩
    · rw [e]
      refine im_circlePoint_nonpos (hrims i hi).1 (norm_nonneg _) ?_
      have : x + t * (d * x - x) = (1 - t * (1 - d)) * x := by ring
      rw [this, abs_mul, abs_of_nonneg]
      · nlinarith [ht.1, ht.2, abs_nonneg x, mul_nonneg ht.1 (by linarith : 0 ≤ 1 - d)]
      · nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hd1)]
    · rw [e, ht1 hzi, hzi, one_mul, add_sub_cancel]
      exact hd i hi x hx
  by_cases hb : ∃ i ∈ rims R a, |‖z - i.1‖ - i.2| < ε
  · obtain ⟨i, hi, hzi⟩ := hb
    refine ⟨(key i hi hzi).1, fun hzo => ?_⟩
    obtain ⟨j, hj, hzj⟩ := exists_mem_rims hz.1 hzo
    exact (key j hj (by rwa [hzj, sub_self, abs_zero])).2 hzj
  · push Not at hb
    refine ⟨(hκi z hb).symm ▸ hz.2, fun hzo => ?_⟩
    obtain ⟨j, hj, hzj⟩ := exists_mem_rims hz.1 hzo
    exact absurd (hb j hj) (by rw [hzj, sub_self, abs_zero]; exact not_le.2 hε)

/-- A homeomorphism which shrinks an open disc about `0` towards `0` and is the identity off the
unit disc. -/
theorem exists_shrink {b r : ℝ} (hb : 0 < b) (hb1 : b < 1) (hr : 0 < r) (hrb : r ≤ b) :
    ∃ σ : ℂ ≃ₜ ℂ, (∀ z ∉ ball 0 1, σ z = z) ∧ (∀ z, ∃ t ∈ Icc (0 : ℝ) 1, σ z = t * z) ∧
      ∀ z ∈ ball 0 b, σ z ∈ ball 0 r := by
  have hr1 := hrb.trans_lt hb1
  have h0 : ∀ {ρ r : ℝ}, 0 < ρ → radialProfile ρ r 1 0 = 0 := fun hρ => by
    rw [radialProfile_of_le hρ.le, mul_zero]
  have hnn := fun s (hs : 0 ≤ s) => radialProfile_nonneg hb hb1 hr hr1 hs
  let σ := Schoenflies.radialHomeo (0 : ℂ) (radialProfile b r 1) (radialProfile r b 1)
    (continuous_radialProfile hb hb1) (continuous_radialProfile hr hr1) (h0 hb) (h0 hr) hnn
    (fun s hs => radialProfile_nonneg hr hr1 hb hb1 hs)
    (fun s _ => radialProfile_radialProfile hb hb1 hr hr1 s)
    (fun s _ => radialProfile_radialProfile hr hr1 hb hb1 s)
  have hσ : ∀ z, σ z = (radialProfile b r 1 ‖z‖ / ‖z‖ : ℝ) * z := fun z => by
    simp [σ, Schoenflies.radialFun]
  refine ⟨σ, fun z hz => ?_, fun z => ⟨_, ⟨?_, ?_⟩, hσ z⟩, fun z hz => ?_⟩
  · rw [mem_ball_zero_iff, not_lt] at hz
    rw [hσ, radialProfile_of_ge hb1 hz, div_self (by linarith), Complex.ofReal_one, one_mul]
  · exact div_nonneg (hnn _ (norm_nonneg z)) (norm_nonneg z)
  · refine div_le_one_of_le₀ ?_ (norm_nonneg z)
    rcases le_or_gt ‖z‖ b with h | h
    · rw [radialProfile_of_le h]
      exact mul_le_of_le_one_left (norm_nonneg z) ((div_le_one hb).2 hrb)
    · rcases le_or_gt 1 ‖z‖ with h1 | h1
      · rw [radialProfile_of_ge hb1 h1]
      · rw [radialProfile, if_neg h.not_ge, if_pos h1.le, div_mul_eq_mul_div, ← le_sub_iff_add_le',
          div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 hrb) (sub_pos.2 h1).le]
  · rw [mem_ball_zero_iff] at hz ⊢
    rcases eq_or_ne z 0 with rfl | hz0
    · rwa [hσ, mul_zero, norm_zero]
    · rw [hσ, norm_mul, Complex.norm_real, radialProfile_of_le hz.le,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hz0), Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_lt_iff₀ hb]
      exact mul_lt_mul_of_pos_left hz hr

/-- **A closed set beside a star in the lower half lies in a disc** in the disc with holes. -/
theorem IsLowerStar.exists_cell {A : ℂ → Set ℂ} (h : IsRowDisc R a) (hA : IsLowerStar R a A p)
    {F : Set ℂ} (hF : IsClosed F) (hFA : ∀ v ∈ vertices R a, Disjoint F (A v)) :
    ∃ T : ℂ ≃ₜ ℂ, T '' ball 0 1 ⊆ openHoledDisc R a ∧ F ∩ openHoledDisc R a ⊆ T '' ball 0 1 ∧
      F ∩ (holedDisc R a \ openHoledDisc R a) ⊆ T '' sphere 0 1 := by
  obtain ⟨T₀, hT, hT', hv⟩ := exists_lowerCell h
  obtain ⟨G, hG, hGA⟩ := hA.exists_homeomorph hT' hv
  have hGb : ∀ z, G z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    refine ⟨fun hz => by_contra fun hn => hn (hG z hn ▸ hz), fun hz => by_contra fun hn => ?_⟩
    exact hn ((G.injective (hG _ hn)).symm ▸ hz)
  let Φ : ℂ ≃ₜ ℂ := G.trans T₀
  have hΦb : ∀ y ∈ ball (0 : ℂ) 1, Φ y ∈ openHoledDisc R a := fun y hy =>
    hT (mem_image_of_mem T₀ ((hGb y).2 hy))
  have hΦA : ∀ v ∈ vertices R a, ∀ t ∈ Icc (0 : ℝ) 1, Φ (t * Φ.symm v) ∈ A v := fun v hva t ht => by
    have hv1 : T₀.symm v ∉ ball (0 : ℂ) 1 := by
      obtain ⟨w, hw, rfl⟩ := hv hva
      rw [T₀.symm_apply_apply, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]
      exact lt_irrefl 1
    have e : Φ.symm v = T₀.symm v := Φ.symm_apply_eq.2 (by
      rw [Homeomorph.trans_apply, hG _ hv1, T₀.apply_symm_apply])
    have := (hGA v hva).subset (mem_image_of_mem G (mem_image_of_mem _ ht))
    obtain ⟨w, hw, e'⟩ := this
    rw [e, Homeomorph.trans_apply, ← e', T₀.apply_symm_apply]
    exact hw
  let O : Set ℂ := {z | ∀ t ∈ Icc (0 : ℝ) 1, Φ (t * Φ.symm z) ∉ F}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z (t : ℝ) => Φ (t * Φ.symm z) ∉ F) fun t ht => ?_
    have hc : Continuous fun q : ℂ × ℝ => Φ (q.2 * Φ.symm q.1) := by fun_prop
    exact (hF.isOpen_compl.preimage hc).mem_nhds (hz t ht)
  have hvO : vertices R a ⊆ O := fun v hva t ht hF =>
    disjoint_left.1 (hFA v hva) hF (hΦA v hva t ht)
  obtain ⟨κ, hκ, hκO⟩ := h.exists_squeeze hO hvO
  have hcomp : IsCompact (lowerHalf R a) :=
    (isCompact_holedDisc R a).inter_right (isClosed_le Complex.continuous_im continuous_const)
  obtain ⟨b, ⟨hb, hb1⟩, hbK⟩ := exists_pos_lt_subset_ball one_pos
    (((hcomp.image κ.continuous).inter_right hO.isClosed_compl).image
      Φ.symm.continuous).isClosed (by
      rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, hzO⟩, rfl⟩
      have hz' := hκO z hz
      obtain ⟨w, hw, e⟩ := hT' ⟨(hκ z).2.2 (by_contra fun hn => hzO (hz'.2 hn)), hz'.1⟩
      rw [← hGb]
      convert hw
      exact T₀.injective ((Φ.apply_symm_apply _).trans e.symm))
  obtain ⟨η, hη, hηF⟩ := Metric.isOpen_iff.1 (hF.isOpen_compl.preimage Φ.continuous) 0 (by
    have h0 := hΦA _ (mem_insert _ _) 0 (left_mem_Icc.2 zero_le_one)
    rw [Complex.ofReal_zero, zero_mul] at h0
    exact fun hF => disjoint_left.1 (hFA _ (mem_insert _ _)) hF h0)
  obtain ⟨σ, hσ, hσt, hσb⟩ := exists_shrink hb hb1 (lt_min hη hb) (min_le_right _ _)
  let ω : ℂ ≃ₜ ℂ := κ.trans (Φ.symm.trans (σ.trans Φ))
  have hωF : ∀ z ∈ lowerHalf R a, ω z ∉ F := fun z hz => by
    by_cases hzO : κ z ∈ O
    · obtain ⟨t, ht, e⟩ := hσt (Φ.symm (κ z))
      have := hzO t ht
      rwa [← e] at this
    · exact hηF (ball_subset_ball (min_le_left _ _)
        (hσb _ (hbK (mem_image_of_mem _ ⟨mem_image_of_mem _ hz, hzO⟩))))
  have hω : ∀ z, (ω z ∈ holedDisc R a ↔ z ∈ holedDisc R a) ∧
      (ω z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a) := fun z => by
    by_cases hz : Φ.symm (κ z) ∈ ball (0 : ℂ) 1
    · have h1 : κ z ∈ openHoledDisc R a := by simpa using hΦb _ hz
      have h2 : ω z ∈ openHoledDisc R a := by
        obtain ⟨t, ht, e⟩ := hσt (Φ.symm (κ z))
        refine hΦb (σ (Φ.symm (κ z))) ?_
        rw [mem_ball_zero_iff] at hz ⊢
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
      have h3 := (hκ z).2.1 h1
      exact ⟨iff_of_true (openHoledDisc_subset R a h2) (openHoledDisc_subset R a h3),
        iff_of_true h2 h3⟩
    · have : ω z = κ z := by
        change Φ (σ (Φ.symm (κ z))) = κ z
        rw [hσ _ hz, Φ.apply_symm_apply]
      rw [this]
      exact hκ z
  obtain ⟨T, hTo, hTu⟩ := h.exists_upperCell
  have him : ∀ z ∈ F, z ∈ holedDisc R a → ω.symm z ∈ holedDisc R a ∧ 0 < (ω.symm z).im :=
    fun z hzF hz => by
      have hz' : ω.symm z ∈ holedDisc R a := (hω _).1.1 (by rwa [ω.apply_symm_apply])
      exact ⟨hz', not_le.1 fun hle => hωF _ ⟨hz', hle⟩ (by rwa [ω.apply_symm_apply])⟩
  refine ⟨T.trans ω, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hω _).2.2 (hTo (mem_image_of_mem T hw))
  · rintro z ⟨hzF, hz⟩
    have hz' := him z hzF (openHoledDisc_subset R a hz)
    obtain ⟨w, hw, e⟩ := hTu ⟨(hω _).2.1 (by rwa [ω.apply_symm_apply]), hz'.2.le⟩
    exact ⟨w, hw, by rw [Homeomorph.trans_apply, e, ω.apply_symm_apply]⟩
  · rintro z ⟨hzF, hz, hzo⟩
    have hz' := him z hzF hz
    have hn : ω.symm z ∉ openHoledDisc R a := fun hn => hzo (by simpa using (hω _).2.2 hn)
    obtain ⟨i, hi, hzi⟩ := exists_mem_rims hz'.1 hn
    have hK : sphere i.1 i.2 ∈ circles R a :=
      forall_rims (p := fun i => sphere i.1 i.2 ∈ circles R a).2
        ⟨mem_insert _ _, fun w hw => mem_insert_of_mem _ (mem_image_of_mem _ hw)⟩ i hi
    have hcl := (circle_spec (by linarith [h.half_lt]) (fun w hw => (h.mem w hw).2) h.pairwise hK
      (mem_sphere_iff_norm.2 hzi)).2.2
    have hcl' := closure_mono (s := {z | 0 < z.im} ∩ openHoledDisc R a)
      (fun x hx => hTu ⟨hx.2, le_of_lt hx.1⟩)
      ((isOpen_lt continuous_const Complex.continuous_im).inter_closure ⟨hz'.2, hcl⟩)
    rw [← T.image_closure, closure_ball _ one_ne_zero] at hcl'
    obtain ⟨y, hy, e⟩ := hcl'
    refine ⟨y, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hy) ?_),
      by rw [Homeomorph.trans_apply, e, ω.apply_symm_apply]⟩
    exact not_lt.1 fun hlt => hn (e ▸ hTo (mem_image_of_mem T (mem_ball_zero_iff.2 hlt)))

end FurtherTheorems.MaximalMarkings
