/-
Small discs in which a Jordan curve is a diameter.
-/
import Canon.Lemmas.Jordan.Anticlockwise
import Canon.Lemmas.Jordan.LocalDiameter

/-!
# Beads on a Jordan curve

A bead on a Jordan curve is a small disc, in suitable coordinates, in which the curve is a diameter.
The rest of the curve is an arc between two opposite points of the bead.

## Main definitions

* `Jordan.IsBead`: beads.

## Main results

* `Jordan.IsJordanCurve.exists_isBead`: beads exist near every point of the curve.
* `Jordan.IsBead.isArc_diff`: the curve without the inner points of the bead is an arc.
* `Jordan.IsBead.mem_connectedComponentIn_diff`: the bead is taken away from the regions beside it.
-/

open Set Metric Topology

namespace Jordan

variable {L V : Set ℂ} {e : ℂ ≃ₜ ℂ}

/-- The homeomorphism `e` carries the closed unit disc to a bead on the Jordan curve `L`, a disc in
`V` of which the curve is a diameter: the curve is the real line there, the upper half disc lies
inside the curve and the lower one outside, and the boundary of the bead runs anticlockwise. -/
structure IsBead (L V : Set ℂ) (e : ℂ ≃ₜ ℂ) : Prop where
  mem : ∀ w, ‖w‖ ≤ 1 → e w ∈ V
  mem_iff : ∀ w, ‖w‖ ≤ 1 → (e w ∈ L ↔ w.im = 0)
  mem_inside : ∀ w, ‖w‖ ≤ 1 → 0 < w.im → e w ∈ inside L
  mem_outside : ∀ w, ‖w‖ ≤ 1 → w.im < 0 → e w ∈ outside L
  isAnticlockwise : IsAnticlockwise fun t => e t

/-- A Jordan curve that meets an open subset of the open unit disc carries a bead there. -/
theorem IsJordanCurve.exists_isBead (hL : IsJordanCurve L) (hV : IsOpen V) (hLV : (L ∩ V).Nonempty)
    (hVb : V ⊆ ball 0 1) : ∃ e, IsBead L V e := by
  obtain ⟨Ω, m, a, ha, hΩ, h⟩ := hL.exists_homeomorph_diameter hV hLV
  have hfix : ∀ {x}, x ∈ V → Ω.symm x ∈ V := fun {x} hx => by
    by_contra hn
    have := hΩ _ hn
    rw [Ω.apply_symm_apply] at this
    exact hn (this ▸ hx)
  have himg : ∀ (S : Set ℂ) x, Ω.symm x ∈ S ↔ x ∈ Ω '' S := fun S x => by
    rw [Ω.image_eq_preimage_symm, mem_preimage]
  refine ⟨((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft m)).trans Ω.symm,
    fun w hw => hfix (h w hw).1, fun w hw => (himg _ _).trans (h w hw).2.1, fun w hw h0 => ?_,
    fun w hw h0 => ?_, ?_⟩
  · have := (h w hw).2.2.1 h0
    rw [inside_image] at this
    exact (himg _ _).2 this
  · have hout := (h w hw).2.2.2 h0
    refine (mem_inside_or_mem_outside fun hJ => hout.1 ((himg _ _).1 hJ)).resolve_left fun hin => ?_
    have := (himg _ _).1 hin
    rw [← inside_image] at this
    exact disjoint_left.1 (disjoint_inside_outside _) this hout
  · have hma : ‖m‖ + ‖a‖ < 1 := by
      obtain ⟨u, hu⟩ : ∃ u : Circle, m = (‖m‖ : ℝ) * u :=
        ⟨Circle.exp m.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
      have hw : ‖(‖a‖ : ℝ) * (u : ℂ) / a‖ ≤ 1 := by
        rw [norm_div, norm_ofReal_mul_circle (norm_nonneg a), div_self (norm_ne_zero_iff.2 ha)]
      have := mem_ball_zero_iff.1 (hVb (h _ hw).1)
      rw [mul_div_cancel₀ _ ha] at this
      conv_lhs at this => rw [hu, ← add_mul, ← Complex.ofReal_add]
      rwa [norm_ofReal_mul_circle (by positivity)] at this
    refine (isAnticlockwise_circle ha hma).comp fun z hz =>
      Ω.symm_apply_eq.2 (hΩ z fun h => ?_).symm
    exact hz.not_gt (mem_ball_zero_iff.1 (hVb h))

/-- A Jordan curve without the inner points of a bead is an arc between the two ends of the
diameter. -/
theorem IsBead.isArc_diff (h : IsBead L V e) (hL : IsJordanCurve L) :
    IsArc (L \ e '' ball 0 1) (e 1) (e (-1)) := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hκ : IsArc (e '' segment ℝ (-1) 1) (e (-1)) (e 1) :=
    (isArc_segment hne).image e.continuous.continuousOn e.injective.injOn
  have hκL : e '' segment ℝ (-1) 1 ⊆ L := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h0, h1⟩ := (mem_segment_neg_one_one w).1 hw
    exact (h.mem_iff w h1).2 h0
  obtain ⟨B, hB, hun, hint⟩ := hL.exists_arc_compl hκ hκL
  have : L \ e '' ball 0 1 = B := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases (hun.symm ▸ hz : z ∈ e '' segment ℝ (-1) 1 ∪ B) with ⟨w, hw, rfl⟩ | hzB
      · obtain ⟨h0, h1⟩ := (mem_segment_neg_one_one w).1 hw
        have h1 : ‖w‖ = 1 := h1.eq_of_not_lt fun h =>
          hzb (mem_image_of_mem e (mem_ball_zero_iff.2 h))
        have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
        rw [hwr, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h1
        rcases h1 with h1 | h1
        · rw [hwr, h1, Complex.ofReal_one]
          exact hB.right_mem
        · rw [hwr, h1, Complex.ofReal_neg, Complex.ofReal_one]
          exact hB.left_mem
      · exact hzB
    · intro hz
      refine ⟨hun ▸ Or.inr hz, ?_⟩
      rintro ⟨w, hw, rfl⟩
      have hw1 := mem_ball_zero_iff.1 hw
      have : e w ∈ e '' segment ℝ (-1) 1 ∩ B := ⟨mem_image_of_mem e ((mem_segment_neg_one_one w).2
        ⟨(h.mem_iff w hw1.le).1 (hun ▸ Or.inr hz), hw1.le⟩), hz⟩
      rw [hint] at this
      rcases this with h | h <;> rw [e.injective h] at hw1 <;> norm_num at hw1
  rw [this]
  exact hB.symm

/-- Taking the inner points of a bead away from a set that contains both halves of the bead, but no
point of the curve, does not disconnect any two of the other points. -/
theorem IsBead.mem_connectedComponentIn_diff (h : IsBead L V e) {S : Set ℂ} (hS : Disjoint S L)
    (hb : e '' closedBall 0 1 \ L ⊆ S) {x y : ℂ} (hx : x ∈ S \ e '' ball 0 1)
    (hy : y ∉ e '' ball 0 1) (hxy : y ∈ connectedComponentIn S x) :
    y ∈ connectedComponentIn (S \ e '' ball 0 1) x := by
  -- the bead is pushed to its boundary along the radii
  set π : ℂ → ℂ := fun z => e (((min 1 ‖e.symm z‖)⁻¹ : ℝ) * e.symm z) with hπ
  have hball : ∀ {z}, z ∉ e '' ball 0 1 ↔ 1 ≤ ‖e.symm z‖ := fun {z} => by
    rw [e.image_eq_preimage_symm, mem_preimage, mem_ball_zero_iff, not_lt]
  have hfix : ∀ {z}, z ∉ e '' ball 0 1 → π z = z := fun {z} hz => by
    simp only [hπ]
    rw [min_eq_left (hball.1 hz), inv_one, Complex.ofReal_one, one_mul, e.apply_symm_apply]
  have hne : ∀ {z}, z ∈ S → e.symm z ≠ 0 := fun {z} hz h0 => by
    refine disjoint_left.1 hS hz ?_
    have := (h.mem_iff 0 (by simp)).2 rfl
    rwa [← h0, e.apply_symm_apply] at this
  have hc : ContinuousOn π S := by
    refine e.continuous.comp_continuousOn (ContinuousOn.mul ?_ e.symm.continuous.continuousOn)
    refine Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_)
    exact (lt_min one_pos (norm_pos_iff.2 (hne hz))).ne'
  have hmaps : MapsTo π S (S \ e '' ball 0 1) := by
    intro z hz
    by_cases hzb : z ∈ e '' ball 0 1
    · obtain ⟨w, hw, rfl⟩ := hzb
      have hw1 := mem_ball_zero_iff.1 hw
      have hw0 : w ≠ 0 := by simpa using hne hz
      have hn : ‖((‖w‖⁻¹ : ℝ) : ℂ) * w‖ = 1 := by
        rw [norm_mul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      have e1 : π (e w) = e (((‖w‖⁻¹ : ℝ) : ℂ) * w) := by
        simp only [hπ, e.symm_apply_apply, min_eq_right hw1.le]
      rw [e1]
      refine ⟨hb ⟨mem_image_of_mem e (mem_closedBall_zero_iff.2 hn.le), fun hL => ?_⟩, ?_⟩
      · have := (h.mem_iff _ hn.le).1 hL
        rw [Complex.im_ofReal_mul, mul_eq_zero] at this
        exact disjoint_left.1 hS hz ((h.mem_iff w hw1.le).2
          (this.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hw0))))
      · rw [hball, e.symm_apply_apply, hn]
    · rw [hfix hzb]
      exact ⟨hz, hzb⟩
  have hC : connectedComponentIn S x ⊆ S := connectedComponentIn_subset S x
  refine (isPreconnected_connectedComponentIn.image π (hc.mono hC)).subset_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx.1, hfix hx.2⟩ ?_ ⟨y, hxy, hfix hy⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hmaps (hC hz)

end Jordan
