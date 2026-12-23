/-
Coordinates of the disc in which a strand and a further pair are three points of the axis.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.BornBand
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Strands
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Analysis.Complex.Convex

/-!
# The coordinates of a strand and a pair

For a strand `a` there are coordinates of the disc, defined on the whole plane and missing the
other strands of its component, which take `-1` to `a`, the segment `[0, 1]` along the born arc
with the new strand directed like `a` at `1`, and which have the orientation of the direction of
`a`.

## Main definitions and results

* `Lasagna.TwistModel.IsPairChart a Φ`: such coordinates.
* `Lasagna.TwistModel.exists_isPairChart`: they exist.
-/

open scoped ContDiff Topology
open Set Function Metric

noncomputable section

namespace Lasagna.TwistModel

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Coordinates of the disc about a strand and a further pair. -/
structure IsPairChart (a : Strand k) (Φ : ℂ → ℂ) : Prop where
  /-- They are smooth. -/
  contDiff : ContDiff ℝ ∞ Φ
  /-- They are coordinates. -/
  injective : Injective Φ
  /-- Their differential is bijective, of the orientation of the direction of `a`. -/
  det_pos : ∀ z, 0 < a.direction * (fderiv ℝ Φ z).det
  /-- They stay in the open disc. -/
  norm_lt : ∀ z, ‖Φ z‖ < 1
  /-- They miss the other strands. -/
  ne_point : ∀ z (b : Strand k), b.1 = a.1 → b ≠ a → Φ z ≠ b.point
  /-- The strand is at `-1`. -/
  apply_neg_one : Φ (-1) = a.point
  /-- The segment runs along the born arc. -/
  apply_ofReal : ∀ x ∈ Icc (0 : ℝ) 1, Φ x = bornArc k a.1 (pairArg a.direction x)
  /-- About the segment they are the polar coordinates. -/
  fderiv_ofReal : ∀ x ∈ Icc (0 : ℝ) 1,
    fderiv ℝ Φ (x : ℂ) = fderiv ℝ (pairCoord k a.1 a.direction) (x : ℂ)

/-- The coordinates exist. -/
theorem exists_isPairChart (a : Strand k) : ∃ Φ : ℂ → ℂ, IsPairChart a Φ := by
  classical
  set d := a.direction with hdd
  set P := pairCoord k a.1 d
  have hd : d = 1 ∨ d = -1 := a.direction_eq
  have hP : ContDiff ℝ ∞ P := contDiff_pairCoord
  let seg : Set ℂ := P '' ((↑) '' Icc (0 : ℝ) 1)
  let others : Set ℂ := Strand.point '' {b : Strand k | b.1 = a.1 ∧ b ≠ a}
  have hseg : IsCompact seg :=
    (isCompact_Icc.image Complex.continuous_ofReal).image hP.continuous
  have hK : IsClosed (seg ∪ others) :=
    hseg.isClosed.union ((toFinite _).image _).isClosed
  have haK : a.point ∉ seg ∪ others := by
    rintro (⟨z, -, h⟩ | ⟨b, ⟨hb, hne⟩, h⟩)
    · exact pairCoord_ne_point hd z rfl h
    · exact hne (Strand.point_injective hb h)
  have ha1 : ‖a.point‖ < 1 := by
    obtain ⟨j, x | x⟩ := a <;>
      simp [Strand.point, abs_of_pos (Strand.copyRadius_pos _), (copyRadius_mem _).2]
  obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1
    ((hK.isOpen_compl.inter isOpen_ball).mem_nhds
      (show a.point ∈ (seg ∪ others)ᶜ ∩ ball (0 : ℂ) 1 from ⟨haK, mem_ball_zero_iff.2 ha1⟩))
  let low : Set ℂ := ball (0 : ℂ) 1 ∩ {z | z.im < 0}
  let W : Set ℂ := low ∪ ball a.point ρ
  have hW : IsOpen W :=
    (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)).union isOpen_ball
  have him : a.point.im = 0 := by obtain ⟨j, x | x⟩ := a <;> simp [Strand.point]
  have hWc : IsPreconnected W := by
    have hz : a.point - ((ρ / 2 : ℝ) : ℂ) * Complex.I ∈ ball a.point ρ := by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg hρ.le zero_le_two)]
      exact half_lt_self hρ
    have hz' : a.point - ((ρ / 2 : ℝ) : ℂ) * Complex.I ∈ low :=
      ⟨(hρK hz).2, show (a.point - _).im < 0 by simp [him]; exact hρ⟩
    exact IsPreconnected.union _ hz' hz
      ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_lt 0)).isPreconnected
      (convex_ball _ _).isPreconnected
  have hWK : ∀ z ∈ seg ∪ others, z ∉ W := by
    rintro z hz (⟨-, hz'⟩ | hz')
    · rcases hz with ⟨-, ⟨x, hx, rfl⟩, rfl⟩ | ⟨b, -, rfl⟩
      · have hs := pairArg_mem_Icc (d := d) hd hx.1 hx.2
        have h0 : 0 ≤ (P x).im := by
          show 0 ≤ (pairCoord k a.1 d x).im
          rw [pairCoord_im, Complex.ofReal_re]
          exact mul_nonneg (by
              simpa using (pairScale_mem (k := k) (i := a.1) (d := d) (x : ℂ)).1.le)
            (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
              (mul_le_of_le_one_right Real.pi_pos.le hs.2))
        exact absurd hz' (not_lt.2 h0)
      · have : (b.point).im = 0 := by obtain ⟨j, x | x⟩ := b <;> simp [Strand.point]
        exact absurd (show b.point.im < 0 from hz') (by rw [this]; exact lt_irrefl 0)
    · exact (hρK hz').1 hz
  have hq : P (-1) ∈ W := by
    refine Or.inl ⟨mem_ball_zero_iff.2 (norm_pairCoord_lt _), ?_⟩
    show (pairCoord k a.1 d (-1)).im < 0
    rw [pairCoord_im]
    refine mul_neg_of_pos_of_neg (pairScale_mem _).1 ?_
    obtain ⟨s0, s1⟩ := pairArg_mem hd (-1)
    have ht : Real.arctan (2 * (-1 - 1 / 2)) < -(Real.pi / 4) := by
      rw [← Real.arctan_one, ← Real.arctan_neg]
      exact Real.arctan_strictMono (by norm_num)
    have ht' : 2 / Real.pi * Real.arctan (2 * (-1 - 1 / 2)) < -(1 / 2) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      linarith
    rw [show (-1 : ℂ).re = -1 by simp]
    rcases hd with h | h <;> rw [h] at s0 s1 ⊢ <;> unfold pairArg at s0 s1 ⊢
    · rw [show Real.pi * (1 / 2 - 1 * (2 / Real.pi) * Real.arctan (2 * (-1 - 1 / 2))) =
        Real.pi * (1 / 2 - 1 * (2 / Real.pi) * Real.arctan (2 * (-1 - 1 / 2)) - 2) + 2 * Real.pi by
          ring, Real.sin_add_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt
        (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.2 (s1.trans_le (by norm_num))))
        (by nlinarith [Real.pi_pos])
    · exact Real.sin_neg_of_neg_of_neg_pi_lt
        (mul_neg_of_pos_of_neg Real.pi_pos (by linarith))
        (by nlinarith [Real.pi_pos])
  obtain ⟨Θ, hΘ, hΘq⟩ := Manifold.exists_isSupportedFamily_apply_eq hW hWc hq
    (show a.point ∈ W from Or.inr (mem_ball_self hρ))
  obtain ⟨-, -, -, C, hC, hCW, hid⟩ := id hΘ
  have hfix : ∀ z ∈ seg ∪ others, Θ 1 z = z := fun z hz => hΘ.eq_of_notMem 1 (hWK z hz)
  refine ⟨fun z => Θ 1 (P z), (hΘ.contDiff 1).comp hP, (hΘ.bijective 1).1.comp
    (pairCoord_injective hd), fun z => ?_, fun z => ?_, fun z b hb hne h => ?_, hΘq,
    fun x hx => ?_, fun x hx => ?_⟩
  · have e : fderiv ℝ (fun z => Θ 1 (P z)) z =
        (fderiv ℝ (Θ 1) (P z)).comp (fderiv ℝ P z) :=
      fderiv_comp z ((hΘ.contDiff 1).differentiable (by simp) _) (hP.differentiable (by simp) z)
    rw [e, ContinuousLinearMap.det, show ((fderiv ℝ (Θ 1) (P z)).comp (fderiv ℝ P z) : ℂ →ₗ[ℝ] ℂ) =
      (fderiv ℝ (Θ 1) (P z) : ℂ →ₗ[ℝ] ℂ).comp (fderiv ℝ P z : ℂ →ₗ[ℝ] ℂ) from rfl,
      LinearMap.det_comp, mul_left_comm]
    exact mul_pos (hΘ.det_fderiv_pos 1 _) (mul_det_fderiv_pairCoord_pos hd z)
  · rcases em (P z ∈ W) with hz | hz
    · rcases hΘ.mapsTo 1 hz with h | h
      · exact mem_ball_zero_iff.1 h.1
      · exact mem_ball_zero_iff.1 (hρK h).2
    · show ‖Θ 1 (P z)‖ < 1
      rw [hΘ.eq_of_notMem 1 hz]
      exact norm_pairCoord_lt z
  · have hbK : b.point ∈ seg ∪ others := Or.inr ⟨b, ⟨hb, hne⟩, rfl⟩
    exact pairCoord_ne_point hd z hb ((hΘ.bijective 1).1 (h.trans (hfix _ hbK).symm))
  · show Θ 1 (P x) = _
    rw [hfix _ (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hx)))]
    exact pairCoord_ofReal hd hx.1 hx.2
  · have hnC : P x ∉ C := fun h =>
      hWK _ (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hx))) (hCW h)
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hP.continuous.continuousAt.preimage_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds hnC)] with y hy
    exact hid 1 _ hy

end Lasagna.TwistModel

end
