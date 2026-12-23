/-
A ribbon graph of the proofs that is not smooth.
-/
import Canon.Lemmas.Links2.Proofs.StrandFamily.Diagram

/-!
# Ribbon graphs with creases

The curves of the families with which the proofs move ribbon graphs need be differentiable only
once. Such a family can be a ribbon graph without drawing an official ribbon graph, whose ribbons
are smooth.  So a family has to be tame in `Published2.Links.StrandFamily.isRibbon_iff`.

## Main definition and result

* `Published2.Links.StrandFamily.creased`: a circle whose height is differentiable only once.
* `Published2.Links.StrandFamily.exists_isRibbon_not_isDrawn`: it is a ribbon graph of the proofs
  and no official one.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.StrandFamily

open Canon (TangleEnd CouponColour)
open Canon.Skein.RibbonLevel
open RibbonGraphB (Boundary Diagram)

section Crease

/-- The function `x ↦ x |x|` is differentiable. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine hasDerivAt_iff_tendsto_slope.2 ?_
    have h1 : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 (2 * |0|)) := by
      have h2 := (continuous_abs (G := ℝ)).tendsto 0
      simp only [abs_zero, mul_zero] at h2 ⊢
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [slope, inv_mul_cancel_left₀ (show y ≠ 0 from hy)]
  · refine ((hasDerivAt_id x).mul (hasDerivAt_abs hx)).congr_deriv ?_
    rcases hx.lt_or_gt with h | h <;> simp [h, abs_of_neg, abs_of_pos] <;> ring

variable {V : Type u} (Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v) (a : V)

/-- One circle, of a given colour. -/
def oneCircle : Strands V Coupon where
  numLoops := 1
  numEdges := 0
  numCoupons := 0
  numBottom := 0
  numTop := 0
  label c := c.elim0
  bottom j := j.elim0
  top j := j.elim0
  loopColour _ := a
  edgeColour i := i.elim0
  tail := Equiv.equivOfIsEmpty _ _
  head := Equiv.equivOfIsEmpty _ _
  colour_tail i := i.elim0
  colour_head i := i.elim0

/-- A circle of space whose height is differentiable only once. -/
def creased (t : ℝ) : Point :=
  !₂[Real.cos (2 * Real.pi * t) / 2, Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)| / 2,
    Real.sin (2 * Real.pi * t) / 2]

/-- The velocity of the creased circle. -/
def creasedSpeed (t : ℝ) : Point :=
  !₂[-(Real.pi * Real.sin (2 * Real.pi * t)),
    2 * Real.pi * (|Real.sin (2 * Real.pi * t)| * Real.cos (2 * Real.pi * t)),
    Real.pi * Real.cos (2 * Real.pi * t)]

/-- The creased circle has a velocity. -/
theorem hasDerivAt_creased (t : ℝ) : HasDerivAt creased (creasedSpeed t) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 := h0.cos
  have h2 := h0.sin
  have h3 := (hasDerivAt_mul_abs _).comp t h2
  have h4 : HasDerivAt (fun t i => creased t i) (fun i => creasedSpeed t i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (h1.div_const 2).congr_deriv (by simp [creasedSpeed]; ring)
    · exact (h3.div_const 2).congr_deriv (by simp [creasedSpeed]; ring)
    · exact (h2.div_const 2).congr_deriv (by simp [creasedSpeed]; ring)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h4

/-- The velocity of the creased circle is continuous. -/
theorem continuous_creasedSpeed : Continuous creasedSpeed := by
  unfold creasedSpeed
  fun_prop

/-- The creased circle with vertical framing vectors, at rest. -/
def creasedFamily : (oneCircle Coupon a).Family where
  loop _ p := (creased p.2, !₂[0, 1, 0])
  edge i := i.elim0
  coupon c := c.elim0
  bottom j := j.elim0
  top j := j.elim0
  continuous_loop _ := ((continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_creased t).continuousAt).comp continuous_snd).prodMk continuous_const
  differentiable_loop _ _ t := (hasDerivAt_creased t).differentiableAt
  continuous_deriv_loop _ := by
    simp only [(hasDerivAt_creased _).deriv]
    exact continuous_creasedSpeed.comp continuous_snd
  periodic _ _ t := by
    have h1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    simp [creased, h1]
  continuous_edge i := i.elim0
  differentiable_edge i := i.elim0
  continuous_deriv_edge i := i.elim0
  continuous_coupon c := c.elim0

/-- The creased circle is a ribbon graph. -/
theorem isRibbon_creasedFamily (s : ℝ) : (creasedFamily Coupon a).IsRibbon s where
  edge_zero i := i.elim0
  edge_one i := i.elim0
  independent e t _ := by
    rcases e with i | i
    · have h1 : (creasedFamily Coupon a).velocity (.inl i) s t = creasedSpeed t :=
        (hasDerivAt_creased t).deriv
      rw [h1, LinearIndependent.pair_iff]
      intro x y hxy
      have e0 := congrArg (fun z : Point => z 0) hxy
      have e1 := congrArg (fun z : Point => z 1) hxy
      have e2 := congrArg (fun z : Point => z 2) hxy
      simp [creasedFamily, Strands.Family.curve, creasedSpeed, Real.pi_ne_zero] at e0 e1 e2
      have h2 : x = 0 := by
        rcases e0 with h | h
        · exact h
        · exact e2.resolve_right fun h' => by
            have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
            simp [h, h'] at this
      subst h2
      exact ⟨rfl, by simpa using e1⟩
    · exact i.elim0
  embedded e e' t ht t' ht' he := by
    rcases e with i | i
    swap
    · exact i.elim0
    rcases e' with j | j
    swap
    · exact j.elim0
    refine .inl ⟨congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i j), ?_⟩
    have e0 := congrArg (fun z : Point => z 0) he
    have e2 := congrArg (fun z : Point => z 2) he
    simp [creasedFamily, Strands.Family.curve, creased] at e0 e2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e0 e2)
    have h1 : t - t' = k := by
      have : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have ht : t ∈ Ico (0 : ℝ) 1 := ht
    have ht' : t' ∈ Ico (0 : ℝ) 1 := ht'
    have h2 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h3 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    obtain rfl : k = 0 := by
      have h2' : k < 1 := by exact_mod_cast h2
      have h3' : -1 < k := by exact_mod_cast h3
      omega
    simpa [sub_eq_zero] using h1
  loop_ne_coupon _ _ c := c.elim0
  edge_ne_coupon i := i.elim0
  coupon_injective c := c.elim0
  isLevel_bottom := ⟨fun j => j.elim0, fun j => j.elim0⟩
  isLevel_top := ⟨fun j => j.elim0, fun j => j.elim0⟩
  loop_mem i t := by
    have h1 := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
    have h2 := Real.abs_sin_le_one (2 * Real.pi * t)
    have h3 := abs_nonneg (Real.sin (2 * Real.pi * t))
    simp only [creasedFamily, creased]
    constructor <;> simp <;> nlinarith
  edge_mem i := i.elim0
  coupon_mem c := c.elim0
  outward_bottom c := c.elim0
  outward_top c := c.elim0
  outward_start i := i.elim0
  outward_finish j := j.elim0
  order_bottom c := c.elim0
  order_top c := c.elim0

/-- The height of the creased circle is not smooth. -/
theorem not_contDiff_creased : ¬ContDiff ℝ ∞ fun t => creased t 1 := by
  intro h
  have h1 : deriv (fun t => creased t 1) = fun t =>
      2 * Real.pi * (|Real.sin (2 * Real.pi * t)| * Real.cos (2 * Real.pi * t)) := by
    funext t
    exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_creased t)).deriv
  have h2 := ((contDiff_infty_iff_deriv.1 h).2.differentiable (by simp) 0).hasDerivAt
  rw [h1] at h2
  have h0 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  have h3 : HasDerivAt (fun t => 2 * Real.pi *
      (Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))) (2 * Real.pi * (2 * Real.pi)) 0 :=
    ((h0.sin.mul h0.cos).const_mul _).congr_deriv (by simp)
  have hp := Real.pi_pos
  have h4 := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) 0 (by simp)).eq_deriv _
    h2.hasDerivWithinAt (h3.hasDerivWithinAt.congr (fun t ht => by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1])
        (by nlinarith [ht.2]))]) (by simp))
  have h5 := (uniqueDiffOn_Icc (by norm_num : (-1 / 2 : ℝ) < 0) 0 (by norm_num)).eq_deriv _
    h2.hasDerivWithinAt (h3.neg.hasDerivWithinAt.congr (fun t ht => by
      rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [ht.2])
        (by nlinarith [ht.1]))]
      simp) (by simp))
  have h6 := h4.symm.trans h5
  nlinarith [mul_pos hp hp]

end Crease

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Ribbon graphs of the proofs need not be smooth**: there is a family that is a ribbon graph at
all times, but whose curves are never the ribbons of an official ribbon graph in the cube. -/
theorem exists_isRibbon_not_isDrawn : ∃ (K : Strands V (CouponColour V)) (F : K.Family),
    ∀ s, F.IsRibbon s ∧ ∀ (δ r : ℝ) (n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ → ℝ × ℝ × ℝ)
      (A B : Boundary V) (D : Diagram A B), ¬IsDrawn F δ r s n D := by
  refine ⟨_, creasedFamily _ (𝟙_ V), fun s => ⟨isRibbon_creasedFamily _ _ s,
    fun δ r n A B D hD => not_contDiff_creased ?_⟩⟩
  obtain ⟨i⟩ : Nonempty (Fin (oneCircle (CouponColour V) (𝟙_ V)).numLoops) := ⟨(0 : Fin 1)⟩
  have h1 := hD.explicit.strand_contDiff (finSumFinEquiv (.inl i))
  rw [show hD.explicit.strand (finSumFinEquiv (.inl i)) =
    place (creasedFamily _ (𝟙_ V)) s (.inl i) from funext fun t => hD.strand_eq (.inl i) t] at h1
  have h2 : (fun t => creased t 1) =
      fun t => 2 * (place (creasedFamily (CouponColour V) (𝟙_ V)) s (.inl i) t).2.2 - 1 := by
    funext t
    simp [place, RibbonSkein.OtherBridge.slabInv, Strands.Family.curve, creasedFamily]
    ring
  rw [h2]
  exact (contDiff_const.mul h1.snd.snd).sub contDiff_const

end Published2.Links.StrandFamily
