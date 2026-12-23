/-
A box folded in two, in which parallel lines are nested arches.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.ArchValue
import Canon.Lemmas.FurtherNotions.KirbyCable.Lines
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedShell

/-!
# The folded box

A long box with two coupons is folded in two, upwards or downwards, so that the coupons stand side
by side in one half of the cube.  The lines between them are nested arches in the other half.

## Main definitions

* `FurtherNotions.KirbyCable.IsFold`: the properties of a folded box.

## Main results

* `FurtherNotions.KirbyCable.IsFold.turned`: a half turn of the cube exchanges the two kinds.
-/

open Set RibbonGraphB
open FurtherNotions.KirbyValue (contDiff_halfTurn fderiv_halfTurn halfTurn halfTurn_halfTurn)
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The place `y` in the left half of the cube, or its mirror image in the right half. -/
def side (c : Bool) (y : ℝ) : ℝ :=
  if c then 1 - y else y

/-- The place in the strip `x` of the line of the long box over the place `y` of the left row. -/
def place (x : ℝ × ℝ) (y : ℝ) : ℝ :=
  x.1 + (4 * y - 1 / 2) * (x.2 - x.1)

/-- The map `Λ` folds the cube over a long box with the strip `x` across it and two coupons.  The
half of the cube at the face `top` contains two rows, on the left and on the right.  The row on the
side `c` lies in the strip at the heights `H c`, with its middle third over the heights in `u c` of
a coupon.  Over the place `y` of the left row runs the arch `γ y` in the other half of the cube; in
the long box it is a vertical line with the heights `ψ y`. -/
structure IsFold (top : Bool) (x : ℝ × ℝ) (u : Bool → ℝ × ℝ) (Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (H : Bool → ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ × ℝ) (ψ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Λ
  injOn : InjOn Λ (Icc 0 1)
  mem : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Λ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1
  det_pos : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < det3 (fderiv ℝ Λ q (1, 0, 0)) (fderiv ℝ Λ q (0, 1, 0)) (fderiv ℝ Λ q (0, 0, 1))
  depth : KeepsDepth Λ
  differentiable_height : ∀ c, Differentiable ℝ (H c)
  deriv_height : ∀ c z, 0 < outward (!c) * deriv (H c) z
  strip : ∀ c, ∀ y ∈ Icc (1 / 8 : ℝ) (3 / 8), ∀ z ∈ Icc (0 : ℝ) 1,
    Λ (squeeze top (1 / 2, side c y, z)) = (1 / 2, place x y, H c z)
  coupon : ∀ c, ∀ z ∈ Icc (0 : ℝ) 1, H c (1 / 3 + z * (2 / 3 - 1 / 3)) =
    if c then (u c).2 - z * ((u c).2 - (u c).1) else (u c).1 + z * ((u c).2 - (u c).1)
  height_level : ∀ c, H c (level top) = level (c ^^ top)
  isArch : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), IsArch top (γ y)
  contDiff_arch : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ContDiff ℝ ∞ (γ y)
  arch_fst : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t, (γ y t).1 = 1 / 2
  arch_mem : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t ∈ Ioo (0 : ℝ) 1, γ y t ∈ openCube
  arch_level : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ e,
    γ y (level e) = (1 / 2, side e y, level top) ∧ ∀ᶠ t in 𝓝 (level e), (γ y t).2.1 = side e y
  arch_eq : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t ∈ Icc (0 : ℝ) 1,
    Λ (squeeze (!top) (γ y t)) = (1 / 2, place x y, ψ y t)
  differentiable_along : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), Differentiable ℝ (ψ y)
  deriv_along : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t, 0 < outward (!top) * deriv (ψ y) t
  along_level : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ e, ψ y (level e) = H e (level (!top))

/-- The half turn takes the cube to itself. -/
theorem halfTurn_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    halfTurn q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  ⟨⟨hq.1.1, sub_nonneg.2 hq.2.2.1, sub_nonneg.2 hq.2.2.2⟩,
    hq.2.1, sub_le_self _ hq.1.2.1, sub_le_self _ hq.1.2.2⟩

/-- The half turn exchanges the two faces at the heights `0` and `1`. -/
theorem one_sub_level (e : Bool) : 1 - level e = level !e := by
  cases e <;> simp [level]

/-- The half turn exchanges a place and its mirror image. -/
theorem one_sub_side (e : Bool) (y : ℝ) : 1 - side e y = side (!e) y := by
  cases e <;> simp [side]

/-- The half turn keeps the orientation. -/
theorem det3_comp_halfTurn {Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΛ : Differentiable ℝ Λ) (q : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (Λ ∘ halfTurn) q (1, 0, 0)) (fderiv ℝ (Λ ∘ halfTurn) q (0, 1, 0))
        (fderiv ℝ (Λ ∘ halfTurn) q (0, 0, 1)) =
      det3 (fderiv ℝ Λ (halfTurn q) (1, 0, 0)) (fderiv ℝ Λ (halfTurn q) (0, 1, 0))
        (fderiv ℝ Λ (halfTurn q) (0, 0, 1)) := by
  have h : ∀ v, fderiv ℝ (Λ ∘ halfTurn) q v = fderiv ℝ Λ (halfTurn q) (v.1, -v.2.1, -v.2.2) :=
    fun v => by
      rw [fderiv_comp q (hΛ _) (contDiff_halfTurn.differentiable (by simp) q),
        ContinuousLinearMap.comp_apply, fderiv_halfTurn]
  have h1 : ((0 : ℝ), -(1 : ℝ), -(0 : ℝ)) = -(0, 1, 0) := by simp
  have h2 : ((0 : ℝ), -(0 : ℝ), -(1 : ℝ)) = -(0, 0, 1) := by simp
  rw [h, h, h, h1, h2, map_neg, map_neg]
  simp [det3]

/-- A half turn makes a box that is folded upwards one that is folded downwards. -/
theorem IsFold.turned {x : ℝ × ℝ} {u : Bool → ℝ × ℝ} {Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {H : Bool → ℝ → ℝ} {γ : ℝ → ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ → ℝ} (h : IsFold false x u Λ H γ ψ) :
    IsFold true x (fun c => u !c) (Λ ∘ halfTurn) (fun c z => H (!c) (1 - z))
      (fun y t => halfTurn (γ y (1 - t))) fun y t => ψ y (1 - t) where
  contDiff := h.contDiff.comp contDiff_halfTurn
  injOn q hq q' hq' e := by
    have := congrArg halfTurn (h.injOn (halfTurn_mem hq) (halfTurn_mem hq') e)
    rwa [halfTurn_halfTurn, halfTurn_halfTurn] at this
  mem q hq := h.mem _ (halfTurn_mem hq)
  det_pos q hq := by
    rw [det3_comp_halfTurn (h.contDiff.differentiable (by simp))]
    exact h.det_pos _ (halfTurn_mem hq)
  depth := h.depth.comp fun d q => rfl
  differentiable_height c z :=
    ((h.differentiable_height _ _).hasDerivAt.comp_const_sub 1 z).differentiableAt
  deriv_height c z := by
    rw [((h.differentiable_height _ _).hasDerivAt.comp_const_sub 1 z).deriv, mul_neg, ← neg_mul,
      ← outward_not]
    exact h.deriv_height _ _
  strip c y hy z hz := by
    rw [← h.strip (!c) y hy (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩]
    refine congrArg Λ (Prod.ext rfl (Prod.ext (one_sub_side c y) ?_))
    simp [halfTurn, squeeze, level]
    ring
  coupon c z hz := by
    rw [show 1 - (1 / 3 + z * (2 / 3 - 1 / 3)) = 1 / 3 + (1 - z) * (2 / 3 - 1 / 3) by ring,
      h.coupon (!c) (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩]
    cases c <;> simp <;> ring
  height_level c := by
    rw [one_sub_level]
    exact (h.height_level _).trans (by cases c <;> rfl)
  isArch y hy := (h.isArch y hy).halfTurn ((h.contDiff_arch y hy).differentiable (by simp))
  contDiff_arch y hy := contDiff_halfTurn.comp ((h.contDiff_arch y hy).comp (by fun_prop))
  arch_fst y hy t := h.arch_fst y hy _
  arch_mem y hy t ht := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.arch_mem y hy (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨⟨h1, sub_pos.2 h2.2, sub_lt_self 1 h2.1⟩, sub_pos.2 h3.2, sub_lt_self 1 h3.1⟩
  arch_level y hy e := by
    obtain ⟨h1, h2⟩ := h.arch_level y hy !e
    rw [one_sub_level, h1]
    refine ⟨Prod.ext rfl (Prod.ext ?_ (one_sub_level false)), ?_⟩
    · exact (one_sub_side _ _).trans (by rw [Bool.not_not])
    · have h3 : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝 (level e)) (𝓝 (level !e)) := by
        rw [← one_sub_level]
        exact (continuous_const.sub continuous_id).tendsto _
      filter_upwards [h3.eventually h2] with t ht
      exact (congrArg (1 - ·) ht).trans ((one_sub_side _ _).trans (by rw [Bool.not_not]))
  arch_eq y hy t ht := by
    rw [← h.arch_eq y hy (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    refine congrArg Λ (Prod.ext rfl (Prod.ext (sub_sub_cancel _ _) ?_))
    simp [halfTurn, squeeze, level]
    ring
  differentiable_along y hy t :=
    ((h.differentiable_along y hy _).hasDerivAt.comp_const_sub 1 t).differentiableAt
  deriv_along y hy t := by
    rw [((h.differentiable_along y hy _).hasDerivAt.comp_const_sub 1 t).deriv, mul_neg, ← neg_mul,
      ← outward_not]
    exact h.deriv_along y hy _
  along_level y hy e := by
    rw [one_sub_level, h.along_level y hy, one_sub_level]
    rfl

end FurtherNotions.KirbyCable

end
