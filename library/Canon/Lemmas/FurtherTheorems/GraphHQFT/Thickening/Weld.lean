/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcPair

/-!
# The coordinates of an arc near its end on a coupon

Near an attached end the box of an arc continues that of the coupon.  The change of the coordinates
is an affine map that carries the layer of the arc beyond the base of the coupon.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.weld`: the change of coordinates.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_unweld`: its inverse.
-/

open Set Filter Function Topology RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (joint)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The coordinates in the box of a coupon of a point in the box of the `i`-th of `n` arcs on its
base `top`, near the end `e` of this arc. -/
def weld (n i : ℕ) (e top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  joint n i e top p.1 (p.2.1 - level e) p.2.2

variable {n : ℕ} (i : Fin n) (e top : Bool)

theorem weld_height (p : ℝ × ℝ × ℝ) : (weld n i e top p).2.2 = p.2.2 := by
  unfold weld joint
  split_ifs <;> rfl

theorem exists_weld_eq :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ ∃ c, ∀ p, weld n i e top p = diag a b 1 p + c := by
  have hn : (0 : ℝ) < 4 * n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    linarith
  by_cases h : e = top
  · refine ⟨-(4 * (n : ℝ) - 1)⁻¹, -3, by simpa using hn.ne', by norm_num,
      ((4 * (i : ℝ) + 2) / (4 * n - 1), level top + 3 * level e, 0), fun p => ?_⟩
    simp only [weld, joint, if_pos h, portPlace, diag_apply, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by field_simp; ring, by ring, by ring⟩
  · refine ⟨(4 * (n : ℝ) - 1)⁻¹, 3, by simpa using hn.ne', by norm_num,
      ((4 * (i : ℝ) + 1) / (4 * n - 1), level top - 3 * level e, 0), fun p => ?_⟩
    simp only [weld, joint, if_neg h, portPlace, diag_apply, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by field_simp; ring, by ring, by ring⟩

/-- **The inverse change of coordinates.**  Derivatives that scale the coordinates are the same in
both coordinates. -/
theorem exists_unweld : ∃ V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous V ∧ Continuous (weld n i e top) ∧
    (∀ p, weld n i e top (V p) = p) ∧ (∀ p, V (weld n i e top p) = p) ∧ (∀ p, (V p).2.2 = p.2.2) ∧
    ∀ {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {b l : ℝ} {D D' : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ},
      HasStrictDerivWithinAt g (diag b 1 l) D' (weld n i e top p) → MapsTo (weld n i e top) D D' →
        p ∈ D → HasStrictDerivWithinAt (fun q => V (g (weld n i e top q))) (diag b 1 l) D p := by
  obtain ⟨a, b, ha, hb, c, hc⟩ := exists_weld_eq i e top
  have hz : c.2.2 = 0 := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hc 0)
    simpa [weld_height] using h.symm
  have hw : Continuous (weld n i e top) := by
    rw [funext hc]
    fun_prop
  refine ⟨fun q => diag a⁻¹ b⁻¹ 1 (q - c), by fun_prop, hw, fun p => ?_, fun p => ?_, fun p => ?_,
    fun {g b' l D D' p} hg hm hp => ?_⟩
  · rw [hc]
    simp [ha, hb, Prod.ext_iff]
  · rw [hc]
    simp [ha, hb]
  · simp [hz]
  · have h₁ : HasStrictDerivWithinAt (weld n i e top) (diag a b 1) D p :=
      (hasStrictDerivWithinAt_affine (diag a b 1) c).congr (Eventually.of_forall fun q => hc q)
    have h₂ := hg.comp h₁ hp (by filter_upwards [self_mem_nhdsWithin] with q hq using hm hq)
    have h₃ := (hasStrictDerivWithinAt_affine (diag a⁻¹ b⁻¹ 1) (-diag a⁻¹ b⁻¹ 1 c)
      (D := univ)).comp h₂ hp (Eventually.of_forall fun _ => mem_univ _)
    refine (congrArg (HasStrictDerivWithinAt _ · D p) (ContinuousLinearMap.ext fun v => ?_)).mpr
      (h₃.congr (Eventually.of_forall fun q => ?_))
    · simp only [ContinuousLinearMap.comp_apply, diag_apply, Prod.mk.injEq]
      exact ⟨by field_simp, by field_simp, by ring⟩
    · simp only [sub_eq_add_neg, map_add, map_neg]

/-- The layer of the arc lies beyond the base of the coupon. -/
theorem weld_mem_wall {p : ℝ × ℝ × ℝ} (hp : p ∈ layer) : weld n i e top p ∈ wall top := by
  obtain ⟨h₀, h₁⟩ := hp
  refine ⟨mem_univ _, ?_, mem_univ _⟩
  unfold weld joint
  cases e <;> cases top <;> simp [level] <;> linarith

theorem weld_mid (t : ℝ) : weld n i e top (mid t) = sheet (portPlace n i (1 / 2), level top +
    (if e = top then -3 else 3) * (t - level e)) := by
  unfold weld joint mid
  split_ifs <;> norm_num
  ring

/-- The distance from the square of the coupon. -/
theorem rim_weld_le {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    rim (shadow (weld n i e top p)) ≤ 3 * |p.2.1 - level e| := by
  have hp' : 1 - p.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hl : level top ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
  unfold weld joint
  split_ifs
  · refine (rim_le_dist (y := (portPlace n i (1 - p.1), level top))
      ⟨portPlace_mem i hp', hl⟩).trans ?_
    simp [Prod.dist_eq]
  · refine (rim_le_dist (y := (portPlace n i p.1, level top)) ⟨portPlace_mem i hp, hl⟩).trans ?_
    simp [Prod.dist_eq]

end FurtherTheorems.GraphHQFT.Thickening

end
