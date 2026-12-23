/-
The coupons at the ends of the long boxes along a closed component.
-/
import Canon.Lemmas.Kirby.DiskValue.SlideBoxes

/-!
# The coupons at the ends of long boxes

At both ends of a long box the ribbon splits into two at a coupon.

## Main results

* `Kirby.DiskValue.IsBoxed.exists_couponBox`: the coupon is a differentiable rectangle that rises in
  space.
-/

open Set Filter RibbonGraphB FurtherNotions.KirbyCable
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

variable {ι : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool}
  {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ} {ψ : Fin (n + 1) → ℝ → ℝ} {L : Set (ℝ × ℝ × ℝ)} {ε : ℝ}
  {θ : Fin (n + 1) → ℝ → ℝ}

/-- **The coupon at an end of a long box** is a differentiable rectangle that rises in space. -/
theorem IsBoxed.exists_couponBox (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ)
    (hΩ : ∀ l, ContDiff ℝ ∞ (Ω l))
    (hlevel : ∀ l, ∃ h r : ℝ, 0 < r ∧ ∀ x, (Ω l x).2.2 = h + r * x.2.2) (k : Fin (n + 1))
    (e : Bool) :
    ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ f ∧
      (G ∘ A ∘ tubeCoord (θ k) ε) ∘ couponBox (dir (crossingAt (k, e))) (1 / 8, 7 / 8)
        (if e then (4 / 5, 14 / 15) else (1 / 15, 1 / 5)) = unitSquare.domRestrict f ∧
      ∀ q ∈ unitSquare, 0 < (fderiv ℝ f q (0, 1)).2.2 := by
  generalize hc : crossingAt (k, e) = c
  have hd : xor e (xor e (dir c)) = dir c := by cases e <;> simp
  have h1 := endMap_comp_couponBox e (xor e (dir c)) (y c) (2 * ε * μ c) (ε * β (i c))
  rw [hd] at h1
  obtain ⟨h, r, hr, hh⟩ := hlevel (i c)
  let s := endStrip (dir c) (y c) (2 * ε * μ c)
  let f : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => sideChart Ω (i c, xor e (dir c))
    (1 / 2, s.1 + q.1 * (s.2 - s.1), 1 / 3 + q.2 * (2 / 3 - 1 / 3))
  have hf : Differentiable ℝ f := by
    refine ((hΩ (i c)).differentiable (by simp)).comp ?_
    fun_prop
  refine ⟨f, hf, funext fun q => ?_, fun q _ => ?_⟩
  · have h2 : couponBox (dir c) (1 / 8, 7 / 8)
        (if e then (4 / 5, 14 / 15) else (1 / 15, 1 / 5)) q ∈ endPart e := by
      obtain ⟨⟨a, b⟩, ⟨h3, h4⟩, h5, h6⟩ := q
      dsimp only at h3 h4 h5 h6
      cases e <;> cases dir c <;>
        simp only [couponBox, endPart, outward, level, domRestrict_apply, mem_ofPred_eq, mem_Icc,
          Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, Bool.not_true,
          Bool.not_false, if_true, if_false, Bool.false_eq_true] <;>
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩ <;> linarith
    have h3 := (hb.eventuallyEq (k, e) _ h2).eq_of_nhds
    rw [hc] at h3
    refine h3.trans ?_
    have h4 := congrFun h1 q
    rw [Function.comp_apply] at h4 ⊢
    rw [h4]
    rfl
  · have h2 : (fun q => (f q).2.2) = fun q : ℝ × ℝ =>
        h + r * ((1 / 3 + 2 * level (xor e (dir c))) / 3) + r / 9 * q.2 := funext fun q => by
      simp only [f, sideChart, hh]
      ring
    have h3 := (hf q).hasFDerivAt.snd.snd
    rw [h2] at h3
    have h4 := h3.unique ((hasFDerivAt_snd.const_mul (r / 9)).const_add _)
    have h5 : (fderiv ℝ f q (0, 1)).2.2 = r / 9 * 1 := DFunLike.congr_fun h4 ((0 : ℝ), (1 : ℝ))
    rw [h5]
    positivity

end Kirby.DiskValue

end
