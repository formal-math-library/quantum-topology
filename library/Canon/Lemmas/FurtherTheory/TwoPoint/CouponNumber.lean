/-
The number on the coupons of arc balls over the scalars.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.ScalarTheory

/-!
# The number of arc balls

Over the scalars a filling is read by the product of the numbers on its coupons; for balls with
arcs this is the product of the numbers of the coupons on the arcs.

## Main results

* `FurtherTheory.TwoPoint.couponNumber_isArcBalls`: that product.
-/

open CategoryTheory MonoidalCategory DGGPR TensorCat ScalarPoint RibbonGraphB Set
open DefectTQFT DefectTQFT.FRS

noncomputable section

namespace FurtherTheory.TwoPoint

variable {q : Type} [Field q]

/-- The number of a family of arc balls is the product of its coupons. -/
theorem couponNumber_isArcBalls {S : DecoratedSurface (ScalarPoint q)} {J : Type} [Fintype J]
    {coord : S.surface.carrier → J × (ℝ × ℝ × ℝ)} {colour : J → Bool → ScalarPoint q}
    {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty S} (h : IsArcBalls coord colour coupon B) :
    ScalarTheory.couponNumber B = ∏ i, scalar (coupon i) := by
  obtain ⟨-, Ψ, -, hΨ, hr, -, -, -, -, δ, hδ, hc⟩ := h
  let R : J → unitSquare → J × (ℝ × ℝ × ℝ) := fun i q =>
    (i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2)))
  refine ScalarTheory.couponNumber_eq_of_coupons B hΨ _ (fun i => range (R i)) (fun i j h => ?_)
    (fun w hw => ?_) fun i => ?_
  · obtain ⟨q, hq⟩ := (congrFun h (R i ⟨(0, 0), by simp [unitSquare]⟩)).mp ⟨_, rfl⟩
    exact (congrArg Prod.fst hq).symm
  · rw [hc] at hw
    obtain ⟨i, hf, hs⟩ := hw
    refine ⟨i, by rw [← range_comp]; exact ScalarTheory.range_eq_of_isSameCoupon hs, ?_⟩
    rw [hf]
    rfl
  · have hmem : ∀ q, R i q ∈ range Ψ := fun q => by
      rw [hr]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      have h0 := hδ.1
      have h1' := hδ.2
      refine ⟨mem_univ _, ?_⟩
      show (δ * ((q : ℝ × ℝ).1 - 1 / 2)) ^ 2 + (0 : ℝ) ^ 2 +
        ((1 / 4) * (1 - 2 * (q : ℝ × ℝ).2)) ^ 2 ≤ 1
      have a : δ * ((q : ℝ × ℝ).1 - 1 / 2) ≤ 1 / 2 := by nlinarith
      have b : -(1 / 2) ≤ δ * ((q : ℝ × ℝ).1 - 1 / 2) := by nlinarith
      nlinarith
    choose w hw using hmem
    refine ⟨(w, Arrow.mk (coupon i)), ?_, by rw [← range_comp]; exact congrArg range (funext hw),
      rfl⟩
    rw [hc]
    exact ⟨i, rfl, Homeomorph.refl _, fun q => hw q, fun _ => ⟨Iff.rfl, Iff.rfl⟩,
      fun _ _ _ _ h => h⟩

end FurtherTheory.TwoPoint

end
