/-
The squares of the weights of coloured foams between webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeFit

/-!
# The squares of the weights

The Euler characteristics of the bichrome surfaces of a closed foam are even and add up under
stacking, as the curves of two colours in a web have Euler characteristic zero.  So up to a number
for each colouring of a web the square of a factor of a coloured foam is the product of the
differences of the variables raised to minus these Euler characteristics.

* `GlFoam.Colouring.squareWeight`: this product.
* `GlFoam.FoamBetween.squareWeight_stack`: it is multiplicative.
* `GlFoam.FoamBetween.webSquare`: the number of a colouring of a web, with
  `GlFoam.FoamBetween.lowerWeight_sq` and `GlFoam.FoamBetween.transferWeight_sq`.
-/

namespace GlFoam

open Triangulation

/-- The product over the pairs `i < j` of `xᵢ - xⱼ` raised to minus the Euler characteristic of
the bichrome surface. -/
noncomputable def Colouring.squareWeight {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) _
    (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-eulerChar F.vertex (c.bichrome p.1 p.2))

/-- The square weight does not vanish. -/
theorem Colouring.squareWeight_ne_zero {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) : c.squareWeight ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    zpow_ne_zero _ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne)

/-- The square of the weight of a colouring of a closed foam. -/
theorem Colouring.colourWeight_sq {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (hF : F.IsClosed) (c : Colouring N F) : c.colourWeight ^ 2 = c.squareWeight := by
  unfold colourWeight denominator squareWeight pigmentPairs
  rw [div_pow, ← Finset.prod_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  simp only [zpow_natCast, even_two, Even.neg_pow, one_pow, one_zpow, one_div]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  obtain ⟨m, hm⟩ := c.even_eulerChar_bichrome hF p.1 p.2
  rw [hm, zpow_neg, ← zpow_natCast, ← zpow_mul]
  congr 2
  omega

namespace FoamBetween

variable {N : ℕ}

/-- The square weight is multiplicative under stacking. -/
theorem squareWeight_stack {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁)
    (G : FoamBetween Γ₁ Γ₂) (c : Colouring N (F.stack G).toFoam) :
    c.squareWeight = (F.lowerColouring G c).squareWeight * (F.upperColouring G c).squareWeight := by
  classical
  unfold Colouring.squareWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne)]
  have h := F.eulerChar_bichrome_stack G c p.1 p.2
  rw [PlaneWeb.eulerOf_bichrome (F.isColouring_topPigments (F.lowerColouring G c))] at h
  congr 1
  omega

variable {Γ Γ' : PlaneWeb}

open Classical in
/-- The number of a colouring of a web: the square of a lower factor over its square weight, and
`0` without a filling. -/
noncomputable def webSquare (γ : Fin Γ.numEdges → Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : IsFillable γ then
    lowerWeight (filling γ hγ).1 ((filling γ hγ).1.lowerColouring _ (filling γ hγ).2.2.1) ^ 2 /
      ((filling γ hγ).1.lowerColouring _ (filling γ hγ).2.2.1).squareWeight
  else 0

/-- The number of a colouring vanishes only without a filling. -/
theorem webSquare_ne_zero_iff (γ : Fin Γ.numEdges → Finset (Fin N)) :
    webSquare γ ≠ 0 ↔ IsFillable γ := by
  unfold webSquare
  split_ifs with hγ
  · simp only [hγ, iff_true]
    refine div_ne_zero (pow_ne_zero _ ((lowerWeight_ne_zero_iff _ _).2 ?_))
      (Colouring.squareWeight_ne_zero _)
    rwa [(filling γ hγ).2.2.2]
  · simp [hγ]

/-- The square of a lower factor. -/
theorem lowerWeight_sq (F : FoamBetween PlaneWeb.empty Γ) (x : Colouring N F.toFoam) :
    lowerWeight F x ^ 2 = x.squareWeight * webSquare (F.topPigments x) := by
  unfold webSquare
  split_ifs with hγ
  · obtain ⟨F₀, G₀, c₀, e₀, hw⟩ : ∃ (F₀ : FoamBetween PlaneWeb.empty Γ)
        (G₀ : FoamBetween Γ PlaneWeb.empty) (c₀ : Colouring N (F₀.stack G₀).toFoam),
        F₀.topPigments (F₀.lowerColouring G₀ c₀) = F.topPigments x ∧
        lowerWeight (filling _ hγ).1
            ((filling _ hγ).1.lowerColouring _ (filling _ hγ).2.2.1) ^ 2 /
            ((filling _ hγ).1.lowerColouring _ (filling _ hγ).2.2.1).squareWeight =
          lowerWeight F₀ (F₀.lowerColouring G₀ c₀) ^ 2 /
            (F₀.lowerColouring G₀ c₀).squareWeight :=
      ⟨_, _, _, (filling _ hγ).2.2.2, rfl⟩
    rw [hw, mul_div_assoc', eq_div_iff (Colouring.squareWeight_ne_zero _)]
    have e : F.topPigments x = G₀.bottomPigments (F₀.upperColouring G₀ c₀) :=
      e₀.symm.trans (F₀.topPigments_lowerColouring G₀ c₀)
    obtain ⟨hx, hy⟩ := restrict_glueColouring F G₀ x _ e
    have k₁ := (F.glueColouring G₀ x _ e).colourWeight_sq (isClosed_stack F G₀)
    rw [colourWeight_stack, squareWeight_stack, hx, hy, mul_pow] at k₁
    have k₀ := c₀.colourWeight_sq (isClosed_stack F₀ G₀)
    rw [colourWeight_stack, squareWeight_stack, mul_pow] at k₀
    refine mul_right_cancel₀ (pow_ne_zero 2 ((upperWeight_ne_zero_iff G₀ _).2 (e ▸ hγ))) ?_
    linear_combination (F₀.lowerColouring G₀ c₀).squareWeight * k₁ - x.squareWeight * k₀
  · rw [mul_zero, sq_eq_zero_iff]
    by_contra hne
    exact hγ ((lowerWeight_ne_zero_iff F x).1 hne)

/-- **The square of a transfer weight.** -/
theorem transferWeight_sq (W : FoamBetween Γ Γ') (cW : Colouring N W.toFoam)
    (hb : IsFillable (W.bottomPigments cW)) :
    transferWeight W cW ^ 2 * webSquare (W.bottomPigments cW) =
      cW.squareWeight * webSquare (W.topPigments cW) := by
  obtain ⟨F, G, c, e⟩ := id hb
  obtain ⟨hx, hy⟩ := restrict_glueColouring F W _ cW e
  have k := lowerWeight_stack F W (F.glueColouring W (F.lowerColouring G c) cW e)
  rw [hx, hy] at k
  have k' := lowerWeight_sq (F.stack W) (F.glueColouring W (F.lowerColouring G c) cW e)
  rw [topPigments_stack, squareWeight_stack, hx, hy, k, mul_pow,
    lowerWeight_sq F (F.lowerColouring G c), e] at k'
  refine mul_left_cancel₀ (Colouring.squareWeight_ne_zero (F.lowerColouring G c)) ?_
  linear_combination k'

open Classical in
/-- A colour covector lives on the fillable colourings. -/
theorem colourCovector_eq_zero (G : FoamBetween Γ PlaneWeb.empty)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : ¬ IsFillable γ) :
    colourCovector N G γ = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [not_not.1 fun hne => hγ ((Finset.mem_filter.1 hc).2 ▸ (upperWeight_ne_zero_iff G c).1 hne),
    mul_zero]

end FoamBetween

end GlFoam
