/-
Signs which a static operator has along a path of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PathRatios

/-!
# Signs of static operators along paths of limits

An operator over a line with constant terms is static.  If it is invertible, its sign can be chosen
to be one, and if one limit moves along a path, this choice gives signs for the operators between
the ends of the path.  If the paths of two limits to complex linear ones belong to one continuous
family, then these signs become the complex ones.

## Main definition

* `FurtherProofs.InstantonKnot.IsStaticSign`: the signs which a static operator has along a path.

## Main result

* `FurtherProofs.InstantonKnot.IsStaticSign.eq_one_of_isPathRatio`: **the ratio does not jump**
  along a continuous family of paths.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J C : H →L[ℝ] H} {σ : ℝ}

/-- The signs `τ` of the operators from `q 0` to `q 1` are those which the static operator has along
the path `q`. -/
def IsStaticSign (σ : ℝ) (R : PathOperator H) (q : unitInterval → H →L[ℝ] H)
    (τ : BorderFunction (SquarePaths H) (SquarePaths H)) : Prop :=
  ∃ (D : unitInterval → PathOperator H)
    (ς : unitInterval → BorderFunction (SquarePaths H) (SquarePaths H)),
    OrientsMoving D (fun z => greenHull σ R (q 0) (q z)) ς ∧
      ς 0 (withoutBorder (greenOperator R (.const ℝ (q 0)))) = 1 ∧
        IsMultiple 1 (greenHull σ R (q 0) (q 1)) τ (ς 1)

/-- The static operator of a complex linear term has the complex sign one. -/
private theorem IsComplexFor.complexSigns_withoutBorder [CompleteSpace H] (h : IsComplexFor R J C)
    {β : H →L[ℝ] H} (hβ : conjugateTerm J C β = β)
    (hi : (greenOperator R (.const ℝ β)).IsInvertible) :
    complexSigns (onUnknowns R J C) (J.compLpL 2 volume)
      (withoutBorder (greenOperator R (.const ℝ β))) = 1 := by
  have h1 := h.comp_greenOperator_comp (b := .const ℝ β) (b' := .const ℝ β) fun _ => hβ.symm
  have h2 (f : SquarePaths H) : greenOperator R (.const ℝ β) (onUnknowns R J C f) =
      J.compLpL 2 volume (greenOperator R (.const ℝ β) f) := by
    have h3 := congrArg (J.compLpL 2 volume) (DFunLike.congr_fun h1 f)
    have h4 := (h.apply_apply (greenOperator R (.const ℝ β) (onUnknowns R J C f))).symm.trans h3
    rw [neg_apply, map_neg, neg_inj] at h4
    exact h4
  exact complexSigns_eq_one (ContinuousLinearMap.ext h.onUnknowns_onUnknowns)
    (ContinuousLinearMap.ext h.apply_apply) .zero .zero
    (ContinuousLinearMap.ext fun f => Prod.ext (h2 f.1) (Subsingleton.elim _ _))
    (isInvertible_withoutBorder hi)

/-- **The ratio does not jump** along a continuous family of paths. -/
theorem IsStaticSign.eq_one_of_isPathRatio [CompleteSpace H] (hσ : σ * σ = 1) (hR : IsGreen R)
    (hJ : IsComplexFor R J C) {q : unitInterval → unitInterval → H →L[ℝ] H}
    (hq : Continuous q.uncurry) (hi : ∀ z w, (greenOperator R (.const ℝ (q z w))).IsInvertible)
    (hqJ : ∀ z, conjugateTerm J C (q z 1) = q z 1)
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} (hτ : IsStaticSign σ R (q · 0) τ) {c : ℤ}
    (hc : IsPathRatio σ R J C (q 0) (q 1) τ c) : c = 1 := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull hσ (R := fun _ : unitInterval × unitInterval => R)
    continuous_const (fun _ => hR) (hq.comp (continuous_const.prodMk continuous_snd)) hq
    (fun x => hi 0 x.2) fun x => hi x.1 x.2
  obtain ⟨D₀, ς₀, h₀, h1, h2⟩ := hτ
  obtain ⟨D₁, ς₁, h₁, h3, h4⟩ := hc
  -- signs over the whole square, which are those of `hτ` on one side and those of `hc` on the next
  obtain ⟨ς, hς, h5⟩ := hD.exists_orientsMoving (z₀ := (0, 0)) (h₀.orients 0)
  have h6 : IsMultiple 1 (greenHull σ R (q 0 0) (q 1 0)) (ς₀ 1) (ς (1, 0)) :=
    h₀.isMultiple ((hς.comap (f := (·, 0)) (by fun_prop)).of_isMoving h₀.toIsMoving) h5 1
  have h7 : IsMultiple 1 (greenHull σ R (q 0 1) (q 1 1)) (ς₁ 1) (ς (1, 1)) :=
    h₁.isMultiple ((hς.comap (f := (1, ·)) (by fun_prop)).of_isMoving h₁.toIsMoving) (z₀ := 0)
      (fun _ _ S hS i => by rw [h6 S hS i, h2 S hS i, h3 S hS i]) 1
  -- the static operators have the sign one
  have hm (w : unitInterval) : corner (withoutBorder (greenOperator R (.const ℝ (q 0 w)))) ∈
      greenHull σ R (q 0 w) (q 0 w) := subset_hull _ (const_mem_greenOperators σ R (q 0 w))
  have h8 : ς (0, 1) (withoutBorder (greenOperator R (.const ℝ (q 0 1)))) = 1 := by
    refine ((hς.comap (f := (0, ·)) (by fun_prop)).eq_of_continuous
      (S := fun w => withoutBorder (greenOperator R (.const ℝ (q 0 w))))
      ((continuous_greenOperator_const continuous_const (hq.comp (continuous_const.prodMk
        continuous_id))).prod_mapL ℝ continuous_const) hm
        (fun w => isInvertible_withoutBorder (hi 0 w)) 1 0).trans ?_
    exact (h5 _ (hm 0) (isInvertible_withoutBorder (hi 0 0))).trans ((one_mul _).trans h1)
  -- the complex signs do not jump on the last side
  have h9 := hς.comap (f := (·, 1)) (by fun_prop)
  have h10 := (h9.toIsMoving.orientsMoving_complexSigns (J := onUnknowns R J C)
    (J' := J.compLpL 2 volume) (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
    (ContinuousLinearMap.ext hJ.apply_apply) fun z T hT => by
      have h11 := hJ.neg_comp_comp_mem_greenHull
        (show T ∈ greenHull σ R (q 0 1) (q z 1) from hT)
      rw [hqJ 0, hqJ z] at h11
      have h12 := open PropertyP in comp_mem_approximable (J.compLpL 2 volume)
        ((h9.isOperatorClass z).sub_mem hT h11)
      have h13 : J.compLpL 2 volume ∘L (-(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) - T) =
          T ∘L onUnknowns R J C - J.compLpL 2 volume ∘L T := by
        refine ContinuousLinearMap.ext fun f => ?_
        change J.compLpL 2 volume (-J.compLpL 2 volume (T (onUnknowns R J C f)) - T f) =
          T (onUnknowns R J C f) - J.compLpL 2 volume (T f)
        rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
      rwa [h13] at h12).isMultiple h9 (c := c) (z₀ := 1)
    (fun _ _ S hS i => by rw [h7 S hS i, h4 S hS i, one_mul]) 0 _ (hm 1)
    (isInvertible_withoutBorder (hi 0 1))
  rw [hJ.complexSigns_withoutBorder (hqJ 0) (hi 0 1), mul_one] at h10
  exact h10.symm.trans h8

end FurtherProofs.InstantonKnot
