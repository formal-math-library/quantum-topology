/-
Coherent signs of operators over a line and complex structures which move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PathRatios
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures

/-!
# Complex structures which move

The limits of operators over a line move along paths to complex linear limits.  So the coherent
signs of these operators can be compared with the complex ones.  If the complex structure moves, and
if the paths of limits move with it, then the ratio of these signs does not change.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_isPathRatio`: **the ratio does not change**, while
  the Green operator moves as well.
* `FurtherProofs.InstantonKnot.IsPathRatio.of_continuous`: the same for one Green operator.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {σ : ℝ}
  (hσ : σ * σ = 1) {J C : unitInterval → H →L[ℝ] H} (hJ : Continuous J) (hC : Continuous C)
  {x y : unitInterval × unitInterval → H →L[ℝ] H} (hx : Continuous x) (hy : Continuous y)
  (hx1 : ∀ θ, conjugateTerm (J θ) (C θ) (x (θ, 1)) = x (θ, 1))
  (hy1 : ∀ θ, conjugateTerm (J θ) (C θ) (y (θ, 1)) = y (θ, 1))
include hσ hJ hC hx hy hx1 hy1

/-- **The ratio of coherent signs and complex ones** does not change if the complex structure and
the Green operator move, and if the paths of limits move with them. -/
theorem exists_forall_isPathRatio {R : unitInterval → PathOperator H} (hR : Continuous R)
    (hG : ∀ θ, IsGreen (R θ)) (hJC : ∀ θ, IsComplexFor (R θ) (J θ) (C θ))
    (hxi : ∀ p, (greenOperator (R p.1) (.const ℝ (x p))).IsInvertible)
    (hyi : ∀ p, (greenOperator (R p.1) (.const ℝ (y p))).IsInvertible)
    {D : unitInterval → PathOperator H}
    {ς : unitInterval → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hς : OrientsMoving D (fun θ => greenHull σ (R θ) (x (θ, 0)) (y (θ, 0))) ς) :
    ∃ c, ∀ θ, IsPathRatio σ (R θ) (J θ) (C θ) (fun z => x (θ, z)) (fun z => y (θ, z)) (ς θ) c := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  -- signs over the square
  obtain ⟨D', hD'⟩ := exists_isMoving_greenHull hσ (Z := unitInterval × unitInterval)
    (R := fun p => R p.1) (by fun_prop) (fun p => hG p.1) hx hy hxi hyi
  obtain ⟨ϑ, hϑ, h1⟩ := hD'.exists_orientsMoving (z₀ := (0, 0)) (hς.orients 0)
  -- the signs for `z = 0` are the given ones
  have h2 := hϑ.comap (f := fun θ => (θ, 0)) (by fun_prop)
  have h3 := (hς.of_isMoving h2.toIsMoving).isMultiple h2 (z₀ := 0) h1
  -- the signs for `z = 1` are the complex ones
  have h4 := hϑ.comap (f := fun θ => (θ, 1)) (by fun_prop)
  have h5 : Continuous fun J : H →L[ℝ] H => J.compLpL 2 (volume : Measure ℝ) :=
    (ContinuousLinearMap.compLpL₂ 2 volume (.id ℝ (H →L[ℝ] H))).continuous
  have h6 := h4.toIsMoving.orientsMoving_complexSigns_of_continuous
    (J := fun θ => onUnknowns (R θ) (J θ) (C θ)) (J' := fun θ => (J θ).compLpL 2 volume)
    (fun θ => ContinuousLinearMap.ext (hJC θ).onUnknowns_onUnknowns)
    (fun θ => ContinuousLinearMap.ext (hJC θ).apply_apply)
    ((h5.comp hJ).add ((h5.comp hC).clm_comp hR)) (h5.comp hJ)
    fun θ T (hT : T ∈ greenHull σ (R θ) (x (θ, 1)) (y (θ, 1))) => by
      have h7 := (hJC θ).neg_comp_comp_mem_greenHull hT
      rw [hx1, hy1] at h7
      have h8 := open PropertyP in comp_mem_approximable ((J θ).compLpL 2 volume)
        ((h4.isOperatorClass θ).sub_mem hT h7)
      have h9 : (J θ).compLpL 2 volume ∘L
          (-((J θ).compLpL 2 volume ∘L T ∘L onUnknowns (R θ) (J θ) (C θ)) - T) =
          T ∘L onUnknowns (R θ) (J θ) (C θ) - (J θ).compLpL 2 volume ∘L T := by
        refine ContinuousLinearMap.ext fun f => ?_
        change (J θ).compLpL 2 volume
            (-(J θ).compLpL 2 volume (T (onUnknowns (R θ) (J θ) (C θ) f)) - T f) =
          T (onUnknowns (R θ) (J θ) (C θ) f) - (J θ).compLpL 2 volume (T f)
        rw [map_sub, map_neg, (hJC θ).apply_apply, neg_neg]
      rw [h9] at h8
      exact h8
  obtain ⟨c, -, h7⟩ := (h6.orients 0).exists_isMultiple (h4.orients 0) (h4.isOperatorClass 0)
  exact ⟨c, fun θ => ⟨_, _, hϑ.comap (f := fun z => (θ, z)) (by fun_prop), h3 θ,
    h6.isMultiple h4 h7 θ⟩⟩

/-- **The ratio of coherent signs and complex ones** does not change if the complex structure moves
and if the paths of limits move with it. -/
theorem IsPathRatio.of_continuous {R : PathOperator H} (hR : IsGreen R)
    (hJC : ∀ θ, IsComplexFor R (J θ) (C θ)) (hx0 : ∀ θ, x (θ, 0) = x (0, 0))
    (hy0 : ∀ θ, y (θ, 0) = y (0, 0))
    (hxi : ∀ p, (greenOperator R (.const ℝ (x p))).IsInvertible)
    (hyi : ∀ p, (greenOperator R (.const ℝ (y p))).IsInvertible)
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsPathRatio σ R (J 0) (C 0) (fun z => x (0, z)) (fun z => y (0, z)) τ c) :
    IsPathRatio σ R (J 1) (C 1) (fun z => x (1, z)) (fun z => y (1, z)) τ c := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  have h2 : OrientsMoving (fun _ => (0 : PathOperator H))
      (fun θ : unitInterval => greenHull σ R (x (θ, 0)) (y (θ, 0))) fun _ => ς 0 := by
    simp only [hx0, hy0]
    exact (hς.orients 0).orientsMoving ⟨continuous_const, fun _ => hς.isOperatorClass 0,
      fun hT _ => by simpa using hT⟩
  obtain ⟨e, he⟩ := exists_forall_isPathRatio hσ hJ hC hx hy hx1 hy1 (R := fun _ => R)
    continuous_const (fun _ => hR) hJC hxi hyi h2
  obtain rfl : c = e := IsPathRatio.eq ⟨D, ς, hς, .refl _ _, h1⟩ (he 0)
  obtain ⟨D', ς', hς', h3, h4⟩ := he 1
  refine ⟨D', ς', hς', fun p q S hS i => ?_, h4⟩
  rw [h3 S hS i, one_mul]
  simp only [hx0, hy0] at hS
  exact h0 S hS i

end FurtherProofs.InstantonKnot
