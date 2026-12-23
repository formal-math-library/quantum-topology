/-
Kinks, and the cups and caps of dual strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersMoves
import Canon.Lemmas.Homfly.SkeinCategory.Spanning

/-!
# Kinks between vertical strands

A crossing of two parallel strands that is closed on one side is a kink, the same on both sides. A
kink and a crossing turn the cup of a strand and its dual into the cup of the dual strand.

## Main results

* `FurtherTheorems.SLnInjective.leftPartialTrace_front`,
  `FurtherTheorems.SLnInjective.rightPartialTrace_eq_curl`: the closures of a crossing.
* `FurtherTheorems.SLnInjective.cupOf_comp_front`, `FurtherTheorems.SLnInjective.front_comp_capOf`: the
  cups and caps of dual strands.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

attribute [local instance] FT.strandPairing FT.strandPairing'

/-- The left partial closure of a crossing is a kink. -/
theorem leftPartialTrace_front (x : Bool) :
    Pivotal.leftPartialTrace (FT.of [x]) (FT.of [!x]) (β_ (FT.of [x]) (FT.of [x])).hom =
      curl x := by
  have h : Pivotal.leftPartialTrace (FT.of [x]) (FT.of [!x]) (β_ (FT.of [x]) (FT.of [x])).hom =
      put (FramedHom.cup' x : FT.of [] ⟶ FT.of [!x, x]) [] [x] rfl (rfl : [!x, x, x] = _) ≫
        put (front [x] [x]) [!x] [] (rfl : [!x, x, x] = _) (rfl : [!x, x, x] = _) ≫
          put (FramedHom.cap x : FT.of [!x, x] ⟶ FT.of []) [] [x] (rfl : [!x, x, x] = _) rfl := by
    refine (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (put_nil_left _ _ rfl rfl).symm ?_)
    refine (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (put_nil_right _ _ rfl rfl).symm ?_)
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (put_nil_left _ _ rfl rfl).symm)
  rw [h]
  cases x <;> rfl

/-- The right partial closure of a crossing. -/
theorem rightPartialTrace_front (x : Bool) :
    Pivotal.rightPartialTrace (FT.of [x]) (FT.of [!x]) (β_ (FT.of [x]) (FT.of [x])).hom =
      put (cupOf x) [x] [] rfl (rfl : [x, x, !x] = _) ≫
        put (front [x] [x]) [] [!x] (rfl : [x, x, !x] = _) (rfl : [x, x, !x] = _) ≫
          put (capOf x) [x] [] (rfl : [x, x, !x] = _) rfl := by
  refine (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (put_nil_right _ _ rfl rfl).symm ?_)
  refine (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (put_nil_left _ _ rfl rfl).symm ?_)
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (put_nil_right _ _ rfl rfl).symm)

/-- The kinks on both sides agree. -/
theorem rightPartialTrace_eq_curl (x : Bool) :
    Pivotal.rightPartialTrace (FT.of [x]) (FT.of [!x]) (β_ (FT.of [x]) (FT.of [x])).hom =
      curl x := by
  have h : putRight (FramedHom.cup' x : FT.of [] ⟶ FT.of [!x, x]) [x] ≫
      putLeft [!x] (FramedHom.crossing true x x : FT.of [x, x] ⟶ FT.of [x, x]) ≫
        putRight (FramedHom.cap x : FT.of [!x, x] ⟶ FT.of []) [x] =
      putLeft [x] (cupOf x) ≫
        putRight (FramedHom.crossing true x x : FT.of [x, x] ⟶ FT.of [x, x]) [!x] ≫
          putLeft [x] (capOf x) := FramedHom.stacking.curlL_eq_curlR true x
  have hx : (FramedHom.crossing true x x : FT.of [x, x] ⟶ FT.of [x, x]) = front [x] [x] :=
    Homfly.crossing_true_eq_braiding x x
  rw [hx] at h
  rw [← leftPartialTrace_front]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine (Category.id_comp _).trans (congrArg (putLeft [x] (cupOf x) ≫ ·) ?_)
    refine (Category.id_comp _).trans (congrArg (putRight (front [x] [x]) [!x] ≫ ·) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  · refine ((Category.id_comp _).trans (congrArg
      (putRight (FramedHom.cup' x : FT.of [] ⟶ FT.of [!x, x]) [x] ≫ ·) ?_)).symm
    refine (Category.id_comp _).trans (congrArg (putLeft [!x] (front [x] [x]) ≫ ·) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- A cup with a kink and a crossing is the cup of the dual strand. -/
theorem cupOf_comp_front (x : Bool) (h : [!x, x] = [] ++ [!x, !!x] ++ []) :
    cupOf x ≫ put (curl x) [] [!x] (rfl : [x, !x] = _) (rfl : [x, !x] = _) ≫ front [x] [!x] =
      put (cupOf (!x)) [] [] rfl h := by
  have h₁ := Pivotal.coevaluation_comp_leftPartialTrace_braiding_hom (FT.of [x]) (FT.of [!x])
  rw [leftPartialTrace_front] at h₁
  have h₂ : (FramedHom.cup' x : FT.of [] ⟶ FT.of [!x, x]) = put (cupOf (!x)) [] [] rfl h := by
    cases x <;> exact (put_nil_nil _ rfl rfl).symm
  rw [← h₂, put_nil_left _ _ rfl rfl]
  exact h₁

/-- A cap with a kink and a crossing is the cap of the dual strand. -/
theorem front_comp_capOf (x : Bool) (h : [!x, x] = [] ++ [!x, !!x] ++ []) :
    put (curl x) [] [!x] (rfl : [x, !x] = _) (rfl : [x, !x] = _) ≫ front [x] [!x] ≫
      put (capOf (!x)) [] [] h rfl = capOf x := by
  have h₁ := Pivotal.rightPartialTrace_braiding_hom_comp_evaluation (FT.of [x]) (FT.of [!x])
  rw [rightPartialTrace_eq_curl] at h₁
  have h₂ : (FramedHom.cap x : FT.of [!x, x] ⟶ FT.of []) = put (capOf (!x)) [] [] h rfl := by
    cases x <;> exact (put_nil_nil _ rfl rfl).symm
  rw [← h₂, put_nil_left _ _ rfl rfl]
  exact h₁

end FurtherTheorems.SLnInjective
