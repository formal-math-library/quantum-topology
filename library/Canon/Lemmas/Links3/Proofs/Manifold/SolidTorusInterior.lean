/-
The interior of the closed solid torus.
-/
import Canon.Lemmas.DecompositionSpace.BingWhitehead.SolidTorus
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The interior of the closed solid torus

`BingWhitehead.SolidTorus E` is the product of the closed unit ball of a normed space `E` and the
circle; for `E` of dimension two it is the closed solid torus. The official `SolidTorus` is the open
solid torus `S¹ × ℝ²`.

* `Published3.Links.SolidTorusInterior.exists_homeomorph`: the interior of the closed solid torus is
  the open solid torus, with the same core.
* `Published3.Links.SolidTorusInterior.isEmpty_homeomorph`: the two solid tori are not homeomorphic,
  as only the closed one is compact.
-/

open BingWhitehead Metric

namespace Published3.Links.SolidTorusInterior

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interior of the product of the closed ball and the circle is the product of the open ball
and the circle. -/
def interiorHomeomorph : torusInterior E ≃ₜ ball (0 : E) 1 × UnitAddCircle where
  toFun p := (⟨p.1.1, mem_ball_zero_iff.2 p.2⟩, p.1.2)
  invFun p := ⟨(⟨p.1, ball_subset_closedBall p.1.2⟩, p.2), mem_ball_zero_iff.1 p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The open solid torus.**  For a normed space of dimension two the interior of the product of
its closed unit ball and the circle is the open solid torus; the homeomorphism carries the core
circle to the circle `S¹ × {0}`. -/
theorem exists_homeomorph (hE : Module.finrank ℝ E = 2) :
    ∃ f : torusInterior E ≃ₜ SolidTorus, ∀ t : ℝ,
      f ⟨core E t, by simp [torusInterior, core]⟩ = (Circle.exp (2 * Real.pi * t), 0, 0) := by
  have := Module.finite_of_finrank_eq_succ hE
  let L : E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  refine ⟨(interiorHomeomorph E).trans <| (Homeomorph.unitBall.symm.trans
    L.toHomeomorph).prodCongr (AddCircle.homeomorphCircle one_ne_zero) |>.trans
      (Homeomorph.prodComm _ _), fun t => ?_⟩
  refine Prod.ext ?_ ?_
  · change AddCircle.homeomorphCircle one_ne_zero (t : UnitAddCircle) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  · change L (Homeomorph.unitBall.symm ⟨0, _⟩) = 0
    have h : Homeomorph.unitBall (0 : E) = ⟨0, mem_ball_self one_pos⟩ :=
      Subtype.ext (OpenPartialHomeomorph.univUnitBall_apply_zero)
    rw [← h, Homeomorph.symm_apply_apply, map_zero]

/-- The closed solid torus is compact and the open one is not, so they are not homeomorphic. -/
theorem isEmpty_homeomorph [FiniteDimensional ℝ E] :
    IsEmpty (BingWhitehead.SolidTorus E ≃ₜ _root_.SolidTorus) := by
  refine ⟨fun f => ?_⟩
  have := FiniteDimensional.proper ℝ E
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : CompactSpace (Circle × ℝ × ℝ) := f.compactSpace
  exact noncompact_univ ℝ ((isCompact_univ (X := Circle × ℝ × ℝ)).image
    (continuous_fst.comp continuous_snd) |>.of_isClosed_subset isClosed_univ
      fun x _ => ⟨(1, x, 0), trivial, rfl⟩)

end Published3.Links.SolidTorusInterior
