/-
Loops along which a map to the circle turns once.
-/
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Loops that turn once

If a map `f : X → S¹` turns once along some loop of `X`, then it does not pull the generator of
`H¹(S¹; ℚ)` back to zero.  The angle of `f` along a path is read on a lift to `ℝ`, so it adds up
along a chain of paths.

## Main definitions

* `FurtherTheory.Turns f u v s t`: the angle of `f` goes from `s` to `t` along a path from `u` to
  `v`.

## Main results

* `FurtherTheory.Turns.map_ne_zero`.
-/

open AlgebraicTopology

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] {f : C(X, Circle)} {u v w : X} {r s t : ℝ}

/-- The angle of the map `f` to the circle goes from `s` to `t` along some path from `u` to `v`. -/
def Turns (f : C(X, Circle)) (u v : X) (s t : ℝ) : Prop :=
  ∃ (p : Path u v) (Γ : Path s t), ∀ τ, Circle.exp (Γ τ) = f (p τ)

theorem Turns.trans (h : Turns f u v r s) (h' : Turns f v w s t) : Turns f u w r t := by
  obtain ⟨p, Γ, hΓ⟩ := h
  obtain ⟨p', Γ', hΓ'⟩ := h'
  refine ⟨p.trans p', Γ.trans Γ', fun τ => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hΓ _
  · exact hΓ' _

theorem Turns.symm (h : Turns f u v s t) : Turns f v u t s := by
  obtain ⟨p, Γ, hΓ⟩ := h
  exact ⟨p.symm, Γ.symm, fun τ => hΓ _⟩

/-- The class of value `1` of the circle takes the value `1` on a loop with a lift that rises by
`2 π`. -/
theorem evalLoop_circle_eq_one {x : Circle} (δ : Path x x) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ τ, Circle.exp (Γ τ) = δ τ) (h : Γ 1 = Γ 0 + 2 * Real.pi) :
    singularCohomologyB.evalLoop ℚ ℚ δ ((singularCohomologyOneCircle ℚ ℚ).symm 1) = 1 := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let q : Path x (Circle.exp 0) := PathConnectedSpace.somePath x (Circle.exp 0)
  rw [singularCohomologyB.evalLoop_eq_equivHom (Circle.exp 0) _ δ q,
    show FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1) from ?_,
    ← singularCohomologyOneCircle_apply, LinearEquiv.apply_symm_apply]
  rw [MulEquiv.eq_symm_apply, Circle.fundamentalGroupEquiv_mulEquivOfPath]
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff δ Γ hΓ 1).2 (by rw [h]; simp)

/-- A map that turns once along a loop does not kill the generator of the circle. -/
theorem Turns.map_ne_zero (h : Turns f u u s (s + 2 * Real.pi)) :
    singularCohomologyB.map ℚ ℚ 1 f ((singularCohomologyOneCircle ℚ ℚ).symm 1) ≠ 0 := by
  obtain ⟨p, Γ, hΓ⟩ := h
  intro h0
  have h1 := evalLoop_circle_eq_one (p.map f.continuous) Γ hΓ (by
    change Γ 1 = Γ 0 + _
    rw [Γ.source, Γ.target])
  rw [← singularCohomologyB.evalLoop_map, h0, map_zero] at h1
  exact zero_ne_one h1

end FurtherTheory
