import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The universal cover of the punctured plane

## Main definitions and results

* `Published3.expCover`: the exponential map from the plane to the plane less `0`.
* `Published3.tendsto_expCover`: its cusp `Re z → -∞` lies over `0`.
-/

namespace Published3

open Filter Topology

/-- The universal cover of the plane less `0`. -/
noncomputable def expCover : C(ℂ, ↥((({0} : Finset ℂ) : Set ℂ)ᶜ)) where
  toFun z := ⟨Complex.exp z, by simp⟩
  continuous_toFun := Complex.continuous_exp.subtype_mk fun z => by simp

/-- Over `0` the universal cover has the cusp `Re z → -∞`. -/
theorem tendsto_expCover :
    Tendsto (fun z => (expCover z : ℂ)) (comap Complex.re atBot) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h : ∀ z : ℂ, ‖(expCover z : ℂ)‖ = Real.exp z.re := fun z => Complex.norm_exp z
  simp only [h]
  exact Real.tendsto_exp_atBot.comp tendsto_comap

/-- The cusp has points. -/
theorem neBot_comap_re : NeBot (comap Complex.re atBot) :=
  atBot_neBot.comap_of_surj Complex.re_surjective

end Published3
