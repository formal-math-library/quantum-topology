/-
Immersed curves in a product of manifolds.
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Curves in products

A curve in a product of two manifolds has nonzero velocity where one of its two coordinate curves
has.
-/

open scoped Manifold

namespace Published2.VirtualLink

variable {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
  [ChartedSpace H' M'] {γ : ℝ → M} {γ' : ℝ → M'} {t : ℝ}

/-- A curve in a product has nonzero velocity where its first coordinate has. -/
theorem mfderiv_prodMk_ne_zero_left (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ' t) (h : mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod I') (fun t => (γ t, γ' t)) t ≠ 0 := by
  rw [mfderiv_prodMk hγ hγ']
  intro h0
  exact h (ContinuousLinearMap.ext fun v => congrArg Prod.fst (DFunLike.congr_fun h0 v))

/-- A curve in a product has nonzero velocity where its second coordinate has. -/
theorem mfderiv_prodMk_ne_zero_right (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ' t) (h : mfderiv 𝓘(ℝ, ℝ) I' γ' t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod I') (fun t => (γ t, γ' t)) t ≠ 0 := by
  rw [mfderiv_prodMk hγ hγ']
  intro h0
  exact h (ContinuousLinearMap.ext fun v => congrArg Prod.snd (DFunLike.congr_fun h0 v))

end Published2.VirtualLink
