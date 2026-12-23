/-
Reversing all the components of links in the skein algebra of a thickened surface.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Homfly.FramedSkein.SkeinReversal

/-!
# Reversing all components respects stacking

## Main results

* `Homfly.FramedSkeinAlgebra.exists_reverse`: reversing all components is an algebra map on a
  thickened surface.
-/

noncomputable section

open scoped Manifold ContDiff
open Skein

namespace Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

namespace FramedSkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [T2Space F] [FiniteDimensional ℝ E] [ChartedSpace H F]
  [IsManifold I ∞ F] {o : Manifold.Orientation I F} {R : Type*} [CommRing R] {a z δ : R}

/-- **Reversing all components is an algebra map of the skein of a thickened surface.** -/
theorem exists_reverse : ∃ Φ : FramedSkeinAlgebra o a z δ →ₐ[R] FramedSkeinAlgebra o a z δ,
    ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      Φ (FramedSkein.mk _ a z δ b hb) = FramedSkein.mk _ a z δ _ hb.comp_reverse := by
  obtain ⟨Φ, hΦ⟩ := FramedSkein.exists_reverse (o := thickenedOrientation o) (a := a) (z := z)
    (δ := δ)
  refine ⟨AlgHom.ofLinearMap Φ ?_ fun x y => ?_, hΦ⟩
  · exact (hΦ 0 _ _).trans (FramedSkein.mk_congr _ a z δ (by congr 1; funext i; exact i.elim0))
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (mul o a z δ).compr₂ Φ) (g := (mul o a z δ).compl₁₂ Φ Φ) ?_ x) y
  refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mul_mk, hΦ, hΦ, hΦ, mul_mk]
  refine FramedSkein.mk_congr _ a z δ ?_
  congr 1
  funext i p
  induction i using Fin.addCases <;> simp

end FramedSkeinAlgebra

end Homfly
