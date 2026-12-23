/-
Existence of the composite of bimodule categories.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Relative
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence

/-!
# Bimodule categories compose

Two composable bimodule categories between tensor categories in the presentable setting have a
composite (`FurtherNotions.KellyProduct.exists_composite`).
-/

universe u

open CategoryTheory PrTensor

namespace FurtherNotions.KellyProduct

/-- Bimodule categories between tensor categories compose: every two composable ones have a
composite. -/
theorem exists_composite {k : Type u} [Field k] {A B C : TensCat k} (M : BimodCatB A B)
    (N : BimodCatB B C) : ∃ Q : BimodCatB A C, Nonempty (BimodCatB.Composite M N Q) := by
  have := M.isLocallyPresentable
  have := N.isLocallyPresentable
  have := B.isPrTensor.locallyPresentable
  obtain ⟨P, _, _, _, U, hU⟩ := exists_isRelativeDeligneKellyProduct M.rightAction_bilinear
    N.leftAction_bilinear
  obtain ⟨_, _, _, hl, hr, T, -⟩ := BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct hU
  exact ⟨_, ⟨T⟩⟩

end FurtherNotions.KellyProduct
