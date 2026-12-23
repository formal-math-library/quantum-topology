/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.LineBundleIndexDirectImage
import Canon.Lemmas.KTheory.ModuliDirectImage
import Canon.Lemmas.KTheory.Proofs.ModuliProper

/-!
# The index of a line bundle on the moduli space of semistable bundles

The index of `O(h)` is the Euler characteristic of `O(h)` on the moduli space of semistable bundles,
for every curve and every level.

## Main results

* `KTheory.ConjugationTwisting.lineBundleIndex_eq_eulerCharacteristic`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands Filter Limits Scheme.Modules StatementNotions
open scoped Matrix.Norms.L2Operator

universe w w'

namespace KTheory.ConjugationTwisting

/-- **The index is the Euler characteristic** `∑ (-1)ᵏ dim Hᵏ(M, O(h))` of `O(h)` on the moduli
space `M` of semistable `G_ℂ`-bundles on a curve `X` of any genus. The moduli space is projective.
The line bundle `O(h)` on the stack of semistable bundles has a direct image `N` on `M`, which is
the line bundle `O(h)` on `M` if there is one, and `N` is coherent: its cohomology groups have
finite dimension and are zero in large degrees, and the index is their alternating sum. -/
theorem lineBundleIndex_eq_eulerCharacteristic {n L : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
      (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
    [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : HopfAlgebra.IsComplexification ι)
    {β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)} {ℒ : StackModule
      (Bun.toBase : Bun X ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))) ⥤ _)}
    (hℒ : Bun.IsBasicLineBundle X β ℒ)
    {M : Cocone (ObjectProperty.ι (@Bun.IsSemistable ℂ _ A _ _ X _) ⋙ Bun.toBase)}
    (hM : IsModuliSpace M) (h : ℕ) [HasDerivedCategory.{w} M.pt.left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of ℂ))] :
    IsProjectiveOverComplex M.pt.hom ∧
    (∃ (N : M.pt.left.Modules) (_ : N.IsQuasicoherent)
      (c : StackModule.ofQuasicoherent M.ι.app M.w N ⟶
        (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)),
        StackModule.IsDirectImage c) ∧
    (∀ {N : M.pt.left.Modules} [N.IsQuasicoherent] (_ : N.IsInvertible)
      (i : StackModule.ofQuasicoherent M.ι.app M.w N ≅
        (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)),
        StackModule.IsDirectImage i.hom) ∧
    ∀ {N : M.pt.left.Modules} [N.IsQuasicoherent]
      {c : StackModule.ofQuasicoherent M.ι.app M.w N ⟶
        (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)}, StackModule.IsDirectImage c →
      coherent N ∧
      (∀ k, Module.Finite ℂ (cohomologyModule M.pt.hom N k)) ∧
      (∀ᶠ k : ℕ in atTop, Subsingleton (cohomologyModule M.pt.hom N k)) ∧
      lineBundleIndex hG X h =
        ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * Module.finrank ℂ (cohomologyModule M.pt.hom N k) := by
  have hp := isProjectiveOverComplex_of_isModuliSpace hG hι hM
  have := CautisKamnitzer.isProper_of_isProjectiveOverComplex hp
  exact ⟨hp, exists_isDirectImage hG hι hℒ hM h,
    fun hN ↦ isDirectImage_of_isInvertible hG hι hℒ hM hN,
    fun hc ↦ ⟨coherent_of_isDirectImage hG hι hℒ hM h hc,
      lineBundleIndex_eq_sum_finrank_directImage hG X hι hℒ hM h hc⟩⟩

end KTheory.ConjugationTwisting
