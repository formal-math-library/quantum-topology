/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImageTensor
import Canon.Lemmas.KTheory.ConformalBlocksDirectImage
import Canon.Lemmas.KTheory.LineBundleIndexCohomology

/-!
# The index of `O(h)` is the Euler characteristic of its direct image

The powers `O(h)` of the basic line bundle on the stack of semistable bundles need not come from
line bundles on the moduli space, but they have direct images there.  The index of `O(h)` is the
alternating sum of the dimensions of the cohomology groups of its direct image.

## Main results

* `KTheory.ConjugationTwisting.lineBundleIndex_eq_sum_finrank_directImage`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands Filter Limits Scheme.Modules StatementNotions
open scoped Matrix.Norms.L2Operator

universe w w'

namespace KTheory.ConjugationTwisting

variable {n L : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
    (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : HopfAlgebra.IsComplexification ι)
  {β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)} {ℒ : StackModule
    (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
  (hℒ : Bun.IsBasicLineBundle X β ℒ)

include hι hℒ

/-- **The index is the Euler characteristic** `∑ (-1)ᵏ dim Hᵏ(M, N)` of the direct image `N` of the
line bundle `O(h)` to the moduli space `M` of semistable `G_ℂ`-bundles on the curve `X`, which is
projective. -/
theorem lineBundleIndex_eq_sum_finrank_directImage
    {M : Cocone (ObjectProperty.ι (@Bun.IsSemistable ℂ _ A _ _ X _) ⋙ Bun.toBase)}
    (hM : IsModuliSpace M) [IsProper M.pt.hom] {N : M.pt.left.Modules} [N.IsQuasicoherent] (h : ℕ)
    {c : StackModule.ofQuasicoherent M.ι.app M.w N ⟶
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)}
    (hc : StackModule.IsDirectImage c) [HasDerivedCategory.{w} M.pt.left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of ℂ))] :
    (∀ k, Module.Finite ℂ (cohomologyModule M.pt.hom N k)) ∧
    (∀ᶠ k : ℕ in atTop, Subsingleton (cohomologyModule M.pt.hom N k)) ∧
    lineBundleIndex hG X h =
      ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * Module.finrank ℂ (cohomologyModule M.pt.hom N k) := by
  have : IsNoetherianRing (CommRingCat.of ℂ) := inferInstanceAs (IsNoetherianRing ℂ)
  have : IsDomain (CommRingCat.of ℂ) := inferInstanceAs (IsDomain ℂ)
  have hN : coherent N := coherent_of_isDirectImage hG hι hℒ hM h hc
  refine ⟨finite_cohomology_of_coherent M.pt.hom hN, ?_, ?_⟩
  · have := isSeparated_of_spec M.pt.hom
    have := QuasiCompact.compactSpace_of_compactSpace M.pt.hom
    obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_cohomology M.pt.hom
    exact eventually_atTop.2 ⟨n₀, hn₀ N⟩
  · obtain ⟨d, E, hd, hE, ⟨j⟩⟩ := exists_isAmple_moduliSpace hG hι hℒ hM
    obtain ⟨m, hm, p, hp0, hp⟩ := exists_hilbertPolynomial M.pt.hom hE hN
    have hi : IsHilbertValue (conformalBlockDim hG X) h (eulerCharacteristic M.pt.hom N) := by
      refine ⟨m * d, p, mul_pos hm hd, hp.mono fun n hn => ?_, hp0⟩
      have := (isInvertible_tensorPower hE.1 (m * n)).isQuasicoherent
      have := isQuasicoherent_tensorObj N (tensorPower E (m * n))
      obtain ⟨c', hc'⟩ := hc.exists_tensorPow
        (Supplements.isDeterminantRoot_of_isBasicLineBundle hℒ).1 hE.1 j (m * n)
      rw [hn, ← finrank_sections M.pt.hom,
        (finrank_directImage_eq_conformalBlockDim hG hι hℒ hM hc').2]
      congr 2
      ring
    rw [lineBundleIndex, dif_pos ⟨_, hi⟩]
    exact (Exists.choose_spec (p := IsHilbertValue (conformalBlockDim hG X) h) ⟨_, hi⟩).unique hi

end KTheory.ConjugationTwisting
