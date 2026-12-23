/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.HilbertPolynomial
import Canon.Lemmas.ClassicalLanglands.Coherent.ZerothCohomology
import Canon.Lemmas.KTheory.ConformalBlocksModuli
import Canon.Lemmas.KTheory.LineBundleIndex
import Canon.Lemmas.KTheory.ModuliAmple

/-!
# The index of a line bundle on the moduli space is its Euler characteristic

The index of the line bundle `O(h)` is defined by its Hilbert polynomial.  With the cohomology of
coherent modules on the moduli space of semistable bundles, it is the alternating sum of the
dimensions of the cohomology groups.

## Main results

* `KTheory.ConjugationTwisting.lineBundleIndex_eq_sum_finrank_cohomologyModule`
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

/-- **The index is the Euler characteristic** `∑ (-1)ᵏ dim Hᵏ(M, O(h))` of the line bundle `O(h)` on
the moduli space `M` of semistable `G_ℂ`-bundles on the curve `X`, which is projective, for every
line bundle `N` on `M` that is `O(h)`: its inverse image on the families of semistable bundles is
that of the `h`-th power of the basic line bundle. -/
theorem lineBundleIndex_eq_sum_finrank_cohomologyModule
    {M : Cocone (ObjectProperty.ι (@Bun.IsSemistable ℂ _ A _ _ X _) ⋙ Bun.toBase)}
    (hM : IsModuliSpace M) [IsProper M.pt.hom] {N : M.pt.left.Modules} (hN : N.IsInvertible)
    (h : ℕ) (i : StackModule.ofScheme M.ι.app M.w N ≅
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable))
    [HasDerivedCategory.{w} M.pt.left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of ℂ))] :
    (∀ k, Module.Finite ℂ (cohomologyModule M.pt.hom N k)) ∧
    (∀ᶠ k : ℕ in atTop, Subsingleton (cohomologyModule M.pt.hom N k)) ∧
    lineBundleIndex hG X h =
      ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * Module.finrank ℂ (cohomologyModule M.pt.hom N k) := by
  have : IsNoetherianRing (CommRingCat.of ℂ) := inferInstanceAs (IsNoetherianRing ℂ)
  have : IsDomain (CommRingCat.of ℂ) := inferInstanceAs (IsDomain ℂ)
  have := hN.isQuasicoherent
  have hNc : coherent N := ⟨this, fun U hU => by
    have := hN.invertible_sections hU
    infer_instance⟩
  refine ⟨finite_cohomology_of_coherent M.pt.hom hNc, ?_, ?_⟩
  · have := isSeparated_of_spec M.pt.hom
    have := QuasiCompact.compactSpace_of_compactSpace M.pt.hom
    obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_cohomology M.pt.hom
    exact eventually_atTop.2 ⟨n₀, hn₀ N⟩
  · obtain ⟨d, E, hd, hE, ⟨j⟩⟩ := exists_isAmple_moduliSpace hG hι hℒ hM
    obtain ⟨m, hm, p, hp0, hp⟩ := exists_hilbertPolynomial M.pt.hom hE hNc
    have hi : IsHilbertValue (conformalBlockDim hG X) h (eulerCharacteristic M.pt.hom N) := by
      refine ⟨m * d, p, mul_pos hm hd, hp.mono fun n hn => ?_, hp0⟩
      obtain ⟨e⟩ := nonempty_ofScheme_tensorObj_tensorPower
        (Supplements.isDeterminantRoot_of_isBasicLineBundle hℒ).1 M.w hN hE.1 i j (m * n)
      rw [hn, ← finrank_sections M.pt.hom, (finrank_moduliSpace_eq_conformalBlockDim hG hι hℒ hM
        (hN.tensorObj (isInvertible_tensorPower hE.1 _)) e).2]
      congr 2
      ring
    rw [lineBundleIndex, dif_pos ⟨_, hi⟩]
    exact (Exists.choose_spec (p := IsHilbertValue (conformalBlockDim hG X) h) ⟨_, hi⟩).unique hi

end KTheory.ConjugationTwisting
