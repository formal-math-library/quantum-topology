/-
The ample line bundle on the moduli space of semistable bundles of a simple group.
-/
import Canon.Lemmas.KTheory.ConformalBlocks
import Canon.Lemmas.StatementNotions.AmpleGenerator.ModuliPowers

/-!
# The basic line bundle on the moduli space of semistable bundles

## Main results

* `KTheory.ConjugationTwisting.isAmpleGenerator_of_isBasicLineBundle`: for a simply connected group
  with a simple Lie algebra the basic line bundle is an ample generator.
* `KTheory.ConjugationTwisting.exists_isAmple_moduliSpace`: one of its powers comes from an ample
  line bundle on the moduli space.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra
open LieAlgebra.IsKilling Limits FurtherProofs FurtherProofs.VerlindeRow StatementNotions

namespace KTheory.ConjugationTwisting

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
  {β : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} {ℒ : StackModule
    (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}

include hG hι

/-- **The basic line bundle is an ample generator** for a group with a simple Lie algebra. -/
theorem isAmpleGenerator_of_isBasicLineBundle (hℒ : Bun.IsBasicLineBundle X β ℒ) :
    IsAmpleGenerator Bun.IsSemistable ℒ := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  have := finiteType_of_isComplexification hι
  obtain ⟨H, _, _, b, r, C, e, he, hint⟩ := exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨_, η, -⟩ := CompactFactors.exists_cellDatum_of_base hG (ContinuousMulEquiv.refl G) hι b
    ((Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e) hint
  exact Supplements.isAmpleGenerator_of_isProductOfAmpleGenerators
    (LieAlgebra.isSimple_of_lieEquiv η.symm inferInstance) hℒ.1

/-- **An ample line bundle on the moduli space**: for every moduli space of semistable bundles some
positive power of the basic line bundle is, on the families of semistable bundles, the inverse image
of an ample line bundle on the moduli space. -/
theorem exists_isAmple_moduliSpace (hℒ : Bun.IsBasicLineBundle X β ℒ)
    {M : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
    (hM : IsModuliSpace M) : ∃ (d : ℕ) (N : M.pt.left.Modules), 0 < d ∧ IsAmple N ∧
      Nonempty (StackModule.ofScheme M.ι.app M.w N ≅
        (ℒ.tensorPow d).pullback (ObjectProperty.ι Bun.IsSemistable)) :=
  (isAmpleGenerator_of_isBasicLineBundle hG hι hℒ).exists_isAmple hM

end KTheory.ConjugationTwisting
