/-
Extensions of open theories over cellular chains and over chains on moduli spaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Extension

/-!
# Both categories of open–closed surfaces extend open theories in the same way

The derived extension of an open theory to the cellular category of open–closed surfaces has, at
every boundary type, the homology of its extension to the chains on the moduli spaces.  How surfaces
are glued along circles does not enter, only the surfaces from open boundaries and their gluing
along intervals do.

## Main results

* `FurtherNotions.OpenClosedModuli.nonempty_extension_homology_iso`
* `FurtherNotions.OpenClosedModuli.nonempty_extension_homology_iso_of_hom`
-/

open CategoryTheory ChainFactorization ChainFactorization.ClosedSector
open ChainFactorization.DerivedExtension DGSymmetricMonoidalCategory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- **The derived extension of an open theory** over the cellular category `OC^d_Λ` has at every
boundary type the homology of its extension over the chains on the moduli spaces of surfaces. -/
theorem nonempty_extension_homology_iso {Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L)}
    {E : LeftModule.{u, u, u, u} K (OpenClosed K d L)} {P}
    {p : P ⟶ ((cellularTheory K d L).obj Φ).obj} {η}
    (h : IsDerivedPushforward (ChainFactorization.openInclusion K d L) p E η)
    {E' : LeftModule.{u, u, u, u} K (OpenClosedChains K d L)} {P'} {p' : P' ⟶ Φ.obj} {η'}
    (h' : IsDerivedPushforward (OpenClosedChains.openInclusion K d L) p' E' η')
    (β : OpenClosedBoundary L) (n : ℤ) :
    Nonempty (homology E.toComplexFamily ⟨β⟩ n ≅ homology E'.toComplexFamily ⟨β⟩ n) :=
  ((hasHomology_iff_hasTor (DerivedExtension.openSplitting K d L) (barFlatResolution K _) h ⟨β⟩).2
    ((OpenClosedChains.hasTor_iff ⟨β⟩ Φ).1
      ((hasHomology_iff_hasTor (OpenClosedChains.openSplitting K d L) (barFlatResolution K _) h'
        ⟨β⟩).1 (hasHomology_homology _ _)))).nonempty_homology_iso n

/-- **Gluing along circles does not enter** the derived extension of an open theory.  Let `i` map
the open surfaces to a dg category `B`, with invertible comparison maps, so that the morphisms from
open boundaries to `b` are quasi-isomorphic to the surfaces from them to `β`, compatibly with gluing
along intervals.  Then the extension to `B` has at `b` the homology of that to `OC^d_Λ` at `β`. -/
theorem nonempty_extension_homology_iso_of_hom {β : OpenClosed K d L} {B : Type u} [Category.{u} B]
    [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
    {i : DGSymmetricMonoidalFunctor K (Open K d L) B} (s : Splitting i) {b : B}
    {r : ContravariantFunctor.Hom (homFunctor (ChainFactorization.openInclusion K d L) β)
      (homFunctor i b)}
    (hr : ∀ α, IsHomologyIso (OpenClosed.chainDGCategory.d α.obj β) (ChainDGCategory.d _ b)
      (r.app α))
    {Φ : OpenTCFT K d L} {E : LeftModule.{u, u, u, u} K (OpenClosed K d L)} {P} {p : P ⟶ Φ.obj} {η}
    (h : IsDerivedPushforward (ChainFactorization.openInclusion K d L) p E η)
    {E' : LeftModule.{u, u, u, u} K B} {P'} {p' : P' ⟶ Φ.obj} {η'}
    (h' : IsDerivedPushforward i p' E' η') (n : ℤ) :
    Nonempty (homology E.toComplexFamily β n ≅ homology E'.toComplexFamily b n) :=
  ((hasHomology_iff_hasTor (DerivedExtension.openSplitting K d L) (barFlatResolution K _) h β).2
    ((hasTor_iff_of_hom hr).2 ((hasHomology_iff_hasTor s (barFlatResolution K _) h' b).1
      (hasHomology_homology _ _)))).nonempty_homology_iso n

end FurtherNotions.OpenClosedModuli

end
