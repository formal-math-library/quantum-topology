import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.GammaLink
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.RelativeTensor
import Canon.Published3.HigherCat.CompositeAlgebraGamma

/-!
# Composite algebras in the powers of a symmetric monoidal infinity-category

The proofs rectify a symmetric monoidal infinity-category to a functor from finite pointed sets to
quasicategories, and form the spaces of composite algebras in the powers of its values.  The
official `Γ`-object of composite algebras is described by a property, up to isomorphism.  For a
good symmetric monoidal infinity-category it exists, and it is levelwise weakly equivalent to the
diagram of the proofs.

## Main results

* `Published3.Links.CompositeAlgebraGamma.exists_moritaGamma_span`
-/

universe u

namespace Published3.Links.CompositeAlgebraGamma

open CategoryTheory Opposite SSet HigherCat InfinityCat
open HigherCat.Bridge (toGammaSpace)
open InfinityCat.Rectification (symmetricMonoidal)

/-- The `Γ`-objects of composite algebras are closed under isomorphism. -/
theorem isAlgGamma_of_iso {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {Y Y' : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgGamma q n Y)
    (e : Y' ≅ Y) : IsAlgGamma q n Y' := by
  obtain ⟨ι, hι⟩ := hY
  refine ⟨e.hom ≫ ι, fun m K => ?_⟩
  have := (hι m K).1
  have : IsIso ((e.hom.app m).app (op K)) := ((e.app m).app (op K)).isIso_hom
  refine ⟨?_, ?_⟩
  · change Mono ((e.hom.app m).app (op K) ≫ (ι.app m).app (op K))
    infer_instance
  · change Subcomplex.range ((e.hom.app m).app (op K) ≫ (ι.app m).app (op K)) = _
    rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top, (hι m K).2]

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- **Composite algebras in the powers.** A good symmetric monoidal infinity-category `q` has a
`Γ`-object of composite algebras, which is unique up to isomorphism.  A span of levelwise weak
equivalences of diagrams of Kan complexes joins it to the Morita diagram of the symmetric monoidal
quasicategory given by `q`. -/
theorem exists_moritaGamma_span (hq : IsGood q) (n : ℕ) :
    ∃ Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1),
      (∀ Y', IsCompositeAlgebraGamma q n Y' ↔ Nonempty (Y' ≅ Y)) ∧
      ∃ (Z : Canon.GammaSpace.{u + 1} (n + 1)) (χ₁ : Z ⟶ toGammaSpace Y)
        (χ₂ : Z ⟶ (symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n),
        (∀ p, KanComplex (Z.obj p)) ∧ (∀ p, KanComplex ((toGammaSpace Y).obj p)) ∧
        (∀ p, KanComplex (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj p)) ∧
        Canon.IsLevelwiseWeakEquivalence χ₁ ∧ Canon.IsLevelwiseWeakEquivalence χ₂ := by
  obtain ⟨h, hmap, -⟩ := HigherBord.exists_gammaSpan hq n
  have hY := HigherCat.Bridge.isAlgGamma_predFamily q h hmap
  exact ⟨_, fun Y' => ⟨fun h' => h'.2.2.exists_natIso hY, fun ⟨e⟩ => ⟨hq.isSymmetricMonoidal,
    fun _ _ => hq.hasGoodRelativeTensorProducts, isAlgGamma_of_iso hY e⟩⟩,
    HigherBord.exists_toGammaSpace_moritaGamma_span hq hY⟩

end Published3.Links.CompositeAlgebraGamma
