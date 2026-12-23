import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.FurtherTheorems.RelativeProduct.KleisliLift
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraMonoidal

/-!
# The two copies of `E` agree over the gluing algebra

Let `E` be a symmetric fusion category with braided full embeddings `ι : E ⥤ M` and `κ : E ⥤ N`, let
`T : M × N ⥤ P` exhibit `P` as the Deligne product, and let `A` be the gluing algebra of `E` in `P`.
The free `A`-modules on `T (ι x, 𝟙)` and on `T (𝟙, κ x)` are isomorphic, monoidally in the object
`x` of `E`.  So a functor from `E` to the local modules over `A` whose values are generated freely
by the objects `T (ι x, 𝟙)` has values that are generated freely by the objects `T (𝟙, κ x)`:

* `FurtherTheorems.RelativeProduct.exists_isMonoidal_sndFunctor`.
-/

universe v u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits MonObj TensorCat Published3

namespace FurtherTheorems.RelativeProduct

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [IsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [IsFusion ℂ P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful] (T : M × N ⥤ P)
  [T.Monoidal]

/-- Let `A` be the gluing algebra of `E` in the Deligne product of `M` and `N`, and let `G` be a
monoidal functor from `E` to the local modules over `A` whose value at `x` is generated freely by
`T (ι x, 𝟙)`, monoidally in `x`.  Then it is generated freely by `T (𝟙, κ x)`, monoidally in `x`. -/
theorem exists_isMonoidal_sndFunctor (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) {A : P}
    [MonObj A] [IsCommMonObj A] (hA : IsGluingAlgebra (ι.prod κ ⋙ T) A) (G : E ⥤ LocalMod A)
    [G.Monoidal] (u : ι ⋙ fstFunctor T ⟶ G ⋙ LocalMod.forget A) (hu : NatTrans.IsMonoidal u)
    (hu' : ∀ x, IsIso (u.app x ▷ A ≫ (G.obj x).act)) :
    ∃ u' : κ ⋙ sndFunctor T ⟶ G ⋙ LocalMod.forget A, NatTrans.IsMonoidal u' ∧
      ∀ x, IsIso (u'.app x ▷ A ≫ (G.obj x).act) := by
  have : MonoidalPreadditive E := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ E := IsMultitensor.monoidalLinear
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  have : HasFiniteBiproducts P := IsLocallyFinite.hasFiniteBiproducts ℂ P
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided (revRev T)) := ⟨hb⟩
  obtain ⟨i, hi⟩ := exists_glue_iso ι κ T hA
  let σ : (κ ⋙ sndFunctor T) ⋙ FreeMod.free (glue ι κ T) ≅
      (ι ⋙ fstFunctor T) ⋙ FreeMod.free (glue ι κ T) :=
    Functor.isoWhiskerRight (canonicalAlgebra.sndUnitIso (RevBraided.toRev ι) κ (revRev T))
        (FreeMod.free (glue ι κ T)) ≪≫
      (canonicalAlgebra.swapIso (RevBraided.toRev ι) κ (revRev T)).symm ≪≫
      Functor.isoWhiskerRight (canonicalAlgebra.fstUnitIso (RevBraided.toRev ι) κ (revRev T)).symm
        (FreeMod.free (glue ι κ T))
  have hσ : NatTrans.IsMonoidal σ.hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerRight (canonicalAlgebra.sndUnitIso (RevBraided.toRev ι) κ (revRev T)).hom
          (FreeMod.free (glue ι κ T)) ≫
        (canonicalAlgebra.swapIso (RevBraided.toRev ι) κ (revRev T)).inv ≫
        Functor.whiskerRight (canonicalAlgebra.fstUnitIso (RevBraided.toRev ι) κ (revRev T)).inv
          (FreeMod.free (glue ι κ T))))
  exact ⟨kleisliLift i.hom σ.hom u, isMonoidal_kleisliLift i.hom σ.hom u,
    fun x => isIso_kleisliLift_act i.hom σ.hom u x (hu' x)⟩

end FurtherTheorems.RelativeProduct
