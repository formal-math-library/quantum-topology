import Canon.Lemmas.Links.TensorCategory.CanonicalAlgebra
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra

/-!
# The canonical algebra in a product of two extensions

Let `B` be a braided fusion category over `ℂ` with braided functors `ι : B ⥤ N` and `ι' : B ⥤ N'`,
and let `T` be the external product of `N` with the reverse braiding and `N'`. The direct sum
`TensorCat.canonicalAlgebra` of the objects `T (ι X*, ι' X)` over the simple objects `X` of `B` is
an algebra.

The functor `(V, W) ↦ T (ι V, ι' W)` is the composite of the external product `S` of `B` with itself
and of a monoidal functor `Φ` on the Deligne product `B ⊠ B`
(`FurtherTheory.RTDefect.exists_monoidal_extension`). The direct sum is the image under `Φ` of the
canonical algebra `Published.TensorCategory.CanonicalAlgebra` of `B`.

## Main results

* `Published.Links.CanonicalAlgebraOfPair.existsUnique_iso`: the direct sum is isomorphic to the
  image of every canonical algebra, in exactly one way.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat TensorCat.CanonicalAlgebra

universe v₁ v u₁ u₂ u₃ u₄ u₅

namespace Published.Links.CanonicalAlgebraOfPair

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal] [Fact (IsDeligneProduct ℂ T)]
  {Q : Type u₅} [Category.{v₁} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {S : B × B ⥤ Q} [S.Monoidal]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- **The two canonical algebras agree.** The algebra `TensorCat.canonicalAlgebra` is isomorphic to
the image of every canonical algebra `Published.TensorCategory.CanonicalAlgebra` of `B`, by exactly
one isomorphism of algebras that takes the inclusions of the summands to the canonical maps. -/
theorem existsUnique_iso (F : TensorCategory.CanonicalAlgebra ℂ S) {Φ : Q ⥤ P} [Φ.Monoidal]
    [Φ.Additive] (e : S ⋙ Φ ≅ pairFunctor ι ι' T) [NatTrans.IsMonoidal e.hom] :
    ∃! i : Mon.mk (canonicalAlgebra ι ι' T) ≅ Φ.mapMon.obj F.toMon, ∀ s : SimpleClass B,
      inj (pairFunctor ι ι' T) (fun c : SimpleClass B => c.out) (fun c => c.outᘁ) s ≫ i.hom.hom =
        e.inv.app (s.outᘁ, s.out) ≫ Φ.map (F.ι s.out) := by
  have hE := isBilinear_pairFunctor (k := ℂ) ι ι' (T := T) Fact.out
  have h := isSplitSemisimple_out ℂ (C := B) inferInstance
  obtain ⟨i, hi, -⟩ := F.existsUnique_iso_image (fun c : SimpleClass B => c.outᘁ) hE h e
  have hs (s : SimpleClass B) :
      inj (pairFunctor ι ι' T) (fun c : SimpleClass B => c.out) (fun c => c.outᘁ) s ≫ i.hom.hom =
        e.inv.app (s.outᘁ, s.out) ≫ Φ.map (F.ι s.out) := by
    rw [← iota_family (fun c : SimpleClass B => c.outᘁ) hE h s]
    exact hi s.out
  refine ⟨i, hs, fun j hj => ?_⟩
  ext1
  ext1
  exact map_coendObj_hom_ext (fun c : SimpleClass B => c.outᘁ) (𝟭 P)
    fun s => (hj s).trans (hs s).symm

end Published.Links.CanonicalAlgebraOfPair
