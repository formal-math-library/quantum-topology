import Canon.Lemmas.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.LanglandsSatake.Fibre.PartsAdjunct

/-!
# Classes moved from a module of the parameters

Let `f : X ⟶ Y` be smooth and `a` a map from a module `L` on `Y` to the direct image of `K`
shifted by `-δ`, as the inclusion of the lowest cohomology of a family.  Its adjunct is a family
`Ψ` of classes by codimension out of `f^* L` into `K`, and moving classes along it is injective
when following by `a` is injective in each degree.

## Main results

* `LanglandsSatake.exists_codimensionClasses_injective`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  CategoryTheory.Abelian

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [CompactSpace X.left]
  (f : X ⟶ Y) [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]

/-- **The family of a map into a direct image** moves classes injectively where following by the
map does. -/
theorem exists_codimensionClasses_injective (δ : ℕ)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (a : (singleFunctor _ 0).obj L ⟶
      ((directImage f).obj ((singleFunctor _ 0).obj K))⟦-(δ : ℤ)⟧) :
    ∃ Ψ ∈ codimensionClasses f δ L K, ∀ O : SheafOfModules.{u} (differentialOperatorSheaf Y),
      (∀ m : ℕ, Function.Injective fun y :
        ((singleFunctor _ 0).obj O)⟦-(m : ℤ)⟧ ⟶ (singleFunctor _ 0).obj L => y ≫ a) →
      Function.Injective fun x : ∀ m, Ext O L m =>
        gradedComp (gradedMap (modulePullback f) x) Ψ := by
  classical
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let κ := {r : ℤ // relativeDimensionPart f r ≠ ⊥}
  let : Fintype κ := (finite_relativeDimensionPart_ne_bot f).fintype
  let adj₀ : (transferBimodule f).sheafTensorOnSheaves ⊣ (transferBimodule f).sheafHom :=
    (transferBimodule f).sheafTensorAdjunction
  let adj := adj₀.mapDerivedCategory
  obtain ⟨E, -⟩ := exists_kInjectiveDerived_parts_iso f (δ : ℤ) (κ := κ) (r := Subtype.val)
    Subtype.val_injective fun i hi => ⟨⟨i, hi⟩, rfl⟩
  have hc : ⨆ q : κ, relativeDimensionPart f q.1 = ⊤ :=
    eq_top_iff.2 fun y hy => by
      obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hy)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨r, fun e => Set.notMem_empty y
        ((TopologicalSpace.Opens.coe_bot (α := X.left)) ▸ e ▸ hr)⟩, hr⟩
  have hb := isBilimitPartBicone (isClosed_relativeDimensionIndex f)
    (pairwise_disjoint_relativeDimensionIndex f) hc K
  obtain ⟨Ψ, hΨ, h⟩ := exists_partsClasses_injective (transferBimodule f).sheafTensorOnSheaves adj
    hb (fun q : κ => q.1 - (δ : ℤ)) (E K) a
  exact ⟨Ψ, (mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := L) (N := K)
    (x := Ψ)).2 hΨ, h⟩

end LanglandsSatake

end
