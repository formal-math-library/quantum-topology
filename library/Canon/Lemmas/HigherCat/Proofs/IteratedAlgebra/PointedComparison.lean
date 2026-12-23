import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CutCartesian
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.ModelProducts
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Pointed
import Canon.Lemmas.InfinityCat.UnitObjectVertex

/-!
# `E_0`-monoidal (∞,k)-categories are objects with a unit map

Let `S` be the infinity-category of (∞,k)-categories with the Cartesian symmetric monoidal
structure.  The `E_0`-monoidal (∞,k)-categories are the objects of `S` with a map from the unit.

## Main results

* `HigherCat.EnMonoidalCategory.exists_unitMaps`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat ComplementaryLemmas
open InfinityCat.ProductLocalization

namespace HigherCat

variable {k : ℕ} {D : SSet.{u + 1}} {L : nerve (InftyNCat.{u} k) ⟶ D}
  {S : SymmetricMonoidalInfinityCategory.{u + 1}} {π : S.total ⟶ D}

/-- A Cartesian structure sends a unit object to a final object. -/
theorem nonempty_unique_hom_unit (hπ : IsCartesianStructure (S.proj ≫ nfinIso.hom) π)
    {one : (InfinityCat.underlying S.proj : SSet.{u + 1}) _⦋0⦌} (hone : S.IsUnitObject one)
    (z : hoFunctor.obj D) : Nonempty (Unique (z ⟶ hoObj (π.app _ one.1))) := by
  have := hπ.1.1.2.1
  obtain ⟨e, he, he', h⟩ := hone.isUnitVertex
  have hx : S.proj.app _ (S.total.δ 1 e) = NFin.pt 0 :=
    (δ_naturality_apply S.proj 1 e).trans ((congrArg (NFin.δ 1) he).trans (NFin.fold 0).src_eq)
  have hp := CartesianStructure.isProductCone_of_rho hπ (n := 0) hx (c := fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  have hi := CartesianStructure.isIso_homMk ((Edge.mk e rfl h).map π)
    (CartesianStructure.isEquivalenceEdge_of_fold hπ he he')
  let i := @asIso _ _ _ _ _ hi
  have hz := CartesianStructure.bijective_of_isProductCone hp z
  obtain ⟨f, -⟩ := hz.2 fun i => i.elim0
  exact ⟨⟨⟨f ≫ i.hom⟩, fun g => (Iso.comp_inv_eq i).1 (hz.1 (funext fun i => i.elim0))⟩⟩

/-- A Cartesian structure is an equivalence of homotopy categories. -/
theorem isEquivalence_hoFunctor_underlying (hπ : IsCartesianStructure (S.proj ≫ nfinIso.hom) π) :
    (hoFunctor.map ((InfinityCat.underlying S.proj).ι ≫ π)).toFunctor.IsEquivalence := by
  have := hπ.1.1.2.1
  have := FoundationalLemmas.quasicategory_underlying_of_innerFibrations hπ.1.1.1.1
  have h := (isCategoricalEquivalence_iff_isEquivalence.1 hπ.2).iso_comp_iso
    (underlyingCategoryIso S.proj) (Iso.refl D)
  have hu : (underlyingCategoryIso S.proj).hom ≫ underlyingι _ =
      (InfinityCat.underlying S.proj).ι := Limits.pullback.lift_fst _ _ _
  rw [Iso.refl_hom, Category.comp_id, reassoc_of% hu] at h
  exact isEquivalence_hoFunctor_map h

/-- **`E_0`-monoidal (∞,k)-categories are objects with a unit map.**  Let `L` exhibit `D` as the
infinity-category of (∞,k)-categories, let `S` be `D` with the Cartesian symmetric monoidal
structure and let `one` be its unit object.  Every `E_0`-monoidal (∞,k)-category gives an object of
`S` with a map from `one`: the underlying (∞,k)-category with the map from the point that picks the
unit.  Up to equivalence every object with a map from `one` arises in this way, and two
`E_0`-monoidal (∞,k)-categories give equivalent ones exactly when levelwise weak equivalences that
respect the units up to paths join them (Lurie, *On the classification of topological field
theories*, Remark 4.1.2). -/
theorem EnMonoidalCategory.exists_unitMaps (hL : InftyNCat.IsModel L)
    (hπ : IsCartesianStructure (S.proj ≫ nfinIso.hom) π)
    {one : (InfinityCat.underlying S.proj : SSet.{u + 1}) _⦋0⦌} (hone : S.IsUnitObject one) :
    ∃ (A : EnMonoidalCategory.{u} 0 k → (InfinityCat.underlying S.proj : SSet.{u + 1}) _⦋0⦌)
      (η : ∀ E, hoObj one ⟶ hoObj (A E)),
      (∀ B (v : hoObj one ⟶ hoObj B), ∃ E, ∃ t : hoObj (A E) ≅ hoObj B, η E ≫ t.hom = v) ∧
      (∀ E E', (∃ t : hoObj (A E) ≅ hoObj (A E'), η E ≫ t.hom = η E') ↔
        ∃ (R : EnMonoidalCategory.{u} 0 k) (f : E.carrier ⟶ R.carrier)
          (g : E'.carrier ⟶ R.carrier),
          (∀ x, IsWeakEquivalence (f.app x)) ∧ (∀ x, IsWeakEquivalence (g.app x)) ∧
          π₀.mk ((f.app (op (zeroIndex _))).app (op ⦋0⦌) (E.unit rfl)) = π₀.mk (R.unit rfl) ∧
          π₀.mk ((g.app (op (zeroIndex _))).app (op ⦋0⦌) (E'.unit rfl)) = π₀.mk (R.unit rfl)) ∧
      ∀ E, ∃ t : hoObj (π.app _ (A E).1) ≅ (imageFunctor L).obj E.toInftyNCat,
        ∀ s : hoObj (π.app _ one.1) ⟶ (imageFunctor L).obj (InftyNCat.point k),
          (hoFunctor.map ((InfinityCat.underlying S.proj).ι ≫ π)).toFunctor.map (η E) ≫ t.hom =
            s ≫ (imageFunctor L).map (InftyNCat.pick E.basePoint) := by
  obtain ⟨_, hLoc⟩ := hL.isLocalizationAt
  let G : InftyNCat.{u} k ⥤ hoFunctor.obj D := imageFunctor L
  have : G.IsLocalization (levelwiseWeakEquivalences k) := isLocalization_imageFunctor hLoc
  have := isEquivalence_hoFunctor_underlying hπ
  obtain ⟨A, η, h⟩ := exists_maps_of_isEquivalence G
    (hoFunctor.map ((InfinityCat.underlying S.proj).ι ≫ π)).toFunctor (one := hoObj one)
    (nonempty_unique_hom_unit hπ hone)
  obtain ⟨a, rfl⟩ : ∃ a : EnMonoidalCategory.{u} 0 k → (InfinityCat.underlying S.proj : SSet) _⦋0⦌,
      (fun E => hoObj (a E)) = A := by
    choose a ha using fun E => Truncated.HomotopyCategory.mk_surjective (A E)
    exact ⟨a, funext ha⟩
  exact ⟨a, η, fun B => h.1 (hoObj B), h.2⟩

end HigherCat
