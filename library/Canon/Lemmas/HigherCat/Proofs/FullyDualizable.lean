import Canon.CobordismLurie.DualizablePart.Proofs.AnyDimension

/-!
# Fully dualizable objects and the universal part with duals

In Lurie's definition (Definition 2.3.21) an object of a symmetric monoidal `(∞, n)`-category `C` is
fully dualizable when it belongs to the essential image of the functor to `C` from its part with
duals, which is characterised by a universal property (Claim 2.3.19).  `HigherCat.IsFullyDualizable`
asks for any symmetric monoidal functor from a category with duals, and comes to the same.

## Main results

* `HigherCat.exists_universal_isFullyDualizable_iff`
-/

universe u

open CategoryTheory Opposite CobordismLurie

namespace HigherCat

/-- **Fully dualizable objects as Lurie defines them**: a symmetric monoidal `(∞, n)`-category `C`
has a part with duals, with a functor `i` to `C` through which every symmetric monoidal functor to
`C` from a category with duals factors, uniquely up to isomorphism, and an object of `C` is fully
dualizable exactly when it belongs to the essential image of `i`. -/
theorem exists_universal_isFullyDualizable_iff {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n, IsSymmetricMonoidalComplete D → HasDuals D →
        Function.Bijective (SSet.mapπ₀ ((funPostcomp D i).app (op (zeroIndex n))))) ∧
      ∀ x : (C.obj (1 : ℕ)).Obj, IsFullyDualizable C x ↔ ∃ y : (Cfd.obj (1 : ℕ)).Obj,
        IsEquivalentObj (C.obj (1 : ℕ)) (NUpleSimplicialSpace.objMap (i.app (1 : ℕ)) y) x := by
  obtain ⟨Cfd, i, h, hd, hi, hx⟩ := DualizablePart.exists_universalPart hC
  refine ⟨Cfd, i, h, hd, fun D hD hDd => (hi D hD hDd).bijective_mapπ₀, fun x =>
    ⟨fun hxd => ?_, fun ⟨y, hy⟩ => ⟨Cfd, i, y, h.1, hd, hy⟩⟩⟩
  obtain ⟨y, rfl⟩ := hx x hxd
  exact ⟨y, IsEquivalentObj.refl _ _⟩

end HigherCat
