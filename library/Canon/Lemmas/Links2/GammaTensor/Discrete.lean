import Canon.CobordismLurie.FirstHoCat
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Isomorphic objects and functions on the objects

A map from a Segal space to a set takes the same value at isomorphic objects. So isomorphic objects
of the `Γ`-object of a commutative monoid are equal.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace Published2.GammaTensor

/-- A function on the objects of a space takes the same value at isomorphic objects. -/
theorem objMap_eq_of_iso {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {S : Type u}
    {h : IsSegalSpace X.zeroSlice} (φ : X ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
    {x y : FirstHoCat X h} (e : x ≅ y) : objMap φ x.obj = objMap φ y.obj := by
  obtain ⟨p, -⟩ := SSet.π₀.mk_surjective e.hom
  exact eq_of_homSpace_const_discrete (objMap (homSpaceMap φ x.obj y.obj) p)

/-- Isomorphic tuples of elements of a commutative monoid are equal. -/
theorem eq_of_iso_gammaConst {M : Type u} [AddCommMonoid M] {n m : ℕ}
    {h : IsSegalSpace (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj m).zeroSlice}
    {x y : Fin m → M} (e : (⟨x⟩ : FirstHoCat _ h) ≅ ⟨y⟩) : x = y :=
  objMap_eq_of_iso (𝟙 (NUpleSimplicialSpace.const (n + 1) (discrete.obj (Fin m → M)))) e

end Published2.GammaTensor
