import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Restriction of pointed maps

The space of pointed maps `HigherCat.pointedMapSpace j C x` is functorial in the map `j`: a
commutative square of maps of `N`-uple simplicial spaces from `i : B₀ ⟶ B` to `j : A₀ ⟶ A`
induces a map from the pointed maps out of `A` to the pointed maps out of `B`, by restriction
(`pointedMapSpace.map`). It is compatible with the underlying transformations, with identity
squares and with the composition of squares.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ}

/-- Restriction of pointed maps along a commutative square: maps `f₀ : B₀ ⟶ A₀` and
`f : B ⟶ A` with `i ≫ f = f₀ ≫ j` induce a map from the space of maps out of `A` that are
constant at `x` on `A₀` to the space of maps out of `B` that are constant at `x` on `B₀`, by
precomposing the transformation with `f` and the path with `f₀`. -/
noncomputable def pointedMapSpace.map {A₀ A B₀ B : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A}
    {i : B₀ ⟶ B} (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedMapSpace j C x ⟶ pointedMapSpace i C x :=
  hoPullback.map (coherentNat.precomp f C) (𝟙 Δ[0]) (coherentNat.precomp f₀ C)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, w])
    (by
      rw [SSet.const_comp, Category.id_comp, coherentNat.precomp_ofNatTrans,
        NUpleSimplicialSpace.comp_constAt])

/-- The underlying transformation of a restricted pointed map is the restriction of the
underlying transformation. -/
@[reassoc]
theorem pointedMapSpace.map_forget {A₀ A B₀ B : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A}
    {i : B₀ ⟶ B} (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedMapSpace.map f₀ f w C x ≫ pointedMapSpace.forget i C x =
      pointedMapSpace.forget j C x ≫ coherentNat.precomp f C :=
  hoPullback.map_fst _ _ _ _ _

/-- Restriction along the identity square is the identity. -/
theorem pointedMapSpace.map_id {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedMapSpace.map (𝟙 A₀) (𝟙 A) (by simp) C x = 𝟙 (pointedMapSpace j C x) := by
  unfold pointedMapSpace.map
  simp only [coherentNat.precomp_id]
  exact hoPullback.map_id _ _

/-- Restriction along a composite of squares is the composite of the restrictions. -/
theorem pointedMapSpace.map_comp {A₀ A B₀ B E₀ E : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A}
    {i : B₀ ⟶ B} {h : E₀ ⟶ E} (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j) (g₀ : E₀ ⟶ B₀)
    (g : E ⟶ B) (w' : h ≫ g = g₀ ≫ i) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedMapSpace.map f₀ f w C x ≫ pointedMapSpace.map g₀ g w' C x =
      pointedMapSpace.map (g₀ ≫ f₀) (g ≫ f)
        (by rw [← Category.assoc, w', Category.assoc, w, Category.assoc]) C x := by
  unfold pointedMapSpace.map
  rw [hoPullback.map_comp]
  simp only [coherentNat.precomp_comp, Category.comp_id]

end HigherCat
