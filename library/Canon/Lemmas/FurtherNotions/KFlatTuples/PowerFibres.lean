import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Vertical
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Tuples of K-flat complexes on one scheme

The tuples of `n` K-flat complexes on a scheme, with their morphisms over identities, are the
`n`-fold power of the category of K-flat complexes on it.

## Main definitions

* `FurtherNotions.KFlatTuples.powerFibre`: the equivalence.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace FurtherNotions.KFlatTuples

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} (X : P.FullSubcategory) (n : ℕ)

/-- A family of K-flat complexes as a tuple over its scheme. -/
def powerFibre : (Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) ⥤
    (proj.{u} (P := P)).Fiber ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) where
  obj K := ⟨⟨X, n, K⟩, rfl⟩
  map φ := ⟨ofHoms φ, isHomLift_ofHoms φ⟩
  map_id _ := Subtype.ext ofHoms_id
  map_comp φ ψ := Subtype.ext (ofHoms_comp φ ψ)

instance : (powerFibre X n).Faithful where
  map_injective h := ofHoms_injective (congrArg Subtype.val h)

instance : (powerFibre X n).Full where
  map_surjective {K L} f := by
    obtain ⟨f, hf⟩ := f
    have e : (proj.{u} (P := P)).map f = 𝟙 _ :=
      (IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})) f).trans
        ((Category.id_comp _).trans (Category.id_comp _))
    obtain ⟨φ, hφ⟩ := exists_ofHoms_eq f (congrArg (fun t : _ × _ => t.1.unop.hom) e)
      (congrArg Prod.snd e)
    exact ⟨φ, Subtype.ext hφ⟩

instance : (powerFibre X n).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨X', m, K⟩, h⟩ := a
    obtain rfl : X' = X := congrArg (fun t : _ × _ => t.1.unop) h
    obtain rfl : m = n := congrArg (fun t : _ × FinPtd.{u + 1} => t.2.card) h
    exact ⟨K, ⟨Iso.refl _⟩⟩

instance : (powerFibre X n).IsEquivalence where

end FurtherNotions.KFlatTuples

end
