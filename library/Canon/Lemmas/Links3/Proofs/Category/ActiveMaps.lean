import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FactoringDiscs

/-!
# Active maps of finite pointed sets

The proofs write a map of finite pointed sets `⟨m⟩ → ⟨n⟩` as a partial map of the points other than
the base points, the official category `CategoryTheory.FinPointed` as a map that keeps the base
point.  The two categories are equivalent, and the maps that the proofs call active, which are
defined everywhere as partial maps, are the official active maps, which send nothing but the base
point to the base point.

## Main results

* `Published3.Links.segalGammaToFinPointed`: the equivalence of the two categories.
* `Published3.Links.isActiveMap_iff_isActive`: active maps are the official ones.
-/

namespace Published3.Links

open CategoryTheory

/-- A partial map of finite sets as a map of pointed sets. -/
def segalGammaToFinPointed : Canon.SegalGamma ⥤ FinPointed where
  obj X := FinPointed.of X.card
  map f := FinPointed.ofPartial f.toFun
  map_id X := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    cases x <;> rfl
  map_comp f g := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    cases x <;> rfl

/-- The two categories of finite pointed sets are equivalent. -/
instance isEquivalence_segalGammaToFinPointed : segalGammaToFinPointed.IsEquivalence where
  faithful := ⟨fun {X Y f g} h => Canon.SegalGamma.Hom.ext (funext fun i =>
    congrArg (fun u : FinPointed.of X.card ⟶ FinPointed.of Y.card => u.hom.toFun (some i)) h)⟩
  full := ⟨fun {X Y} f => ⟨⟨fun i => f.hom.toFun (some i)⟩, by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    cases x
    · exact f.hom.map_point.symm
    · rfl⟩⟩
  essSurj := ⟨fun n => ⟨⟨n⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Active maps.**  A map of finite pointed sets is active for the proofs exactly when it is
active in the official sense. -/
theorem isActiveMap_iff_isActive {X Y : Canon.SegalGamma} (f : X ⟶ Y) :
    Canon.FramedEmbeddingFamily.IsActiveMap f ↔
      FinPointed.IsActive (segalGammaToFinPointed.map f) := by
  constructor
  · rintro h (_ | i) hi
    · rfl
    · exact absurd hi (h i)
  · intro h i hi
    exact Option.some_ne_none i (h (some i) hi)

end Published3.Links
