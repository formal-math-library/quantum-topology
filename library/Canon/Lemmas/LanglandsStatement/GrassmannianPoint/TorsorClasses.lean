import Canon.ClassicalLanglands.TorsorMap
import Canon.ClassicalLanglands.TrivialisedTorsor

/-!
# Maps of trivialised torsors from equalities of their classes

## Main results

* `AlgebraicGeometry.TrivialisedTorsor.exists_mapOver_of_eq_pullback`: an inverse image has a map of
  torsors that keeps the trivialisations.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.TrivialisedTorsor

open SchemeTorsor (MapOver)

/-- If a trivialised torsor is an inverse image, it has a map of torsors that keeps the
trivialisations. -/
theorem exists_mapOver_of_eq_pullback {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y U Y' U' : Over S}
    {j : U ⟶ Y} {j' : U' ⟶ Y'} {a : TrivialisedTorsor G j} {b : TrivialisedTorsor G j'}
    {f : Y' ⟶ Y} {g : U' ⟶ U} {w : g ≫ j = j' ≫ f}
    (h : b.toClass = a.toClass.pullback f g w) :
    ∃ q : MapOver f b.torsor a.torsor, b.triv ≫ q.hom = g ≫ a.triv := by
  obtain ⟨e, he⟩ := toClass_eq_iff.1 h
  refine ⟨(MapOver.ofIso e).compOver (MapOver.ofPullback a.torsor f) (Category.id_comp _), ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans
    (a.pullback_triv_fst f g w))

end AlgebraicGeometry.TrivialisedTorsor

end
